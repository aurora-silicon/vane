module
public import Vane.Proofs.Elf.LlmPlanRodata


import Vane.Proofs.Elf.LlmSpecProps

import all Vane.Proofs.Elf.LlmPlanExtract
import all Vane.Proofs.Elf.LlmPlanMatch

public section

/-! Single-chunk / bundle / rodata / extraction sub-module of `Vane.Proofs.Elf.LlmPlan` (`LlmPlanAssemble`). -/

namespace Vane.Proofs.Elf.LlmPlan

open Vane.Hwx
open Vane.Verify
open Vane.VerifiedHwx
open Vane.Sections
open Vane.Backend.Partition
open Vane.VerifyChain
open Vane.UnifiedChain
open Vane.Frontend.Lower
open Vane.Elf
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmSpecProps

private theorem assembleLlmBundle_unpack {spec : LlmModelSpec}
    {prePlans decPlans lmPlans : Array CompiledChunkPlan} {fnPlan : Option CompiledChunkPlan}
    {bundle : AssembledLlmBundle}
    (hBun : assembleLlmBundle spec prePlans decPlans fnPlan lmPlans = .ok bundle) :
    Nonempty (UnpackedLlmBundle spec prePlans decPlans lmPlans fnPlan bundle) := by
  have hAux : ∀ (fnPlan' : Option CompiledChunkPlan),
      let ec : LlmExecPlanCounts := {
        prefillSteps := prePlans.map (fun p => p.stages.size)
        decodeSteps := decPlans.map (fun p => p.stages.size)
        finalNormSteps := match fnPlan' with | some p => p.stages.size | none => 0
        lmHeadSteps := lmPlans.map (fun p => p.stages.size)
      }
      (if (ec.totalProgs == 0 || decide (ec.totalProgs > LLM_MAX_PROGRAM_SLOTS)) = true then
        Except.error s!"llm-bundle: total resident stages {ec.totalProgs} out of range (1..{LLM_MAX_PROGRAM_SLOTS})"
      else
        let buf1 := padToAlign (ByteArray.empty ++ spec.embedTable) 64
        let buf2 := padToAlign (buf1 ++ spec.cosTable) 64
        let buf3 := padToAlign (buf2 ++ spec.sinTable) 64
        let r1 := packChunkListAux prePlans.toList 0 buf3 [] []
        let r2 := packChunkListAux decPlans.toList r1.2.2.2 r1.1 r1.2.1 []
        let r3 := packFnOpt r2 fnPlan'
        let r4 := packChunkListAux lmPlans.toList r3.2.2.2 r3.1 r3.2.1 []
        if (r4.2.2.2 != ec.totalProgs) = true then
          Except.error s!"llm-bundle: internal prog count mismatch ({r4.2.2.2} != {ec.totalProgs})"
        else
          let targetBundleSize := alignUp16K (Nat.max 1 r4.1.size)
          let bundleBytes := pushZeroBytes r4.1 (targetBundleSize - r4.1.size)
          let hasPrefill := !spec.prefillChunks.isEmpty
          let kvRowBytes := llmSurfRow spec.headDim
          let kvPersistBytes := llmSurfSpan spec.numKVHeads (spec.ctxLen - 1) spec.headDim
          let kvPrefillCacheBytes := if hasPrefill then llmSurfSpan spec.numKVHeads (spec.ctxLen - spec.prefillLen) spec.headDim else 0
          let kvNewDecBytes := llmSurfSpan spec.numKVHeads 1 spec.headDim
          let kvNewPreBytes := if hasPrefill then llmSurfSpan spec.numKVHeads spec.prefillLen spec.headDim else 0
          let xDecBytes := llmSurfSpan spec.hiddenSize 1 1
          let xPreBytes := if hasPrefill then llmSurfSpan spec.hiddenSize 1 spec.prefillLen else 0
          let ropeDecBytes := llmSurfSpan 1 (spec.headDim / 2) 1
          let ropePreBytes := if hasPrefill then llmSurfSpan 1 (spec.headDim / 2) spec.prefillLen else 0
          let maskDecBytes := llmSurfSpan 1 1 spec.ctxLen
          let maskPreBytes := if hasPrefill then llmSurfSpan 1 spec.prefillLen spec.ctxLen else 0
          let maxDecLayerCount := maxNatList (spec.decodeChunks.toList.map (·.layerCount)) 0
          let maxPreLayerCount := maxNatList (spec.prefillChunks.toList.map (·.layerCount)) 0
          let maxLmVocab := maxNatList (spec.lmHeadChunks.toList.map (·.vocabCount)) 0
          let xBufBytes := Nat.max xDecBytes xPreBytes
          let ropeBufBytes := Nat.max ropeDecBytes ropePreBytes
          let maskBufBytes := Nat.max maskDecBytes maskPreBytes
          let kvNewScratchBytes := Nat.max (2 * maxDecLayerCount * kvNewDecBytes) (2 * maxPreLayerCount * kvNewPreBytes)
          let prefillKvScratchBytes := if hasPrefill then 2 * maxPreLayerCount * kvPrefillCacheBytes else 0
          let lmOutScratchBytes := llmSurfSpan maxLmVocab 1 1
          let allStageScratches :=
            (r1.2.2.1.map (·.scratchBytes)) ++ (r2.2.2.1.map (·.scratchBytes)) ++
            (match r3.2.2.1 with | some l => [l.scratchBytes] | none => []) ++ (r4.2.2.1.map (·.scratchBytes))
          let stageScratchBytes := alignUpNat (Nat.max 64 (maxNatList allStageScratches 0)) 64
          let reqBufBytes := alignUpNat (Nat.max 64 (Nat.max (28 + 4 * spec.maxPrefillTokens) (32 + 16 * spec.maxSlots))) 64
          let respBufBytes := alignUpNat (Nat.max 64 (20 + 4 * spec.maxSlots)) 64
          let seenSlotsBytes := alignUpNat spec.maxSlots 64
          let slotPosBytes := alignUpNat (spec.maxSlots * 8) 64
          let topKBufBytes := alignUpNat (spec.topK * 8) 64
          let loadArgsOff := alignUpNat (ec.totalProgs * 8) 64
          let reqBufOff := alignUpNat (loadArgsOff + 448) 64
          let respBufOff := alignUpNat (reqBufOff + reqBufBytes) 64
          let seenSlotsOff := alignUpNat (respBufOff + respBufBytes) 64
          let slotPosOff := alignUpNat (seenSlotsOff + seenSlotsBytes) 64
          let topKBufOff := alignUpNat (slotPosOff + slotPosBytes) 64
          let xBufAOff := alignUpNat (topKBufOff + topKBufBytes) 64
          let xBufBOff := alignUpNat (xBufAOff + xBufBytes) 64
          let cosScratchOff := alignUpNat (xBufBOff + xBufBytes) 64
          let sinScratchOff := alignUpNat (cosScratchOff + ropeBufBytes) 64
          let maskScratchOff := alignUpNat (sinScratchOff + ropeBufBytes) 64
          let kvNewScratchOff := alignUpNat (maskScratchOff + maskBufBytes) 64
          let prefillKvScratchOff := alignUpNat (kvNewScratchOff + kvNewScratchBytes) 64
          let lmOutScratchOff := alignUpNat (prefillKvScratchOff + prefillKvScratchBytes) 64
          let stageScratchOff := alignUpNat (lmOutScratchOff + lmOutScratchBytes) 64
          let kvBaseOff := alignUpNat (stageScratchOff + stageScratchBytes) 64
          let kvSlotStride := spec.numLayers * 2 * kvPersistBytes
          let bss : LlmBssLayout := {
            slotFdsOff := 0, loadArgsOff := loadArgsOff, reqBufOff := reqBufOff,
            respBufOff := respBufOff, seenSlotsOff := seenSlotsOff, slotPosOff := slotPosOff,
            topKBufOff := topKBufOff, xBufAOff := xBufAOff, xBufBOff := xBufBOff,
            cosScratchOff := cosScratchOff, sinScratchOff := sinScratchOff, maskScratchOff := maskScratchOff,
            kvNewScratchOff := kvNewScratchOff, prefillKvScratchOff := prefillKvScratchOff,
            lmOutScratchOff := lmOutScratchOff, stageScratchOff := stageScratchOff,
            kvBaseOff := kvBaseOff, kvSlotStride := kvSlotStride, kvPersistBytes := kvPersistBytes,
            kvPrefillCacheBytes := kvPrefillCacheBytes, kvNewDecBytes := kvNewDecBytes,
            kvNewPreBytes := kvNewPreBytes, kvRowBytes := kvRowBytes, xDecBytes := xDecBytes,
            xPreBytes := xPreBytes, ropeDecBytes := ropeDecBytes, ropePreBytes := ropePreBytes,
            maskDecBytes := maskDecBytes, maskPreBytes := maskPreBytes,
            totalBssUsed := kvBaseOff + spec.maxSlots * kvSlotStride
          }
          do
            let prefillExecPlans ← buildPrefillChunkExecPlansAux bss spec.prefillChunks.toList prePlans.toList r1.2.2.1 0 []
            let decodeExecPlans ← buildDecodeChunkExecPlansAux bss spec.decodeChunks.toList decPlans.toList r2.2.2.1 0 []
            let xAfterDecodeOff := if spec.decodeChunks.size % 2 == 0 then bss.xBufAOff else bss.xBufBOff
            let (fnExecPlan?, xNormBssOff) ←
              match fnPlan', r3.2.2.1 with
              | none, none => pure (none, xAfterDecodeOff)
              | some fp, some fl => do
                let xOutOff := if xAfterDecodeOff == bss.xBufAOff then bss.xBufBOff else bss.xBufAOff
                let graphInLocs : Array (Nat × Nat × Nat) := #[(LLM_BASE_BSS, xAfterDecodeOff, bss.xDecBytes)]
                let steps ← buildChunkStepsAux fp fl graphInLocs bss.stageScratchOff 0 []
                let outCopies ← buildChunkOutCopiesAux fp.outputRefs.toList [(xOutOff, bss.xDecBytes)] fl.stageOutLocs bss.stageScratchOff []
                pure (some ({ steps := steps, outCopies := outCopies, xOutBssOff := xOutOff, startIdx := 0, count := 0 } : LlmChunkExecPlan), xOutOff)
              | _, _ => .error "llm-bundle: internal finalNorm plan mismatch"
            let lmHeadExecPlans ← buildLmHeadChunkExecPlansAux bss xNormBssOff spec.lmHeadChunks.toList lmPlans.toList r4.2.2.1 []
            let shmLayout := llmShmSlotLayout spec.maxSlots spec.topK
            if (shmLayout.totalSize == 0 || decide (shmLayout.totalSize > 256 * 1024 * 1024)) = true then
              .error s!"llm-bundle: shmTotalSize {shmLayout.totalSize} out of bounds (1..256 MiB)"
            else
              .ok {
                bundleBytes := bundleBytes, embedRelOff := 0, cosRelOff := buf1.size, sinRelOff := buf2.size,
                progs := r4.2.1.reverse, prefillPlans := prefillExecPlans, decodePlans := decodeExecPlans,
                finalNormPlan := fnExecPlan?, finalNormOutBssOff := xNormBssOff,
                lmHeadPlans := lmHeadExecPlans, bss := bss, shmLayout := shmLayout,
                execCounts := ec, numProgs := ec.totalProgs
              }) = .ok bundle →
      Nonempty (UnpackedLlmBundle spec prePlans decPlans lmPlans fnPlan' bundle) := by
    intro fnPlan' ec hb5
    obtain ⟨_, hb5⟩ := LlmLayout.ite_err_ok hb5
    let buf1 := padToAlign (ByteArray.empty ++ spec.embedTable) 64
    let buf2 := padToAlign (buf1 ++ spec.cosTable) 64
    let buf3 := padToAlign (buf2 ++ spec.sinTable) 64
    let r1 := packChunkListAux prePlans.toList 0 buf3 [] []
    let r2 := packChunkListAux decPlans.toList r1.2.2.2 r1.1 r1.2.1 []
    let r3 := packFnOpt r2 fnPlan'
    let r4 := packChunkListAux lmPlans.toList r3.2.2.2 r3.1 r3.2.1 []
    let hasPrefill := !spec.prefillChunks.isEmpty
    let kvRowBytes := llmSurfRow spec.headDim
    let kvPersistBytes := llmSurfSpan spec.numKVHeads (spec.ctxLen - 1) spec.headDim
    let kvPrefillCacheBytes := if hasPrefill then llmSurfSpan spec.numKVHeads (spec.ctxLen - spec.prefillLen) spec.headDim else 0
    let kvNewDecBytes := llmSurfSpan spec.numKVHeads 1 spec.headDim
    let kvNewPreBytes := if hasPrefill then llmSurfSpan spec.numKVHeads spec.prefillLen spec.headDim else 0
    let xDecBytes := llmSurfSpan spec.hiddenSize 1 1
    let xPreBytes := if hasPrefill then llmSurfSpan spec.hiddenSize 1 spec.prefillLen else 0
    let ropeDecBytes := llmSurfSpan 1 (spec.headDim / 2) 1
    let ropePreBytes := if hasPrefill then llmSurfSpan 1 (spec.headDim / 2) spec.prefillLen else 0
    let maskDecBytes := llmSurfSpan 1 1 spec.ctxLen
    let maskPreBytes := if hasPrefill then llmSurfSpan 1 spec.prefillLen spec.ctxLen else 0
    let maxDecLayerCount := maxNatList (spec.decodeChunks.toList.map (·.layerCount)) 0
    let maxPreLayerCount := maxNatList (spec.prefillChunks.toList.map (·.layerCount)) 0
    let maxLmVocab := maxNatList (spec.lmHeadChunks.toList.map (·.vocabCount)) 0
    let xBufBytes := Nat.max xDecBytes xPreBytes
    let ropeBufBytes := Nat.max ropeDecBytes ropePreBytes
    let maskBufBytes := Nat.max maskDecBytes maskPreBytes
    let kvNewScratchBytes := Nat.max (2 * maxDecLayerCount * kvNewDecBytes) (2 * maxPreLayerCount * kvNewPreBytes)
    let prefillKvScratchBytes := if hasPrefill then 2 * maxPreLayerCount * kvPrefillCacheBytes else 0
    let lmOutScratchBytes := llmSurfSpan maxLmVocab 1 1
    let allStageScratches :=
      (r1.2.2.1.map (·.scratchBytes)) ++ (r2.2.2.1.map (·.scratchBytes)) ++
      (match (generalizing := false) r3.2.2.1 with | some l => [l.scratchBytes] | none => []) ++ (r4.2.2.1.map (·.scratchBytes))
    let stageScratchBytes := alignUpNat (Nat.max 64 (maxNatList allStageScratches 0)) 64
    let reqBufBytes := alignUpNat (Nat.max 64 (Nat.max (28 + 4 * spec.maxPrefillTokens) (32 + 16 * spec.maxSlots))) 64
    let respBufBytes := alignUpNat (Nat.max 64 (20 + 4 * spec.maxSlots)) 64
    let seenSlotsBytes := alignUpNat spec.maxSlots 64
    let slotPosBytes := alignUpNat (spec.maxSlots * 8) 64
    let topKBufBytes := alignUpNat (spec.topK * 8) 64
    let loadArgsOff := alignUpNat (ec.totalProgs * 8) 64
    let reqBufOff := alignUpNat (loadArgsOff + 448) 64
    let respBufOff := alignUpNat (reqBufOff + reqBufBytes) 64
    let seenSlotsOff := alignUpNat (respBufOff + respBufBytes) 64
    let slotPosOff := alignUpNat (seenSlotsOff + seenSlotsBytes) 64
    let topKBufOff := alignUpNat (slotPosOff + slotPosBytes) 64
    let xBufAOff := alignUpNat (topKBufOff + topKBufBytes) 64
    let xBufBOff := alignUpNat (xBufAOff + xBufBytes) 64
    let cosScratchOff := alignUpNat (xBufBOff + xBufBytes) 64
    let sinScratchOff := alignUpNat (cosScratchOff + ropeBufBytes) 64
    let maskScratchOff := alignUpNat (sinScratchOff + ropeBufBytes) 64
    let kvNewScratchOff := alignUpNat (maskScratchOff + maskBufBytes) 64
    let prefillKvScratchOff := alignUpNat (kvNewScratchOff + kvNewScratchBytes) 64
    let lmOutScratchOff := alignUpNat (prefillKvScratchOff + prefillKvScratchBytes) 64
    let stageScratchOff := alignUpNat (lmOutScratchOff + lmOutScratchBytes) 64
    let kvBaseOff := alignUpNat (stageScratchOff + stageScratchBytes) 64
    let kvSlotStride := spec.numLayers * 2 * kvPersistBytes
    let bssVal : LlmBssLayout := {
      slotFdsOff := 0, loadArgsOff := loadArgsOff, reqBufOff := reqBufOff,
      respBufOff := respBufOff, seenSlotsOff := seenSlotsOff, slotPosOff := slotPosOff,
      topKBufOff := topKBufOff, xBufAOff := xBufAOff, xBufBOff := xBufBOff,
      cosScratchOff := cosScratchOff, sinScratchOff := sinScratchOff, maskScratchOff := maskScratchOff,
      kvNewScratchOff := kvNewScratchOff, prefillKvScratchOff := prefillKvScratchOff,
      lmOutScratchOff := lmOutScratchOff, stageScratchOff := stageScratchOff,
      kvBaseOff := kvBaseOff, kvSlotStride := kvSlotStride, kvPersistBytes := kvPersistBytes,
      kvPrefillCacheBytes := kvPrefillCacheBytes, kvNewDecBytes := kvNewDecBytes,
      kvNewPreBytes := kvNewPreBytes, kvRowBytes := kvRowBytes, xDecBytes := xDecBytes,
      xPreBytes := xPreBytes, ropeDecBytes := ropeDecBytes, ropePreBytes := ropePreBytes,
      maskDecBytes := maskDecBytes, maskPreBytes := maskPreBytes,
      totalBssUsed := kvBaseOff + spec.maxSlots * kvSlotStride
    }
    let xAfterDec := if spec.decodeChunks.size % 2 == 0 then bssVal.xBufAOff else bssVal.xBufBOff
    obtain ⟨hNext4Eq, hb5⟩ := LlmLayout.ite_err_ok hb5
    simp only [bne_eq_false_iff_eq] at hNext4Eq
    obtain ⟨preEp, hPreEp, hb6⟩ := eb_ok hb5
    obtain ⟨decEp, hDecEp, hb7⟩ := eb_ok hb6
    have hSub : ∃ (fnEp : Option LlmChunkExecPlan) (xNorm : Nat),
        (match (generalizing := false) fnPlan', r3.2.2.1 with
         | none, none => fnEp = none ∧ xNorm = xAfterDec
         | some fp, some fl =>
           let xOutOff := if xAfterDec == bssVal.xBufAOff then bssVal.xBufBOff else bssVal.xBufAOff
           ∃ ep, fnEp = some ep ∧ xNorm = xOutOff ∧
             buildChunkStepsAux fp fl #[(LLM_BASE_BSS, xAfterDec, bssVal.xDecBytes)] bssVal.stageScratchOff 0 [] = .ok ep.steps ∧
             buildChunkOutCopiesAux fp.outputRefs.toList [(xOutOff, bssVal.xDecBytes)] fl.stageOutLocs bssVal.stageScratchOff [] = .ok ep.outCopies ∧
             ep.xOutBssOff = xOutOff ∧ ep.startIdx = 0 ∧ ep.count = 0
         | _, _ => False) ∧
        (do
          let lmHeadExecPlans ← buildLmHeadChunkExecPlansAux bssVal xNorm spec.lmHeadChunks.toList lmPlans.toList r4.2.2.1 []
          let shmLayout := llmShmSlotLayout spec.maxSlots spec.topK
          if (shmLayout.totalSize == 0 || decide (shmLayout.totalSize > 256 * 1024 * 1024)) = true then
            .error s!"llm-bundle: shmTotalSize {shmLayout.totalSize} out of bounds (1..256 MiB)"
          else
            .ok ({
              bundleBytes := pushZeroBytes r4.1 (alignUp16K (Nat.max 1 r4.1.size) - r4.1.size),
              embedRelOff := 0, cosRelOff := buf1.size, sinRelOff := buf2.size,
              progs := r4.2.1.reverse, prefillPlans := preEp, decodePlans := decEp,
              finalNormPlan := fnEp, finalNormOutBssOff := xNorm,
              lmHeadPlans := lmHeadExecPlans, bss := bssVal, shmLayout := shmLayout,
              execCounts := ec, numProgs := ec.totalProgs
            } : AssembledLlmBundle)) = .ok bundle := by
      cases fnPlan' with
      | none =>
        dsimp only [r3, packFnOpt] at hb7 ⊢
        obtain ⟨⟨fnEp', xNorm'⟩, hFnB, hb8'⟩ := eb_ok hb7
        rcases Prod.mk.inj (Except.ok.inj hFnB) with ⟨rfl, rfl⟩
        exact ⟨none, xAfterDec, ⟨rfl, rfl⟩, hb8'⟩
      | some fp =>
        dsimp only [r3, packFnOpt] at hb7 ⊢
        obtain ⟨steps, hSt, hb7a⟩ := eb_ok hb7
        obtain ⟨outCopies, hOc, hb7b⟩ := eb_ok hb7a
        obtain ⟨⟨fnEp', xNorm'⟩, hPure, hb8'⟩ := eb_ok hb7b
        rcases Prod.mk.inj (Except.ok.inj hPure) with ⟨rfl, rfl⟩
        let xOutOff := if xAfterDec == bssVal.xBufAOff then bssVal.xBufBOff else bssVal.xBufAOff
        let ep : LlmChunkExecPlan := { steps := steps, outCopies := outCopies, xOutBssOff := xOutOff, startIdx := 0, count := 0 }
        exact ⟨some ep, xOutOff, ⟨ep, rfl, rfl, hSt, hOc, rfl, rfl, rfl⟩, hb8'⟩
    obtain ⟨fnEp, xNormOff, hFnEpProps, hb8⟩ := hSub
    obtain ⟨lmEp, hLmEp, hb9⟩ := eb_ok hb8
    obtain ⟨hShmBnd, hb9⟩ := LlmLayout.ite_err_ok hb9
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hShmBnd
    have hBunEq : bundle = {
        bundleBytes := pushZeroBytes r4.1 (alignUp16K (Nat.max 1 r4.1.size) - r4.1.size),
        embedRelOff := 0, cosRelOff := buf1.size, sinRelOff := buf2.size,
        progs := r4.2.1.reverse, prefillPlans := preEp, decodePlans := decEp,
        finalNormPlan := fnEp, finalNormOutBssOff := xNormOff,
        lmHeadPlans := lmEp, bss := bssVal, shmLayout := llmShmSlotLayout spec.maxSlots spec.topK,
        execCounts := ec, numProgs := ec.totalProgs
      } := (Except.ok.inj hb9).symm
    subst hBunEq
    exact ⟨{
      ec := ec, r1 := r1, r2 := r2, r3 := r3, r4 := r4,
      hEc := rfl, hR1 := rfl, hR2 := rfl, hR3 := rfl, hR4 := rfl,
      hNext4Eq := hNext4Eq, hNumProgs := rfl, hExecCounts := rfl, hProgs := rfl,
      hBundleBytes := rfl, hShm := rfl,
      hShmNeZero := hShmBnd.1, hShmLeMax := Nat.not_lt.mp hShmBnd.2,
      bssB := {
        reqBufBytes := reqBufBytes, respBufBytes := respBufBytes, seenSlotsBytes := seenSlotsBytes,
        slotPosBytes := slotPosBytes, topKBufBytes := topKBufBytes, xBufBytes := xBufBytes,
        ropeBufBytes := ropeBufBytes, maskBufBytes := maskBufBytes, kvNewScratchBytes := kvNewScratchBytes,
        prefillKvScratchBytes := prefillKvScratchBytes, lmOutScratchBytes := lmOutScratchBytes,
        stageScratchBytes := stageScratchBytes,
        slotFdsOff_eq := rfl,
        slotFds_le_loadArgs := alignUp_ge _ 64, loadArgs_le_reqBuf := alignUp_ge _ 64,
        reqBuf_le_respBuf := alignUp_ge _ 64, respBuf_le_seenSlots := alignUp_ge _ 64,
        seenSlots_le_slotPos := alignUp_ge _ 64, slotPos_le_topKBuf := alignUp_ge _ 64,
        topKBuf_le_xBufA := alignUp_ge _ 64, xBufA_le_xBufB := alignUp_ge _ 64,
        xBufB_le_cosScratch := alignUp_ge _ 64, cosScratch_le_sinScratch := alignUp_ge _ 64,
        sinScratch_le_maskScratch := alignUp_ge _ 64, maskScratch_le_kvNewScratch := alignUp_ge _ 64,
        kvNewScratch_le_prefillKv := alignUp_ge _ 64, prefillKv_le_lmOut := alignUp_ge _ 64,
        lmOut_le_stageScratch := alignUp_ge _ 64, stageScratch_le_kvBase := alignUp_ge _ 64,
        kvSlotStride_eq := rfl, totalBssUsed_eq := rfl,
        reqBuf_ge_prefill := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right 64 _)) (alignUp_ge _ 64),
        reqBuf_ge_decode := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right 64 _)) (alignUp_ge _ 64),
        respBuf_ge := Nat.le_trans (Nat.le_max_right 64 _) (alignUp_ge _ 64),
        seenSlots_ge := alignUp_ge _ 64, slotPos_ge := alignUp_ge _ 64, topKBuf_ge := alignUp_ge _ 64,
        xDec_le_xBuf := Nat.le_max_left _ _, xPre_le_xBuf := Nat.le_max_right _ _,
        ropeDec_le_ropeBuf := Nat.le_max_left _ _, ropePre_le_ropeBuf := Nat.le_max_right _ _,
        maskDec_le_maskBuf := Nat.le_max_left _ _, maskPre_le_maskBuf := Nat.le_max_right _ _
      },
      hStageScr := rfl, hKvNewScr := rfl,
      hPreKvScr := by dsimp only [prefillKvScratchBytes, kvPrefillCacheBytes, hasPrefill]; split <;> rfl,
      hLmOutScr := rfl,
      hBssFields := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
      hPreEp := hPreEp, hDecEp := hDecEp, hFnEp := hFnEpProps, hLmEp := hLmEp
    }⟩
  unfold assembleLlmBundle at hBun
  obtain ⟨⟨⟩, _, hb1⟩ := eb_ok hBun
  obtain ⟨⟨⟩, _, hb2⟩ := eb_ok hb1
  obtain ⟨⟨⟩, _, hb3⟩ := eb_ok hb2
  obtain ⟨⟨⟩, _, hb4⟩ := eb_ok hb3
  have hJp : ∀ {α : Type} {f : Unit → Except String α} {sf : Option ByteArray} {fp : Option CompiledChunkPlan} {v : α},
      (match sf, fp with
       | some fnOnnx, some fp' => (validateChunkPlanListAux "finalNorm" [fp'] [(fnOnnx, spec.compileOpts, llmFinalNormExpectedDims spec, llmFinalNormExpectedDims spec)] 0) >>= f
       | none, none => f ()
       | some _, none => (Except.error "llm-bundle: spec.finalNorm is present but finalNormPlan is none" : Except String Unit) >>= f
       | none, some _ => (Except.error "llm-bundle: spec.finalNorm is none but finalNormPlan is present" : Except String Unit) >>= f) = .ok v →
      f () = .ok v := by
    intro α f sf fp v h
    cases sf <;> cases fp
    · exact h
    · cases h
    · cases h
    · obtain ⟨⟨⟩, _, h'⟩ := eb_ok h; exact h'
  exact hAux fnPlan (hJp hb4)

set_option maxHeartbeats 400000 in
/-- Master extraction theorem: every `compileLlmToServerElf spec = .ok srv` yields a complete
    semantic compilation plan `CompiledLlmPlan spec buf srv`. -/
theorem compileLlmToServerElf_plan {spec : LlmModelSpec} {srv : CompiledLlmServer}
    (hCompile : compileLlmToServerElf spec = .ok srv) :
    ∃ buf : ByteArray, Nonempty (CompiledLlmPlan spec buf srv) := by
  have hSpecAll := compileLlmToServerElf_chunksTotal hCompile
  rcases hSpecAll with ⟨hSpecValid, hChunksTotal, _, _, hShmWf, hShmEqSpec, _, _, hExecV, hNumTot, _, _⟩
  unfold compileLlmToServerElf at hCompile
  obtain ⟨⟨⟩, _, h1⟩ := eb_ok hCompile
  obtain ⟨prePlans, hPreC, h2⟩ := eb_ok h1
  obtain ⟨decPlans, hDecC, h3⟩ := eb_ok h2
  obtain ⟨hPreSz, _, hPreAt⟩ := compileLayerChunksAux_compiled hPreC
  obtain ⟨hDecSz, _, hDecAt⟩ := compileLayerChunksAux_compiled hDecC
  simp only [List.length_nil, Nat.zero_add, Array.length_toList] at hPreSz hPreAt hDecSz hDecAt
  have hFnExtract : ∃ fnPlan : Option CompiledChunkPlan,
      (match spec.finalNorm, fnPlan with
       | none, none => True
       | some fnOnnx, some fp =>
         Nonempty (LlmChunkCompiled fnOnnx spec.compileOpts
           (llmFinalNormExpectedDims spec) (llmFinalNormExpectedDims spec) fp)
       | _, _ => False) ∧
      (do
        let lmHeadPlans ← compileLmHeadChunksAux spec spec.lmHeadChunks.toList []
        let (_, compiled) ← assembleLlmServerRaw spec prePlans decPlans fnPlan lmHeadPlans
        pure compiled) = .ok srv := by
    cases hsf : spec.finalNorm with
    | none => rw [hsf] at h3; dsimp only at h3; exact ⟨none, trivial, h3⟩
    | some fnOnnx =>
      rw [hsf] at h3; dsimp only at h3
      obtain ⟨fp, hOne, hNext⟩ := eb_ok h3
      exact ⟨some fp, compileOneLlmChunk_compiled hOne, hNext⟩
  obtain ⟨fnPlan, hFnComp, h4⟩ := hFnExtract
  obtain ⟨lmPlans, hLmC, h5⟩ := eb_ok h4
  obtain ⟨hLmSz, _, hLmAt⟩ := compileLmHeadChunksAux_compiled hLmC
  simp only [List.length_nil, Nat.zero_add, Array.length_toList] at hLmSz hLmAt
  obtain ⟨⟨bufOut, srv'⟩, hRaw, h6⟩ := eb_ok h5
  have hSrvEq : srv' = srv := Except.ok.inj h6
  subst srv'
  have hRawBun : ∃ bundle, assembleLlmBundle spec prePlans decPlans fnPlan lmPlans = .ok bundle := by
    have hRaw' := hRaw
    unfold assembleLlmServerRaw at hRaw'
    obtain ⟨bundle, hBun, _⟩ := eb_ok hRaw'
    exact ⟨bundle, hBun⟩
  obtain ⟨bundle, hBun⟩ := hRawBun
  have hBunCopy := hBun
  obtain ⟨_, _, _, _, hProgsLen, _, _, _, _⟩ := assembleLlmBundle_layout hBunCopy
  rcases assembleLlmBundle_unpack hBun with ⟨U⟩
  let buf3 := padToAlign (padToAlign (padToAlign (ByteArray.empty ++ spec.embedTable) 64 ++ spec.cosTable) 64 ++ spec.sinTable) 64
  let r1 := packChunkListAux prePlans.toList 0 buf3 [] []
  let r2 := packChunkListAux decPlans.toList r1.2.2.2 r1.1 r1.2.1 []
  let r3 := packFnOpt r2 fnPlan
  let r4 := packChunkListAux lmPlans.toList r3.2.2.2 r3.1 r3.2.1 []
  have hUr1 : U.r1 = r1 := U.hR1
  have hUr2 : U.r2 = r2 := by rw [U.hR2, hUr1]
  have hUr3 : U.r3 = r3 := by rw [U.hR3, hUr2]
  have hUr4 : U.r4 = r4 := by rw [U.hR4, hUr3]
  let allStageScratches :=
    (r1.2.2.1.map (·.scratchBytes)) ++ (r2.2.2.1.map (·.scratchBytes)) ++
    (match (generalizing := false) r3.2.2.1 with | some l => [l.scratchBytes] | none => []) ++ (r4.2.2.1.map (·.scratchBytes))
  rcases assembleLlmServerRaw_rodata_layout hRaw hBunCopy U.bssB with ⟨R⟩
  let L := R.L
  have hLBunEq : L.bundle = bundle := R.hBundle
  have hPreCompList : ∀ i (hi : i < prePlans.toList.length),
      ∃ rawOnnx expIn expOut, Nonempty (LlmChunkCompiled rawOnnx spec.compileOpts expIn expOut (prePlans.toList[i]'hi)) := by
    intro i hi; have hi' : i < spec.prefillChunks.size := by simp [hPreSz] at hi; exact hi
    exact ⟨_, _, _, hPreAt i hi'⟩
  have hDecCompList : ∀ i (hi : i < decPlans.toList.length),
      ∃ rawOnnx expIn expOut, Nonempty (LlmChunkCompiled rawOnnx spec.compileOpts expIn expOut (decPlans.toList[i]'hi)) := by
    intro i hi; have hi' : i < spec.decodeChunks.size := by simp [hDecSz] at hi; exact hi
    exact ⟨_, _, _, hDecAt i hi'⟩
  have hLmCompList : ∀ i (hi : i < lmPlans.toList.length),
      ∃ rawOnnx expIn expOut, Nonempty (LlmChunkCompiled rawOnnx spec.compileOpts expIn expOut (lmPlans.toList[i]'hi)) := by
    intro i hi; have hi' : i < spec.lmHeadChunks.size := by simp [hLmSz] at hi; exact hi
    exact ⟨_, _, _, hLmAt i hi'⟩
  obtain ⟨_, hLen1, hGe1, hLayLen1, _, hAll1, _, hR1At⟩ :=
    packChunkListAux_props prePlans.toList hPreCompList 0 buf3 [] [] rfl (fun _ hp => by cases hp)
  simp only [List.length_nil, Nat.zero_add, Array.length_toList] at hLayLen1 hR1At
  have hR1Len : r1.2.2.1.length = spec.prefillChunks.size := by rw [← hPreSz]; exact hLayLen1
  have hR1PLen : r1.2.1.length = r1.2.2.2 := hLen1
  obtain ⟨⟨s12, hs12⟩, hLen2, hGe2, hLayLen2, _, hAll2, hAccEq2, hR2At⟩ :=
    packChunkListAux_props decPlans.toList hDecCompList r1.2.2.2 r1.1 r1.2.1 [] hLen1 hAll1
  simp only [List.length_nil, Nat.zero_add, Array.length_toList] at hLayLen2 hR2At
  have hR2Len : r2.2.2.1.length = spec.decodeChunks.size := by rw [← hDecSz]; exact hLayLen2
  have hR2PLen : r2.2.1.length = r2.2.2.2 := hLen2
  have hR2Ge : r1.2.2.2 ≤ r2.2.2.2 := hGe2
  have hR3Props :
      (∃ s23, baBytes r3.1 = baBytes r2.1 ++ s23) ∧
      ∃ (hLen3 : r3.2.1.length = r3.2.2.2)
        (hGe3 : r2.2.2.2 ≤ r3.2.2.2),
        (∀ p ∈ r3.2.1, ∃ vh, LlmProgBound r3.1 p vh) ∧
        (∀ k (hk : k < r2.2.2.2), r3.2.1.reverse[k]'(by rw [List.length_reverse, hLen3]; omega) = r2.2.1.reverse[k]'(by rw [List.length_reverse, hLen2]; omega)) ∧
        (match (generalizing := false) spec.finalNorm, fnPlan, r3.2.2.1 with
         | none, none, none => True
         | some fnOnnx, some fp, some fl =>
           r2.2.2.2 ≤ fl.progStartIdx ∧
           ∃ (hFlEnd : fl.progStartIdx + fp.stages.size ≤ r3.2.2.2),
             ChunkScratchBounds fp.stages fl.stageOutLocs fl.stagePackLocs fl.scratchBytes ∧
             (fp.constantsBlob.size > 0 → BytesAt (baBytes r3.1) fl.constRelOff (baBytes fp.constantsBlob)) ∧
             ∀ (C : LlmChunkCompiled fnOnnx spec.compileOpts (llmFinalNormExpectedDims spec) (llmFinalNormExpectedDims spec) fp)
               s (hs : s < fp.stages.size),
               ∃ vh, LlmProgBound r3.1 (r3.2.1.reverse[fl.progStartIdx + s]'(by rw [List.length_reverse, hLen3]; omega)) vh ∧
                 vh.hwx = (C.chain.stageHwx[s]'(C.hHwxSz.symm ▸ hs)).hwx ∧
                 vh.sections = (C.chain.stageHwx[s]'(C.hHwxSz.symm ▸ hs)).sections
         | _, _, _ => False) := by
    have hAux : ∀ (sf : Option ByteArray) (fp : Option CompiledChunkPlan)
        (hC : match sf, fp with
              | none, none => True
              | some fnOnnx, some p => Nonempty (LlmChunkCompiled fnOnnx spec.compileOpts
                  (llmFinalNormExpectedDims spec) (llmFinalNormExpectedDims spec) p)
              | _, _ => False),
        let r3' := packFnOpt r2 fp
        (∃ s23, baBytes r3'.1 = baBytes r2.1 ++ s23) ∧
        ∃ (hLen3 : r3'.2.1.length = r3'.2.2.2)
          (hGe3 : r2.2.2.2 ≤ r3'.2.2.2),
          (∀ p ∈ r3'.2.1, ∃ vh, LlmProgBound r3'.1 p vh) ∧
          (∀ k (hk : k < r2.2.2.2), r3'.2.1.reverse[k]'(by rw [List.length_reverse, hLen3]; omega) = r2.2.1.reverse[k]'(by rw [List.length_reverse, hLen2]; omega)) ∧
          (match (generalizing := false) sf, fp, r3'.2.2.1 with
           | none, none, none => True
           | some fnOnnx, some p, some fl =>
             r2.2.2.2 ≤ fl.progStartIdx ∧
             ∃ (hFlEnd : fl.progStartIdx + p.stages.size ≤ r3'.2.2.2),
               ChunkScratchBounds p.stages fl.stageOutLocs fl.stagePackLocs fl.scratchBytes ∧
               (p.constantsBlob.size > 0 → BytesAt (baBytes r3'.1) fl.constRelOff (baBytes p.constantsBlob)) ∧
               ∀ (C : LlmChunkCompiled fnOnnx spec.compileOpts (llmFinalNormExpectedDims spec) (llmFinalNormExpectedDims spec) p)
                 s (hs : s < p.stages.size),
                 ∃ vh, LlmProgBound r3'.1 (r3'.2.1.reverse[fl.progStartIdx + s]'(by rw [List.length_reverse, hLen3]; omega)) vh ∧
                   vh.hwx = (C.chain.stageHwx[s]'(C.hHwxSz.symm ▸ hs)).hwx ∧
                   vh.sections = (C.chain.stageHwx[s]'(C.hHwxSz.symm ▸ hs)).sections
           | _, _, _ => False) := by
      intro sf fp hC
      cases sf with
      | none =>
        cases fp with
        | none => dsimp only [packFnOpt]; exact ⟨⟨[], by simp⟩, hLen2, Nat.le_refl _, hAll2, fun _ _ => rfl, trivial⟩
        | some _ => exact False.elim hC
      | some fnOnnx =>
        cases fp with
        | none => exact False.elim hC
        | some fp =>
          rcases hC with ⟨Cfn⟩
          have hPack := packOneChunkBundle_props Cfn r2.2.2.2 r2.1 r2.2.1 hLen2 hAll2
          have hStep : ∀ (res : ByteArray × List LlmProgBundleLayout × ChunkStageLocalLayout × Nat),
              ((∃ s23, baBytes res.1 = baBytes r2.1 ++ s23) ∧
               ∃ (hLen3 : res.2.1.length = res.2.2.2)
                 (hNext3 : res.2.2.2 = r2.2.2.2 + fp.stages.size),
                 res.2.2.1.progStartIdx = r2.2.2.2 ∧
                 ChunkScratchBounds fp.stages res.2.2.1.stageOutLocs res.2.2.1.stagePackLocs res.2.2.1.scratchBytes ∧
                 (fp.constantsBlob.size > 0 → BytesAt (baBytes res.1) res.2.2.1.constRelOff (baBytes fp.constantsBlob)) ∧
                 (∀ p ∈ res.2.1, ∃ vh, LlmProgBound res.1 p vh) ∧
                 (∀ k (hk : k < r2.2.2.2), res.2.1.reverse[k]'(by rw [List.length_reverse, hLen3]; omega) = r2.2.1.reverse[k]'(by rw [List.length_reverse, hLen2]; omega)) ∧
                 ∀ s (hs : s < fp.stages.size),
                   LlmProgBound res.1 (res.2.1.reverse[r2.2.2.2 + s]'(by rw [List.length_reverse, hLen3]; omega)) (Cfn.chain.stageHwx[s]'(Cfn.hHwxSz.symm ▸ hs))) →
              let r3' := (res.1, res.2.1, some res.2.2.1, res.2.2.2)
              (∃ s23, baBytes r3'.1 = baBytes r2.1 ++ s23) ∧
              ∃ (hLen3 : r3'.2.1.length = r3'.2.2.2)
                (hGe3 : r2.2.2.2 ≤ r3'.2.2.2),
                (∀ p ∈ r3'.2.1, ∃ vh, LlmProgBound r3'.1 p vh) ∧
                (∀ k (hk : k < r2.2.2.2), r3'.2.1.reverse[k]'(by rw [List.length_reverse, hLen3]; omega) = r2.2.1.reverse[k]'(by rw [List.length_reverse, hLen2]; omega)) ∧
                r2.2.2.2 ≤ res.2.2.1.progStartIdx ∧
                ∃ (hFlEnd : res.2.2.1.progStartIdx + fp.stages.size ≤ r3'.2.2.2),
                  ChunkScratchBounds fp.stages res.2.2.1.stageOutLocs res.2.2.1.stagePackLocs res.2.2.1.scratchBytes ∧
                  (fp.constantsBlob.size > 0 → BytesAt (baBytes r3'.1) res.2.2.1.constRelOff (baBytes fp.constantsBlob)) ∧
                  ∀ (C : LlmChunkCompiled fnOnnx spec.compileOpts (llmFinalNormExpectedDims spec) (llmFinalNormExpectedDims spec) fp)
                    s (hs : s < fp.stages.size),
                    ∃ vh, LlmProgBound r3'.1 (r3'.2.1.reverse[res.2.2.1.progStartIdx + s]'(by rw [List.length_reverse, hLen3]; omega)) vh ∧
                      vh.hwx = (C.chain.stageHwx[s]'(C.hHwxSz.symm ▸ hs)).hwx ∧
                      vh.sections = (C.chain.stageHwx[s]'(C.hHwxSz.symm ▸ hs)).sections := by
            intro res hPk
            dsimp only
            obtain ⟨⟨s23, hs23⟩, hLen3, hNext3, hStIdx3, hScr3, hConst3, hAll3, hAccEq3, hVh3⟩ := hPk
            refine ⟨⟨s23, hs23⟩, hLen3, by omega, hAll3, hAccEq3, by omega, by omega, hScr3, hConst3,
              fun C' s hs => ?_⟩
            have hp3 := hVh3 s hs
            have hSt0 := Cfn.hStageMatch s hs; have hSt' := C'.hStageMatch s hs
            refine ⟨Cfn.chain.stageHwx[s]'(Cfn.hHwxSz.symm ▸ hs), by simp only [hStIdx3]; exact hp3, ?_, ?_⟩
            · rw [← hSt0.2.2.2.2.2.2.2.2.2.2.1, hSt'.2.2.2.2.2.2.2.2.2.2.1]
            · cases h1 : (Cfn.chain.stageHwx[s]'(Cfn.hHwxSz.symm ▸ hs)).sections
              cases h2 : (C'.chain.stageHwx[s]'(C'.hHwxSz.symm ▸ hs)).sections
              have hg := hSt0.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hSt'.2.2.2.2.2.2.2.2.2.2.2.1
              have ho := hSt0.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hSt'.2.2.2.2.2.2.2.2.2.2.2.2.1
              have hp := hSt0.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hSt'.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              have ht := hSt0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.symm.trans hSt'.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
              rw [h1, h2] at hg ho hp ht; simp only at hg ho hp ht; rw [hg, ho, hp, ht]
          have hPack' : (∃ s23, baBytes (packOneChunkBundle fp r2.2.2.2 r2.1 r2.2.1).1 = baBytes r2.1 ++ s23) ∧
               ∃ (hLen3 : (packOneChunkBundle fp r2.2.2.2 r2.1 r2.2.1).2.1.length = (packOneChunkBundle fp r2.2.2.2 r2.1 r2.2.1).2.2.2)
                 (hNext3 : (packOneChunkBundle fp r2.2.2.2 r2.1 r2.2.1).2.2.2 = r2.2.2.2 + fp.stages.size),
                 (packOneChunkBundle fp r2.2.2.2 r2.1 r2.2.1).2.2.1.progStartIdx = r2.2.2.2 ∧
                 ChunkScratchBounds fp.stages (packOneChunkBundle fp r2.2.2.2 r2.1 r2.2.1).2.2.1.stageOutLocs (packOneChunkBundle fp r2.2.2.2 r2.1 r2.2.1).2.2.1.stagePackLocs (packOneChunkBundle fp r2.2.2.2 r2.1 r2.2.1).2.2.1.scratchBytes ∧
                 (fp.constantsBlob.size > 0 → BytesAt (baBytes (packOneChunkBundle fp r2.2.2.2 r2.1 r2.2.1).1) (packOneChunkBundle fp r2.2.2.2 r2.1 r2.2.1).2.2.1.constRelOff (baBytes fp.constantsBlob)) ∧
                 (∀ p ∈ (packOneChunkBundle fp r2.2.2.2 r2.1 r2.2.1).2.1, ∃ vh, LlmProgBound (packOneChunkBundle fp r2.2.2.2 r2.1 r2.2.1).1 p vh) ∧
                 (∀ k (hk : k < r2.2.2.2), (packOneChunkBundle fp r2.2.2.2 r2.1 r2.2.1).2.1.reverse[k]'(by rw [List.length_reverse, hLen3]; omega) = r2.2.1.reverse[k]'(by rw [List.length_reverse, hLen2]; omega)) ∧
                 ∀ s (hs : s < fp.stages.size),
                   LlmProgBound (packOneChunkBundle fp r2.2.2.2 r2.1 r2.2.1).1 ((packOneChunkBundle fp r2.2.2.2 r2.1 r2.2.1).2.1.reverse[r2.2.2.2 + s]'(by rw [List.length_reverse, hLen3]; omega)) (Cfn.chain.stageHwx[s]'(Cfn.hHwxSz.symm ▸ hs)) := by
            obtain ⟨a, b, c, d, e, f, g, h, i⟩ := hPack
            exact ⟨a, b, c, d, e, f, g, h, i⟩
          have hGoal := hStep (packOneChunkBundle fp r2.2.2.2 r2.1 r2.2.1) hPack'
          dsimp only [packFnOpt]
          exact hGoal
    exact hAux spec.finalNorm fnPlan hFnComp
  obtain ⟨⟨s23, hs23⟩, hLen3, hGe3, hAll3, hAccEq3, hFnR3⟩ := hR3Props
  obtain ⟨⟨s34, hs34⟩, hLen4, hGe4, hLayLen4, _, hAll4, hAccEq4, hR4At⟩ :=
    packChunkListAux_props lmPlans.toList hLmCompList r3.2.2.2 r3.1 r3.2.1 [] hLen3 hAll3
  simp only [List.length_nil, Nat.zero_add, Array.length_toList] at hLayLen4 hR4At
  have hR4Len : r4.2.2.1.length = spec.lmHeadChunks.size := by rw [← hLmSz]; exact hLayLen4
  have hR4PLen : r4.2.1.length = r4.2.2.2 := hLen4
  have hR4Ge : r3.2.2.2 ≤ r4.2.2.2 := hGe4
  obtain ⟨sPad, hsPad⟩ := pushZeroBytes_prefix r4.1 (alignUp16K (Nat.max 1 r4.1.size) - r4.1.size)
  have hBunPad : baBytes srv.bundleBytes = baBytes r4.1 ++ sPad := by
    rw [L.bundleBytes_eq, hLBunEq, U.hBundleBytes, hUr4]; exact hsPad
  have hBunFromR3 : baBytes srv.bundleBytes = baBytes r3.1 ++ (s34 ++ sPad) := by
    rw [hBunPad, hs34, List.append_assoc]
  have hBunFromR2 : baBytes srv.bundleBytes = baBytes r2.1 ++ (s23 ++ s34 ++ sPad) := by
    rw [hBunFromR3, hs23]; simp [List.append_assoc]
  have hBunFromR1 : baBytes srv.bundleBytes = baBytes r1.1 ++ (s12 ++ s23 ++ s34 ++ sPad) := by
    rw [hBunFromR2, hs12]; simp [List.append_assoc]
  have hLProgsLen : L.bundle.progs.length = L.bundle.numProgs := by rw [hLBunEq]; exact hProgsLen
  have hListGetEq : ∀ {α : Type} {l1 l2 : List α} (hEq : l1 = l2) {i : Nat}
      (h1 : i < l1.length) (h2 : i < l2.length), l1[i]'h1 = l2[i]'h2 := by
    intro α l1 l2 hEq i h1 h2; cases hEq; rfl
  have hProgsEq : L.bundle.progs = r4.2.1.reverse := by rw [hLBunEq, U.hProgs, hUr4]
  have hProgMem : ∀ i (hi : i < L.bundle.progs.length), L.bundle.progs[i]'hi ∈ r4.2.1 := fun i hi =>
    List.mem_reverse.mp (hProgsEq ▸ List.getElem_mem hi)
  let progVh : ∀ i, i < L.bundle.progs.length → VerifiedHwx :=
    fun i hi => Classical.choose (hAll4 _ (hProgMem i hi))
  have hProgBounds : ∀ i (hi : i < L.bundle.progs.length),
      LlmProgBound srv.bundleBytes (L.bundle.progs[i]'hi) (progVh i hi) :=
    fun i hi => (Classical.choose_spec (hAll4 _ (hProgMem i hi))).of_prefix hBunPad
  have hProgAtEq : ∀ (i : Nat) (hi : i < L.bundle.progs.length) (hi4 : i < r4.2.1.reverse.length),
      L.bundle.progs[i]'hi = r4.2.1.reverse[i]'hi4 := fun i hi hi4 => hListGetEq hProgsEq hi hi4
  have hProgBoundSame : ∀ {b : ByteArray} {p : LlmProgBundleLayout} {vh1 vh2 : VerifiedHwx},
      LlmProgBound b p vh1 → LlmProgBound b p vh2 → vh1 = vh2 := by
    intro b p vh1 vh2 hp1 hp2
    have hHwx : baBytes vh1.hwx = baBytes vh2.hwx := by
      have h1 := hp1.hHwxAt; have h2 := hp2.hHwxAt
      have hlen : (baBytes vh1.hwx).length = (baBytes vh2.hwx).length := by
        simp [baBytes_length, ← hp1.hHwxSz, hp2.hHwxSz]
      apply List.ext_getElem hlen; intro k hk1 hk2
      exact (h1.2 k hk1).symm.trans (h2.2 k hk2)
    have hGen : baBytes vh1.sections.generic = baBytes vh2.sections.generic := by
      have h1 := hp1.hGenAt; have h2 := hp2.hGenAt
      have hlen : (baBytes vh1.sections.generic).length = (baBytes vh2.sections.generic).length := by
        simp [baBytes_length, ← hp1.hGenSz, hp2.hGenSz]
      apply List.ext_getElem hlen; intro k hk1 hk2; exact (h1.2 k hk1).symm.trans (h2.2 k hk2)
    have hOp : baBytes vh1.sections.operation = baBytes vh2.sections.operation := by
      have h1 := hp1.hOpAt; have h2 := hp2.hOpAt
      have hlen : (baBytes vh1.sections.operation).length = (baBytes vh2.sections.operation).length := by
        simp [baBytes_length, ← hp1.hOpSz, hp2.hOpSz]
      apply List.ext_getElem hlen; intro k hk1 hk2; exact (h1.2 k hk1).symm.trans (h2.2 k hk2)
    have hProc : baBytes vh1.sections.procedure = baBytes vh2.sections.procedure := by
      have h1 := hp1.hProcAt; have h2 := hp2.hProcAt
      have hlen : (baBytes vh1.sections.procedure).length = (baBytes vh2.sections.procedure).length := by
        simp [baBytes_length, ← hp1.hProcSz, hp2.hProcSz]
      apply List.ext_getElem hlen; intro k hk1 hk2; exact (h1.2 k hk1).symm.trans (h2.2 k hk2)
    have hTprop : baBytes vh1.sections.textProperties = baBytes vh2.sections.textProperties := by
      have h1 := hp1.hTpropAt; have h2 := hp2.hTpropAt
      have hlen : (baBytes vh1.sections.textProperties).length = (baBytes vh2.sections.textProperties).length := by
        simp [baBytes_length, ← hp1.hTpropSz, hp2.hTpropSz]
      apply List.ext_getElem hlen; intro k hk1 hk2; exact (h1.2 k hk1).symm.trans (h2.2 k hk2)
    have hBaInj : ∀ {a b : ByteArray}, baBytes a = baBytes b → a = b := by
      intro a b he
      have hlen : a.data.size = b.data.size := by
        have h := congrArg List.length he
        rw [baBytes_length, baBytes_length] at h
        exact h
      apply ByteArray.ext
      exact Array.ext hlen fun i ha hb => by
        have heAt := congrArg (fun l => l[i]?) he
        have h1 : (baBytes a)[i]? = some (a.data[i]'ha).toBitVec := by
          simp [baBytes, List.getElem?_map, Array.getElem?_eq_getElem ha]
        have h2 : (baBytes b)[i]? = some (b.data[i]'hb).toBitVec := by
          simp [baBytes, List.getElem?_map, Array.getElem?_eq_getElem hb]
        rw [h1, h2] at heAt
        exact UInt8.eq_of_toBitVec_eq (Option.some.inj heAt)
    have hSecEq : vh1.sections = vh2.sections := by
      cases hs1 : vh1.sections; cases hs2 : vh2.sections
      rw [hs1, hs2] at hGen hOp hProc hTprop; simp only at hGen hOp hProc hTprop
      rw [hBaInj hGen, hBaInj hOp, hBaInj hProc, hBaInj hTprop]
    exact verifiedHwx_eq_of_hwx_sections hp1.hSeal hp2.hSeal (hBaInj hHwx) hSecEq
  have hUPreEp : buildPrefillChunkExecPlansAux bundle.bss spec.prefillChunks.toList prePlans.toList r1.2.2.1 0 [] = .ok bundle.prefillPlans := by
    have := U.hPreEp; rwa [hUr1] at this
  have hUDecEp : buildDecodeChunkExecPlansAux bundle.bss spec.decodeChunks.toList decPlans.toList r2.2.2.1 0 [] = .ok bundle.decodePlans := by
    have := U.hDecEp; rwa [hUr2] at this
  have hULmEp : buildLmHeadChunkExecPlansAux bundle.bss bundle.finalNormOutBssOff spec.lmHeadChunks.toList lmPlans.toList r4.2.2.1 [] = .ok bundle.lmHeadPlans := by
    have := U.hLmEp; rwa [hUr4] at this
  obtain ⟨_, _, hPreBunLen, _, hPreEpAt⟩ := buildPrefillChunkExecPlansAux_props bundle.bss spec.prefillChunks.toList prePlans.toList r1.2.2.1 0 [] hUPreEp
  simp only [List.length_nil, Nat.zero_add, Array.length_toList] at hPreBunLen hPreEpAt
  obtain ⟨_, _, hDecBunLen, _, hDecEpAt⟩ := buildDecodeChunkExecPlansAux_props bundle.bss spec.decodeChunks.toList decPlans.toList r2.2.2.1 0 [] hUDecEp
  simp only [List.length_nil, Nat.zero_add, Array.length_toList] at hDecBunLen hDecEpAt
  obtain ⟨_, _, hLmBunLen, _, hLmEpAt⟩ := buildLmHeadChunkExecPlansAux_props bundle.bss bundle.finalNormOutBssOff spec.lmHeadChunks.toList lmPlans.toList r4.2.2.1 [] hULmEp
  simp only [List.length_nil, Nat.zero_add, Array.length_toList] at hLmBunLen hLmEpAt
  have hPreChunksLen : L.preChunks.length = spec.prefillChunks.size := R.hPreLen.trans hPreBunLen
  have hDecChunksLen : L.decChunks.length = spec.decodeChunks.size := R.hDecLen.trans hDecBunLen
  have hLmChunksLen : L.lmChunks.length = spec.lmHeadChunks.size := R.hLmLen.trans hLmBunLen
  have hBssEq : L.bundle.bss = bundle.bss := congrArg AssembledLlmBundle.bss hLBunEq
  have hScrMemLe : ∀ x ∈ allStageScratches, x ≤ L.bssBounds.stageScratchBytes := fun x hx => by
    rw [R.hStageScrEq, U.hStageScr, hUr1, hUr2, hUr3, hUr4]
    exact Nat.le_trans (Nat.le_trans (maxNatList_ge_mem hx) (Nat.le_max_right 64 _)) (alignUp_ge _ 64)
  have hNumProgsEq : L.bundle.numProgs = r4.2.2.2 := by
    rw [hLBunEq, U.hNumProgs, ← U.hNext4Eq, hUr4]
  refine ⟨bufOut, ⟨{
    L := L, specValid := hSpecValid, chunksTotal := hChunksTotal,
    shmWf := hShmWf, shmEqSpec := hShmEqSpec, execCountsValid := hExecV,
    numProgsTotal := hNumTot, progsLen := hLProgsLen, progVh := progVh, progBounds := hProgBounds,
    preChunksLen := hPreChunksLen,
    preChunksBound := fun ci hci => ?_,
    preStepsEq := fun ci hci => ?_,
    decChunksLen := hDecChunksLen,
    decChunksBound := fun ci hci => ?_,
    decStepsEq := fun ci hci => ?_,
    fnBound := ?_,
    lmChunksLen := hLmChunksLen,
    lmChunksBound := fun ci hci => ?_,
    lmStepsEq := fun ci hci => ?_,
    hMaxDecLayers := fun ci hci => ?_,
    hMaxPreLayers := fun ci hci => ?_,
    hMaxLmVocab := fun ci hci => ?_,
    hShmTotalLe := by rw [hLBunEq]; exact U.hShmLeMax,
    hShmTotalPos := by rw [hLBunEq]; have := U.hShmNeZero; omega,
    hBssFields := by rw [hBssEq]; exact U.hBssFields
  }⟩⟩
  · -- preChunksBound ci hci
    have hciP : ci < prePlans.size := hPreSz.symm ▸ hci
    have hC := Classical.choice (hPreAt ci hci)
    have hR1i := hR1At ci (by simpa using hciP)
    have hEpi := hPreEpAt ci hci
    let lay := r1.2.2.1[ci]'(by omega)
    have hLayEnd1 : lay.progStartIdx + (prePlans[ci]'hciP).stages.size ≤ r1.2.2.2 := by
      obtain ⟨_, hEnd1, _⟩ := hR1i; exact hEnd1
    have hLayMem : lay.scratchBytes ∈ allStageScratches := by
      simp only [allStageScratches, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inl ⟨lay, List.getElem_mem (by omega), rfl⟩))
    have hRdM := R.hPreRd ci (hPreBunLen.symm ▸ hci)
    refine {
      plan := prePlans[ci]'hciP, compiled := hC,
      progStartIdx := lay.progStartIdx, constRelOff := lay.constRelOff,
      stageOutLocs := lay.stageOutLocs, stagePackLocs := lay.stagePackLocs,
      scratchBytes := lay.scratchBytes,
      hProgEnd := by omega,
      hScratchLe := hScrMemLe _ hLayMem,
      hScratchBounds := by obtain ⟨_, _, hScr1, _⟩ := hR1i; exact hScr1,
      hConstAt := fun hpos => by obtain ⟨_, _, _, hConst1, _⟩ := hR1i; rw [hBunFromR1]; exact (hConst1 hpos).append_left,
      hProgsMatch := fun s hs => ?_,
      execPlan := bundle.prefillPlans[ci]'(hPreBunLen.symm ▸ hci),
      hStepsLen := by
        obtain ⟨hSt, _⟩ := hEpi
        obtain ⟨hStLen, _⟩ := buildChunkStepsAux_elim hSt
        simpa using hStLen,
      hStepsMatch := fun s hs => by
        obtain ⟨hSt, _⟩ := hEpi
        obtain ⟨_, _, hStMatch⟩ := buildChunkStepsAux_elim hSt
        simp only [List.length_nil, Nat.sub_zero, Nat.zero_add] at hStMatch
        rw [hBssEq]; exact hStMatch s hs (Nat.zero_le _),
      hOutCopiesMatch := by
        obtain ⟨_, hOc, _⟩ := hEpi
        obtain ⟨ocTail, hOcEq, hOcMatch⟩ := buildChunkOutCopiesAux_elim hOc
        simp only [List.reverse_nil, List.nil_append] at hOcEq
        rw [hBssEq, hOcEq]; exact hOcMatch,
      hXOut := by rw [hBssEq]; exact hEpi.2.2.1,
      hStart := hEpi.2.2.2.1, hCount := hEpi.2.2.2.2,
      hRodata := hRdM,
      hRodataAt := L.preChunks_payloads_at ci (hPreChunksLen.symm ▸ hci)
    }
    obtain ⟨_, _, _, _, hVh1⟩ := hR1i
    have hIdx : lay.progStartIdx + s < r1.2.2.2 := by omega
    obtain ⟨vh1, hp1, hh1, hs1⟩ := hVh1 _ _ _ hC s hs
    have hEqP : L.bundle.progs[lay.progStartIdx + s]'(by rw [hLProgsLen]; omega) = r1.2.1.reverse[lay.progStartIdx + s]'(by rw [List.length_reverse, hR1PLen]; omega) := by
      rw [hProgAtEq _ _ (by rw [List.length_reverse, hR4PLen]; omega), hAccEq4 _ (by omega), hAccEq3 _ (by omega), hAccEq2 _ hIdx]
    have hpBound := hp1.of_prefix hBunFromR1
    rw [← hEqP] at hpBound
    have hSame := hProgBoundSame (hProgBounds (lay.progStartIdx + s) (by rw [hLProgsLen]; omega)) hpBound
    have hSealC := hC.chain.stageHwxSealed s (hC.hHwxSz.symm ▸ hs)
    have hTgtC : hC.chain.kind.target = .h17 := by rw [hC.hKind]; exact hC.hTarget.1
    rw [hTgtC] at hSealC
    exact hSame.trans (verifiedHwx_eq_of_hwx_sections hp1.hSeal hSealC hh1 hs1)
  · -- preStepsEq
    have hciP : ci < prePlans.size := hPreSz.symm ▸ hci
    dsimp only; rw [L.execCounts_eq, hLBunEq, U.hExecCounts, U.hEc]; simp [Array.getD_eq_getD_getElem?, hciP]
  · -- decChunksBound ci hci
    have hciP : ci < decPlans.size := hDecSz.symm ▸ hci
    have hC := Classical.choice (hDecAt ci hci)
    have hR2i := hR2At ci (by simpa using hciP)
    have hEpi := hDecEpAt ci hci
    let lay := r2.2.2.1[ci]'(by omega)
    have hLayEnd2 : lay.progStartIdx + (decPlans[ci]'hciP).stages.size ≤ r2.2.2.2 := by
      obtain ⟨_, hEnd2, _⟩ := hR2i; exact hEnd2
    have hLayMem : lay.scratchBytes ∈ allStageScratches := by
      simp only [allStageScratches, List.mem_append, List.mem_map]
      exact Or.inl (Or.inl (Or.inr ⟨lay, List.getElem_mem (by omega), rfl⟩))
    have hRdM := R.hDecRd ci (hDecBunLen.symm ▸ hci)
    refine {
      plan := decPlans[ci]'hciP, compiled := hC,
      progStartIdx := lay.progStartIdx, constRelOff := lay.constRelOff,
      stageOutLocs := lay.stageOutLocs, stagePackLocs := lay.stagePackLocs,
      scratchBytes := lay.scratchBytes,
      hProgEnd := by omega,
      hScratchLe := hScrMemLe _ hLayMem,
      hScratchBounds := by obtain ⟨_, _, hScr2, _⟩ := hR2i; exact hScr2,
      hConstAt := fun hpos => by obtain ⟨_, _, _, hConst2, _⟩ := hR2i; rw [hBunFromR2]; exact (hConst2 hpos).append_left,
      hProgsMatch := fun s hs => ?_,
      execPlan := bundle.decodePlans[ci]'(hDecBunLen.symm ▸ hci),
      hStepsLen := by
        obtain ⟨hSt, _⟩ := hEpi
        obtain ⟨hStLen, _⟩ := buildChunkStepsAux_elim hSt
        simpa using hStLen,
      hStepsMatch := fun s hs => by
        obtain ⟨hSt, _⟩ := hEpi
        obtain ⟨_, _, hStMatch⟩ := buildChunkStepsAux_elim hSt
        simp only [List.length_nil, Nat.sub_zero, Nat.zero_add] at hStMatch
        rw [hBssEq]; exact hStMatch s hs (Nat.zero_le _),
      hOutCopiesMatch := by
        obtain ⟨_, hOc, _⟩ := hEpi
        obtain ⟨ocTail, hOcEq, hOcMatch⟩ := buildChunkOutCopiesAux_elim hOc
        simp only [List.reverse_nil, List.nil_append] at hOcEq
        rw [hBssEq, hOcEq]; exact hOcMatch,
      hXOut := by rw [hBssEq]; exact hEpi.2.2.1,
      hStart := hEpi.2.2.2.1, hCount := hEpi.2.2.2.2,
      hRodata := hRdM,
      hRodataAt := L.decChunks_payloads_at ci (hDecChunksLen.symm ▸ hci)
    }
    obtain ⟨_, _, _, _, hVh2⟩ := hR2i
    have hIdx : lay.progStartIdx + s < r2.2.2.2 := by omega
    obtain ⟨vh2, hp2, hh2, hs2⟩ := hVh2 _ _ _ hC s hs
    have hEqP : L.bundle.progs[lay.progStartIdx + s]'(by rw [hLProgsLen]; omega) = r2.2.1.reverse[lay.progStartIdx + s]'(by rw [List.length_reverse, hR2PLen]; omega) := by
      rw [hProgAtEq _ _ (by rw [List.length_reverse, hR4PLen]; omega), hAccEq4 _ (by omega), hAccEq3 _ hIdx]
    have hpBound := hp2.of_prefix hBunFromR2
    rw [← hEqP] at hpBound
    have hSame := hProgBoundSame (hProgBounds (lay.progStartIdx + s) (by rw [hLProgsLen]; omega)) hpBound
    have hSealC := hC.chain.stageHwxSealed s (hC.hHwxSz.symm ▸ hs)
    have hTgtC : hC.chain.kind.target = .h17 := by rw [hC.hKind]; exact hC.hTarget.1
    rw [hTgtC] at hSealC
    exact hSame.trans (verifiedHwx_eq_of_hwx_sections hp2.hSeal hSealC hh2 hs2)
  · -- decStepsEq
    have hciP : ci < decPlans.size := hDecSz.symm ▸ hci
    dsimp only; rw [L.execCounts_eq, hLBunEq, U.hExecCounts, U.hEc]; simp [Array.getD_eq_getD_getElem?, hciP]
  · -- fnBound
    have hFnRd := R.hFnRd
    have hBunXEq : L.bundle.finalNormOutBssOff = bundle.finalNormOutBssOff :=
      congrArg AssembledLlmBundle.finalNormOutBssOff hLBunEq
    have hExecFnEq : srv.execCounts.finalNormSteps = match fnPlan with | some p => p.stages.size | none => 0 := by
      rw [L.execCounts_eq, hLBunEq, U.hExecCounts, U.hEc]; rfl
    have hFnScrMem : ∀ fl, r3.2.2.1 = some fl → fl.scratchBytes ≤ L.bssBounds.stageScratchBytes := fun fl hfl => by
      apply hScrMemLe
      simp only [allStageScratches, hfl, List.mem_append, List.mem_singleton]
      exact Or.inl (Or.inr trivial)
    let xAfterDec := if spec.decodeChunks.size % 2 == 0 then bundle.bss.xBufAOff else bundle.bss.xBufBOff
    have hFnAux : ∀ (sf : Option ByteArray) (fp? : Option CompiledChunkPlan) (fl? : Option ChunkStageLocalLayout)
        (_hC : match sf, fp? with
          | none, none => True
          | some fnOnnx, some p => Nonempty (LlmChunkCompiled fnOnnx spec.compileOpts
              (llmFinalNormExpectedDims spec) (llmFinalNormExpectedDims spec) p)
          | _, _ => False)
        (_hR3 : match (generalizing := false) sf, fp?, fl? with
          | none, none, none => True
          | some fnOnnx, some fp, some fl =>
            r2.2.2.2 ≤ fl.progStartIdx ∧
            ∃ (hFlEnd : fl.progStartIdx + fp.stages.size ≤ r3.2.2.2),
              ChunkScratchBounds fp.stages fl.stageOutLocs fl.stagePackLocs fl.scratchBytes ∧
              (fp.constantsBlob.size > 0 → BytesAt (baBytes r3.1) fl.constRelOff (baBytes fp.constantsBlob)) ∧
              ∀ (C : LlmChunkCompiled fnOnnx spec.compileOpts (llmFinalNormExpectedDims spec) (llmFinalNormExpectedDims spec) fp)
                s (hs : s < fp.stages.size),
                ∃ vh, LlmProgBound r3.1 (r3.2.1.reverse[fl.progStartIdx + s]'(by rw [List.length_reverse, hLen3]; omega)) vh ∧
                  vh.hwx = (C.chain.stageHwx[s]'(C.hHwxSz.symm ▸ hs)).hwx ∧
                  vh.sections = (C.chain.stageHwx[s]'(C.hHwxSz.symm ▸ hs)).sections
          | _, _, _ => False)
        (_hEp : match (generalizing := false) fp?, fl? with
          | none, none => bundle.finalNormPlan = none ∧ bundle.finalNormOutBssOff = xAfterDec
          | some fp, some fl =>
            let xOutOff := if xAfterDec == bundle.bss.xBufAOff then bundle.bss.xBufBOff else bundle.bss.xBufAOff
            ∃ ep, bundle.finalNormPlan = some ep ∧ bundle.finalNormOutBssOff = xOutOff ∧
              buildChunkStepsAux fp fl #[(LLM_BASE_BSS, xAfterDec, bundle.bss.xDecBytes)] bundle.bss.stageScratchOff 0 [] = Except.ok ep.steps ∧
              buildChunkOutCopiesAux fp.outputRefs.toList [(xOutOff, bundle.bss.xDecBytes)] fl.stageOutLocs bundle.bss.stageScratchOff [] = Except.ok ep.outCopies ∧
              ep.xOutBssOff = xOutOff ∧ ep.startIdx = 0 ∧ ep.count = 0
          | _, _ => False)
        (_hScrM : ∀ fl, fl? = some fl → fl.scratchBytes ≤ L.bssBounds.stageScratchBytes)
        (_hExEq : srv.execCounts.finalNormSteps = match fp? with | some p => p.stages.size | none => 0),
        match sf with
        | none =>
          L.fnChunk = none ∧
          L.bundle.finalNormOutBssOff = (if spec.decodeChunks.size % 2 == 0 then L.bundle.bss.xBufAOff else L.bundle.bss.xBufBOff) ∧
          srv.execCounts.finalNormSteps = 0
        | some fnOnnx =>
          let xAfter := if spec.decodeChunks.size % 2 == 0 then L.bundle.bss.xBufAOff else L.bundle.bss.xBufBOff
          let xOutOff := if xAfter == L.bundle.bss.xBufAOff then L.bundle.bss.xBufBOff else L.bundle.bss.xBufAOff
          ∃ rd, L.fnChunk = some rd ∧
            L.bundle.finalNormOutBssOff = xOutOff ∧
            Nonempty (LlmChunkBound L hLProgsLen progVh fnOnnx
              (llmFinalNormExpectedDims spec) (llmFinalNormExpectedDims spec)
              #[(LLM_BASE_BSS, xAfter, L.bundle.bss.xDecBytes)]
              [(xOutOff, L.bundle.bss.xDecBytes)]
              xOutOff 0 0 rd) ∧
            srv.execCounts.finalNormSteps = rd.numSteps := by
      intro sf fp? fl? hC hR3 hEp hScrM hExEq
      cases sf with
      | none =>
        cases fp? with
        | some _ => exact False.elim hC
        | none =>
          cases fl? with
          | some _ => exact False.elim hR3
          | none =>
            rcases hEp with ⟨hFnNone, hXNorm⟩
            rw [hFnNone] at hFnRd
            have hLFnNone : L.fnChunk = none := by
              cases hlc : L.fnChunk with | none => rfl | some _ => rw [hlc] at hFnRd; exact False.elim hFnRd
            exact ⟨hLFnNone, by rw [hBunXEq, hXNorm, hBssEq], hExEq⟩
      | some fnOnnx =>
        cases fp? with
        | none => exact False.elim hC
        | some fp =>
          cases fl? with
          | none => exact False.elim hR3
          | some fl =>
            rcases hC with ⟨Cfn⟩
            rcases hR3 with ⟨_, hEnd3, hScr3, hConst3, hVh3⟩
            rcases hEp with ⟨ep, hFnSome, hXNorm, hSt, hOc, hXo, hSi, hCnt⟩
            obtain ⟨hStLen, _, hStMatch⟩ := buildChunkStepsAux_elim hSt
            simp only [List.length_nil, Nat.sub_zero, Nat.zero_add] at hStLen hStMatch
            obtain ⟨ocTail, hOcEq, hOcMatch⟩ := buildChunkOutCopiesAux_elim hOc
            simp only [List.reverse_nil, List.nil_append] at hOcEq
            rw [hFnSome] at hFnRd
            cases hlc : L.fnChunk with
            | none => rw [hlc] at hFnRd; exact False.elim hFnRd
            | some rd =>
              rw [hlc] at hFnRd
              have hXOutEq : L.bundle.finalNormOutBssOff =
                  (let xAfter := if spec.decodeChunks.size % 2 == 0 then L.bundle.bss.xBufAOff else L.bundle.bss.xBufBOff
                   if xAfter == L.bundle.bss.xBufAOff then L.bundle.bss.xBufBOff else L.bundle.bss.xBufAOff) := by
                rw [hBunXEq, hXNorm, hBssEq]
              refine ⟨rd, rfl, hXOutEq, ⟨{
                plan := fp, compiled := Cfn,
                progStartIdx := fl.progStartIdx, constRelOff := fl.constRelOff,
                stageOutLocs := fl.stageOutLocs, stagePackLocs := fl.stagePackLocs,
                scratchBytes := fl.scratchBytes,
                hProgEnd := by omega, hScratchLe := hScrM fl rfl, hScratchBounds := hScr3,
                hConstAt := fun hpos => by
                  have hc := hConst3 hpos
                  rw [hBunFromR3]; exact hc.append_left,
                hProgsMatch := fun s hs => ?_,
                execPlan := ep,
                hStepsLen := hStLen,
                hStepsMatch := fun s hs => by rw [hBssEq]; exact hStMatch s hs (Nat.zero_le _),
                hOutCopiesMatch := by rw [hBssEq, hOcEq]; exact hOcMatch,
                hXOut := by rw [hBssEq]; exact hXo,
                hStart := hSi, hCount := hCnt,
                hRodata := hFnRd,
                hRodataAt := (L.fnChunk_at rd hlc).1
              }⟩, by rw [hExEq, hFnRd.1, hStLen]⟩
              have hIdx : fl.progStartIdx + s < r3.2.2.2 := by omega
              obtain ⟨vh3, hp3, hh3, hs3⟩ := hVh3 Cfn s hs
              have hEqP : L.bundle.progs[fl.progStartIdx + s]'(by rw [hLProgsLen]; omega) = r3.2.1.reverse[fl.progStartIdx + s]'(by rw [List.length_reverse, hLen3]; omega) := by
                rw [hProgAtEq _ _ (by rw [List.length_reverse, hR4PLen]; omega), hAccEq4 _ hIdx]
              have hpBound := hp3.of_prefix hBunFromR3
              rw [← hEqP] at hpBound
              have hSame := hProgBoundSame (hProgBounds (fl.progStartIdx + s) (by rw [hLProgsLen]; omega)) hpBound
              have hSealC := Cfn.chain.stageHwxSealed s (Cfn.hHwxSz.symm ▸ hs)
              have hTgtC : Cfn.chain.kind.target = .h17 := by rw [Cfn.hKind]; exact Cfn.hTarget.1
              rw [hTgtC] at hSealC
              exact hSame.trans (verifiedHwx_eq_of_hwx_sections hp3.hSeal hSealC hh3 hs3)
    have hUFnEp := U.hFnEp
    rw [hUr3] at hUFnEp
    exact hFnAux spec.finalNorm fnPlan r3.2.2.1 hFnComp hFnR3 hUFnEp hFnScrMem hExecFnEq
  · -- lmChunksBound ci hci
    have hciP : ci < lmPlans.size := hLmSz.symm ▸ hci
    have hC := Classical.choice (hLmAt ci hci)
    have hR4i := hR4At ci (by simpa using hciP)
    have hEpi := hLmEpAt ci hci
    let lay := r4.2.2.1[ci]'(by omega)
    have hLayEnd4 : lay.progStartIdx + (lmPlans[ci]'hciP).stages.size ≤ r4.2.2.2 := by
      obtain ⟨_, hEnd4, _⟩ := hR4i; exact hEnd4
    have hLayMem : lay.scratchBytes ∈ allStageScratches := by
      simp only [allStageScratches, List.mem_append, List.mem_map]
      exact Or.inr ⟨lay, List.getElem_mem (by omega), rfl⟩
    have hRdM := R.hLmRd ci (hLmBunLen.symm ▸ hci)
    have hNormEq : L.bundle.finalNormOutBssOff = bundle.finalNormOutBssOff :=
      congrArg AssembledLlmBundle.finalNormOutBssOff hLBunEq
    refine {
      plan := lmPlans[ci]'hciP, compiled := hC,
      progStartIdx := lay.progStartIdx, constRelOff := lay.constRelOff,
      stageOutLocs := lay.stageOutLocs, stagePackLocs := lay.stagePackLocs,
      scratchBytes := lay.scratchBytes,
      hProgEnd := by omega,
      hScratchLe := hScrMemLe _ hLayMem,
      hScratchBounds := by obtain ⟨_, _, hScr4, _⟩ := hR4i; exact hScr4,
      hConstAt := fun hpos => by obtain ⟨_, _, _, hConst4, _⟩ := hR4i; rw [hBunPad]; exact (hConst4 hpos).append_left,
      hProgsMatch := fun s hs => ?_,
      execPlan := bundle.lmHeadPlans[ci]'(hLmBunLen.symm ▸ hci),
      hStepsLen := by
        obtain ⟨hSt, _⟩ := hEpi
        obtain ⟨hStLen, _⟩ := buildChunkStepsAux_elim hSt
        simpa using hStLen,
      hStepsMatch := fun s hs => by
        obtain ⟨hSt, _⟩ := hEpi
        obtain ⟨_, _, hStMatch⟩ := buildChunkStepsAux_elim hSt
        simp only [List.length_nil, Nat.sub_zero, Nat.zero_add] at hStMatch
        rw [hBssEq, hNormEq]; exact hStMatch s hs (Nat.zero_le _),
      hOutCopiesMatch := by
        obtain ⟨_, hOc, _⟩ := hEpi
        obtain ⟨ocTail, hOcEq, hOcMatch⟩ := buildChunkOutCopiesAux_elim hOc
        simp only [List.reverse_nil, List.nil_append] at hOcEq
        rw [hBssEq, hOcEq]; exact hOcMatch,
      hXOut := by rw [hBssEq]; exact hEpi.2.2.1,
      hStart := hEpi.2.2.2.1, hCount := hEpi.2.2.2.2,
      hRodata := hRdM,
      hRodataAt := L.lmChunks_payloads_at ci (hLmChunksLen.symm ▸ hci)
    }
    obtain ⟨_, _, _, _, hVh4⟩ := hR4i
    obtain ⟨vh4, hp4, hh4, hs4⟩ := hVh4 _ _ _ hC s hs
    have hEqP : L.bundle.progs[lay.progStartIdx + s]'(by rw [hLProgsLen]; omega) = r4.2.1.reverse[lay.progStartIdx + s]'(by rw [List.length_reverse, hR4PLen]; omega) :=
      hProgAtEq _ _ (by rw [List.length_reverse, hR4PLen]; omega)
    have hpBound := hp4.of_prefix hBunPad
    rw [← hEqP] at hpBound
    have hSame := hProgBoundSame (hProgBounds (lay.progStartIdx + s) (by rw [hLProgsLen]; omega)) hpBound
    have hSealC := hC.chain.stageHwxSealed s (hC.hHwxSz.symm ▸ hs)
    have hTgtC : hC.chain.kind.target = .h17 := by rw [hC.hKind]; exact hC.hTarget.1
    rw [hTgtC] at hSealC
    exact hSame.trans (verifiedHwx_eq_of_hwx_sections hp4.hSeal hSealC hh4 hs4)
  · -- lmStepsEq
    have hciP : ci < lmPlans.size := hLmSz.symm ▸ hci
    dsimp only; rw [L.execCounts_eq, hLBunEq, U.hExecCounts, U.hEc]; simp [Array.getD_eq_getD_getElem?, hciP]
  · -- hMaxDecLayers
    have hMem : (spec.decodeChunks[ci]'hci).layerCount ∈ spec.decodeChunks.toList.map (·.layerCount) :=
      List.mem_map.mpr ⟨spec.decodeChunks[ci]'hci, Array.getElem_mem_toList hci, rfl⟩
    have hLe := maxNatList_ge_mem (cur := 0) hMem
    have hKvDec : L.bundle.bss.kvNewDecBytes = llmSurfSpan spec.numKVHeads 1 spec.headDim := by
      rw [hBssEq]; exact U.hBssFields.2.2.2.1
    rw [R.hKvNewScrEq, U.hKvNewScr, hKvDec]
    exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hLe)) (Nat.le_max_left _ _)
  · -- hMaxPreLayers
    have hMem : (spec.prefillChunks[ci]'hci).layerCount ∈ spec.prefillChunks.toList.map (·.layerCount) :=
      List.mem_map.mpr ⟨spec.prefillChunks[ci]'hci, Array.getElem_mem_toList hci, rfl⟩
    have hLe := maxNatList_ge_mem (cur := 0) hMem
    have hHasPre : (!spec.prefillChunks.isEmpty) = true := by
      cases hne : spec.prefillChunks.isEmpty with
      | false => rfl
      | true => rw [Array.isEmpty_iff] at hne; rw [hne] at hci; exact absurd hci (Nat.not_lt_zero _)
    have hKvPre : L.bundle.bss.kvNewPreBytes = llmSurfSpan spec.numKVHeads spec.prefillLen spec.headDim := by
      rw [hBssEq, U.hBssFields.2.2.2.2.1, hHasPre]; rfl
    have hKvCache : L.bundle.bss.kvPrefillCacheBytes = llmSurfSpan spec.numKVHeads (spec.ctxLen - spec.prefillLen) spec.headDim := by
      rw [hBssEq, U.hBssFields.2.2.1, hHasPre]; rfl
    rw [R.hKvNewScrEq, U.hKvNewScr, R.hPreKvScrEq, U.hPreKvScr, hKvPre, hKvCache, hHasPre]
    simp only [↓reduceIte]
    exact ⟨Nat.le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hLe)) (Nat.le_max_right _ _),
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 hLe)⟩
  · -- hMaxLmVocab
    have hMem : (spec.lmHeadChunks[ci]'hci).vocabCount ∈ spec.lmHeadChunks.toList.map (·.vocabCount) :=
      List.mem_map.mpr ⟨spec.lmHeadChunks[ci]'hci, Array.getElem_mem_toList hci, rfl⟩
    have hLe := maxNatList_ge_mem (cur := 0) hMem
    rw [R.hLmOutScrEq, U.hLmOutScr]; exact llmSurfSpan_mono_c hLe

end Vane.Proofs.Elf.LlmPlan
