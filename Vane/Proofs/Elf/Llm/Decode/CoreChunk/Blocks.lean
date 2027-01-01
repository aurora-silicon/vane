module

import all Vane.Proofs.Elf.Llm.StepRules
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.Llm.ExecBridge
import Vane.Proofs.Elf.Llm.SurfaceBridge
import Vane.Proofs.Elf.Server.Inv
public import Vane.Proofs.Elf.Llm.LeafLoops.Mem
public import Vane.Proofs.Elf.Llm.TopK.Props
public import Vane.Proofs.Elf.Llm.ExecBridge.Helpers
import Vane.Proofs.Elf.Llm.Decode.CoreHelpers
import Vane.Proofs.Elf.Llm.Host.OpsKv.Decode
import Vane.Proofs.Elf.Llm.Inv
import Vane.Proofs.Elf.Llm.LeafLoops
import all Vane.Elf.LlmBundle
import Vane.Proofs.Elf.Llm.SurfaceBridge.Base

public section

/-!
# Decode Chunk Loop Phase Helpers (`Vane.Proofs.Elf.LlmDecodeCoreChunk.Blocks`)

Decomposed phase lemmas for `dec_core_chunk_loop_run`: input/output framing,
chunk-chain execution, NaN checks on `xOut` and `kvNewScratch`, KV decode write,
and post-step preservation.
-/

namespace Vane.Proofs.Elf.LlmDecodeCore

open AsmCore
open AsmCore.Process
open Arm64
open Vane.Hwx
open Vane.Verify
open Vane.Sections
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Padding
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmTopKProps
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmHostOps
open Vane.Proofs.Elf.LlmTopKLoop
open Vane.Proofs.Elf.LlmInv
open Vane.Proofs.Elf.LlmExecBridge
open Vane.Proofs.Elf.LlmSurfaceBridge

-- ============================================================================
-- 1. Pure Decode-Chunk Input/Output Setup Helpers
-- ============================================================================

theorem dec_chunk_inputs_ok {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {wBase : BitVec 64} {slotIdx ci : Nat} {m : Arm64.Memory}
    {xCur cos sin mask : Machine.Surface UInt16}
    {kCache vCache : Array (Machine.Surface UInt16)}
    (hci : ci < spec.decodeChunks.size)
    (hXD : SurfaceHasDims { c := spec.hiddenSize, h := 1, w := 1 } xCur)
    (hCosD : SurfaceHasDims { c := 1, h := spec.headDim / 2, w := 1 } cos)
    (hSinD : SurfaceHasDims { c := 1, h := spec.headDim / 2, w := 1 } sin)
    (hMaskD : SurfaceHasDims { c := 1, h := 1, w := spec.ctxLen } mask)
    (hXC : SurfaceClean xCur) (hCosC : SurfaceClean cos) (hSinC : SurfaceClean sin) (hMaskC : SurfaceClean mask)
    (hkSz : kCache.size = spec.numLayers) (hvSz : vCache.size = spec.numLayers)
    (hkD : ∀ l (hl : l < spec.numLayers), SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (kCache[l]'(hkSz.symm ▸ hl)))
    (hvD : ∀ l (hl : l < spec.numLayers), SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (vCache[l]'(hvSz.symm ▸ hl)))
    (hkC : ∀ l (hl : l < spec.numLayers), SurfaceClean (kCache[l]'(hkSz.symm ▸ hl)))
    (hvC : ∀ l (hl : l < spec.numLayers), SurfaceClean (vCache[l]'(hvSz.symm ▸ hl)))
    (hXMem : m.readBytes (llmBssAddr P.L (if ci % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff))
      P.L.bundle.bss.xDecBytes = surfaceToBytes xCur)
    (hCosMem : m.readBytes (llmBssAddr P.L P.L.bundle.bss.cosScratchOff) P.L.bundle.bss.ropeDecBytes = surfaceToBytes cos)
    (hSinMem : m.readBytes (llmBssAddr P.L P.L.bundle.bss.sinScratchOff) P.L.bundle.bss.ropeDecBytes = surfaceToBytes sin)
    (hMaskMem : m.readBytes (llmBssAddr P.L P.L.bundle.bss.maskScratchOff) P.L.bundle.bss.maskDecBytes = surfaceToBytes mask)
    (hkMem : ∀ l (hl : l < spec.numLayers),
      m.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes = surfaceToBytes (kCache[l]'(hkSz.symm ▸ hl)))
    (hvMem : ∀ l (hl : l < spec.numLayers),
      m.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes = surfaceToBytes (vCache[l]'(hvSz.symm ▸ hl))) :
    let c := spec.decodeChunks[ci]'hci
    let B := P.decChunksBound ci hci
    let frame := buildDecodeChunkInputsAux kCache vCache c.layerStart 0 c.layerCount #[xCur, cos, sin, mask]
    ∃ (hInLocsSz : (llmDecodeGraphInLocs P.L.bundle.bss ci c.layerStart c.layerCount).size = B.compiled.vc.part.inputs.size),
      SurfacesHaveDims ((llmLayerChunkExpectedInDims spec 1 c.layerCount).toList.map fun t => { c := t.1, h := t.2.1, w := t.2.2 }) frame ∧
      InputsNonNaN frame ∧ InputsNeNorm frame ∧
      (∀ gi (hgi : gi < B.compiled.vc.part.inputs.size),
        let (bk, off, sz) := (llmDecodeGraphInLocs P.L.bundle.bss ci c.layerStart c.layerCount)[gi]'(hInLocsSz.symm ▸ hgi)
        m.readBytes (llmBaseAddr P.L wBase
          (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride)) bk off) sz =
          surfaceToBytes (frame[gi]'(by
            have hFrameSz : frame.size = 4 + 2 * c.layerCount := by
              dsimp only [frame]; rw [buildDecodeChunkInputsAux_size]; rfl
            rw [hFrameSz]; have := hInLocsSz; unfold llmDecodeGraphInLocs at this; simp [llmDecodeKvIns_length] at this; omega))) := by
  intro c B frame
  have hcStartEq : c.layerStart = (spec.decodeChunks[ci]'hci).layerStart := rfl
  have hcCntEq : c.layerCount = (spec.decodeChunks[ci]'hci).layerCount := rfl
  have hCBnd := specValid_decodeChunk_bounds P.specValid ci hci
  have hInDimsEq := expectedInDims_map_eq_inDims spec 1 c.layerCount
  have hFrameSz : frame.size = 4 + 2 * c.layerCount := by
    dsimp only [frame]; rw [buildDecodeChunkInputsAux_size]; rfl
  have hDimsIn : SurfacesHaveDims
      ((llmLayerChunkExpectedInDims spec 1 c.layerCount).toList.map fun t => { c := t.1, h := t.2.1, w := t.2.2 }) frame := by
    rw [hInDimsEq]
    exact decodeChunkFrame_dims hkSz hvSz hXD hCosD hSinD hMaskD hkD hvD hCBnd.2
  have hAllClean : ∀ i (hi : i < frame.size), SurfaceClean (frame[i]'hi) :=
    decodeChunkFrame_clean hkSz hvSz hXC hCosC hSinC hMaskC hkC hvC hCBnd.2
  obtain ⟨hNN, hNorm⟩ := inputsClean_of_all_surfaceClean frame hAllClean
  have hInLocsSz : (llmDecodeGraphInLocs P.L.bundle.bss ci c.layerStart c.layerCount).size =
      B.compiled.vc.part.inputs.size := by
    have h1 : B.compiled.vc.part.inputs.size = (llmLayerChunkExpectedInDims spec 1 c.layerCount).size :=
      B.compiled.hPartInSz
    have h2 : (llmLayerChunkExpectedInDims spec 1 c.layerCount).size = 4 + 2 * c.layerCount := by
      rw [← Array.length_toList, ← List.length_map (f := fun t : Nat × Nat × Nat => ({ c := t.1, h := t.2.1, w := t.2.2 } : Vane.Pe.TensorDims)),
          hInDimsEq]; simp [llmLayerChunkInDims]; omega
    have h3 : (llmDecodeGraphInLocs P.L.bundle.bss ci c.layerStart c.layerCount).size = 4 + 2 * c.layerCount := by
      unfold llmDecodeGraphInLocs; simp [llmDecodeKvIns_length]; omega
    omega
  refine ⟨hInLocsSz, hDimsIn, hNN, hNorm, ?_⟩
  intro gi hgi
  have hgi4 : gi < 4 + 2 * c.layerCount := by
    have := hInLocsSz; unfold llmDecodeGraphInLocs at this; simp [llmDecodeKvIns_length] at this; omega
  by_cases h4 : gi < 4
  · have hEqF : frame[gi]'(by rw [hFrameSz]; omega) = (#[xCur, cos, sin, mask] : Array (Machine.Surface UInt16))[gi]'h4 :=
      buildDecodeChunkInputsAux_getElem_lt kCache vCache c.layerStart 0 c.layerCount #[xCur, cos, sin, mask] gi h4
    rw [hEqF]
    have hLoc : (llmDecodeGraphInLocs P.L.bundle.bss ci c.layerStart c.layerCount)[gi]'(hInLocsSz.symm ▸ hgi) =
        ([(LLM_BASE_BSS, if ci % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff, P.L.bundle.bss.xDecBytes),
          (LLM_BASE_BSS, P.L.bundle.bss.cosScratchOff, P.L.bundle.bss.ropeDecBytes),
          (LLM_BASE_BSS, P.L.bundle.bss.sinScratchOff, P.L.bundle.bss.ropeDecBytes),
          (LLM_BASE_BSS, P.L.bundle.bss.maskScratchOff, P.L.bundle.bss.maskDecBytes)] : List (Nat × Nat × Nat))[gi]'h4 := by
      simp only [llmDecodeGraphInLocs, List.getElem_toArray]; exact List.getElem_append_left h4
    rw [hLoc]
    rcases (show gi = 0 ∨ gi = 1 ∨ gi = 2 ∨ gi = 3 by omega) with rfl | rfl | rfl | rfl
    · simpa [llmBaseAddr] using hXMem
    · simpa [llmBaseAddr] using hCosMem
    · simpa [llmBaseAddr] using hSinMem
    · simpa [llmBaseAddr] using hMaskMem
  · have hEqF := buildDecodeChunkInputsAux_getElem_kv kCache vCache c.layerStart 0 c.layerCount
      #[xCur, cos, sin, mask] (gi - 4) (by omega)
    have hEqF' : frame[gi]'(by rw [hFrameSz]; omega) =
        if (gi - 4) % 2 = 0 then kCache.getD (c.layerStart + (gi - 4) / 2) #[]
        else vCache.getD (c.layerStart + (gi - 4) / 2) #[] := by
      have h1 : frame[4 + (gi - 4)]'(by rw [hFrameSz]; omega) =
          if (gi - 4) % 2 = 0 then kCache.getD (c.layerStart + (gi - 4) / 2) #[]
          else vCache.getD (c.layerStart + (gi - 4) / 2) #[] := by simpa [Nat.add_zero] using hEqF
      exact (by congr 1; omega : frame[gi]'(by rw [hFrameSz]; omega) = frame[4 + (gi - 4)]'(by rw [hFrameSz]; omega)).trans h1
    have hLoc : (llmDecodeGraphInLocs P.L.bundle.bss ci c.layerStart c.layerCount)[gi]'(hInLocsSz.symm ▸ hgi) =
        (LLM_BASE_KVSLOT, (2 * (c.layerStart + (gi - 4) / 2) + (gi - 4) % 2) * P.L.bundle.bss.kvPersistBytes,
          P.L.bundle.bss.kvPersistBytes) := by
      have hIdx : gi < ([(LLM_BASE_BSS, if ci % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff, P.L.bundle.bss.xDecBytes),
          (LLM_BASE_BSS, P.L.bundle.bss.cosScratchOff, P.L.bundle.bss.ropeDecBytes),
          (LLM_BASE_BSS, P.L.bundle.bss.sinScratchOff, P.L.bundle.bss.ropeDecBytes),
          (LLM_BASE_BSS, P.L.bundle.bss.maskScratchOff, P.L.bundle.bss.maskDecBytes)] ++
          llmDecodeKvIns P.L.bundle.bss.kvPersistBytes c.layerStart c.layerCount).length := by
        simp [llmDecodeKvIns_length]; omega
      have hEq0 : (llmDecodeGraphInLocs P.L.bundle.bss ci c.layerStart c.layerCount)[gi]'(hInLocsSz.symm ▸ hgi) =
          ([(LLM_BASE_BSS, if ci % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff, P.L.bundle.bss.xDecBytes),
            (LLM_BASE_BSS, P.L.bundle.bss.cosScratchOff, P.L.bundle.bss.ropeDecBytes),
            (LLM_BASE_BSS, P.L.bundle.bss.sinScratchOff, P.L.bundle.bss.ropeDecBytes),
            (LLM_BASE_BSS, P.L.bundle.bss.maskScratchOff, P.L.bundle.bss.maskDecBytes)] ++
            llmDecodeKvIns P.L.bundle.bss.kvPersistBytes c.layerStart c.layerCount)[gi]'hIdx := rfl
      rw [hEq0, List.getElem_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_nil]
      have hKv := llmDecodeKvIns_getElem P.L.bundle.bss.kvPersistBytes c.layerStart c.layerCount (gi - 4) (by omega)
      rw [hKv]; congr 1; congr 1; congr 1; omega
    rw [hLoc, hEqF']
    dsimp only [llmBaseAddr]
    simp only [show (LLM_BASE_KVSLOT == LLM_BASE_BSS) = false by decide,
      show (LLM_BASE_KVSLOT == LLM_BASE_WEIGHTS) = false by decide, Bool.false_eq_true, ↓reduceIte]
    rw [llmBssAddr_add]
    have hlLt : c.layerStart + (gi - 4) / 2 < spec.numLayers := by omega
    by_cases hEven : (gi - 4) % 2 = 0
    · simp only [hEven, ↓reduceIte, Nat.add_zero, Array.getD,
        show c.layerStart + (gi - 4) / 2 < kCache.size by omega, ↓reduceDIte]
      exact hkMem _ hlLt
    · have hOdd : (gi - 4) % 2 = 1 := by omega
      simp only [hOdd, show (1 = 0) = false by decide, Array.getD,
        show c.layerStart + (gi - 4) / 2 < vCache.size by omega, ↓reduceDIte]
      exact hvMem _ hlLt

theorem dec_chunk_outs_info {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ci : Nat} {m : Arm64.Memory} {frame outSurfs : Array (Machine.Surface UInt16)}
    (hci : ci < spec.decodeChunks.size)
    (hDimsIn : SurfacesHaveDims
      ((llmLayerChunkExpectedInDims spec 1 (spec.decodeChunks[ci]'hci).layerCount).toList.map fun t => { c := t.1, h := t.2.1, w := t.2.2 }) frame)
    (hNN : InputsNonNaN frame) (hNorm : InputsNeNorm frame)
    (hEvalOk : evalOnnxBytes (spec.decodeChunks[ci]'hci).rawOnnx spec.compileOpts frame = .ok outSurfs)
    (hDstLen : (llmDecodeDstOffs P.L.bundle.bss ci (spec.decodeChunks[ci]'hci).layerCount).length = outSurfs.size)
    (hDstAt : ∀ oi (hoi : oi < (llmDecodeDstOffs P.L.bundle.bss ci (spec.decodeChunks[ci]'hci).layerCount).length),
      let p := (llmDecodeDstOffs P.L.bundle.bss ci (spec.decodeChunks[ci]'hci).layerCount)[oi]'hoi
      m.readBytes (llmBssAddr P.L p.1) p.2 = surfaceToBytes (outSurfs[oi]'(hDstLen ▸ hoi))) :
    ∃ (hOutSz : outSurfs.size = 1 + 2 * (spec.decodeChunks[ci]'hci).layerCount),
      SurfaceHasDims { c := spec.hiddenSize, h := 1, w := 1 } (outSurfs[0]'(by omega)) ∧
      (∀ si (hsi : si < 2 * (spec.decodeChunks[ci]'hci).layerCount),
        SurfaceHasDims { c := spec.numKVHeads, h := 1, w := spec.headDim } (outSurfs[1 + si]'(by omega))) ∧
      m.readBytes (llmBssAddr P.L (if ci % 2 == 0 then P.L.bundle.bss.xBufBOff else P.L.bundle.bss.xBufAOff))
        P.L.bundle.bss.xDecBytes = surfaceToBytes (outSurfs[0]'(by omega)) ∧
      (∀ si (hsi : si < 2 * (spec.decodeChunks[ci]'hci).layerCount),
        m.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewDecBytes))
          P.L.bundle.bss.kvNewDecBytes = surfaceToBytes (outSurfs[1 + si]'(by omega))) := by
  let c := spec.decodeChunks[ci]'hci
  have hcCntEq : c.layerCount = (spec.decodeChunks[ci]'hci).layerCount := rfl
  have hInDimsEq := expectedInDims_map_eq_inDims spec 1 c.layerCount
  have hDimsOut : SurfacesHaveDims (llmLayerChunkOutDims spec 1 c.layerCount) outSurfs := by
    have hTot := P.chunksTotal.2.1 ⟨ci, hci⟩ frame (hInDimsEq ▸ hDimsIn) hNN hNorm
    rcases hTot.2 with ⟨outs', hEv', hD'⟩
    exact (Except.ok.inj (hEv'.symm.trans hEvalOk)) ▸ hD'
  rcases hDimsOut with ⟨hOutSz0, hOutDimAt⟩
  have hOutSz : outSurfs.size = 1 + 2 * c.layerCount := by simp [llmLayerChunkOutDims] at hOutSz0; omega
  refine ⟨hOutSz, by simpa [llmLayerChunkOutDims] using hOutDimAt ⟨0, by simp [llmLayerChunkOutDims]⟩, ?_, ?_, ?_⟩
  · intro si hsi
    have h1 := hOutDimAt ⟨1 + si, by simp [llmLayerChunkOutDims]; omega⟩
    have hDimEq : (llmLayerChunkOutDims spec 1 c.layerCount)[1 + si]'(by simp [llmLayerChunkOutDims]; omega) =
        { c := spec.numKVHeads, h := 1, w := spec.headDim } := by
      unfold llmLayerChunkOutDims
      have hSub : si < (List.replicate c.layerCount
          ([{ c := spec.numKVHeads, h := 1, w := spec.headDim },
            { c := spec.numKVHeads, h := 1, w := spec.headDim }] : List Vane.Pe.TensorDims)).flatten.length := by simp; omega
      have hMem := List.getElem_mem hSub
      simp only [List.mem_flatten, List.mem_replicate] at hMem
      rcases hMem with ⟨_, ⟨_, rfl⟩, hm2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
      have hShift : ({ c := spec.hiddenSize, h := 1, w := 1 } ::
          (List.replicate c.layerCount
            ([{ c := spec.numKVHeads, h := 1, w := spec.headDim },
              { c := spec.numKVHeads, h := 1, w := spec.headDim }] : List Vane.Pe.TensorDims)).flatten)[1 + si]'(by simp; omega) =
          (List.replicate c.layerCount
            ([{ c := spec.numKVHeads, h := 1, w := spec.headDim },
              { c := spec.numKVHeads, h := 1, w := spec.headDim }] : List Vane.Pe.TensorDims)).flatten[si]'hSub := by
        have hEqIdx : 1 + si = si + 1 := by omega
        simp [hEqIdx]
      rw [hShift]; rcases hm2 with heq | heq <;> exact heq
    simpa [hDimEq] using h1
  · have h0 := hDstAt 0 (by simp [llmDecodeDstOffs]); simpa [llmDecodeDstOffs] using h0
  · intro si hsi
    have h1 := hDstAt (1 + si) (by rw [hDstLen, hOutSz]; omega)
    have hEqLoc : (llmDecodeDstOffs P.L.bundle.bss ci c.layerCount)[1 + si]'(by simp [llmDecodeDstOffs, llmLayerKvDsts_length]; omega) =
        (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewDecBytes, P.L.bundle.bss.kvNewDecBytes) := by
      have hIdxS : (llmDecodeDstOffs P.L.bundle.bss ci c.layerCount)[1 + si]'(by simp [llmDecodeDstOffs, llmLayerKvDsts_length]; omega) =
          (llmDecodeDstOffs P.L.bundle.bss ci c.layerCount)[si + 1]'(by simp [llmDecodeDstOffs, llmLayerKvDsts_length]; omega) := by
        congr 1; omega
      rw [hIdxS]; unfold llmDecodeDstOffs; rw [List.getElem_cons_succ]
      exact llmLayerKvDsts_getElem _ _ _ si hsi
    rwa [hEqLoc] at h1

-- ============================================================================
-- 2. Phase Helpers for One Iteration of `dec_core_chunk_loop`
-- ============================================================================

theorem dec_chunk_phase1_chain {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {wBase : BitVec 64} {slotIdx ci : Nat}
    {xCur cos sin mask : Machine.Surface UInt16}
    {kCache vCache : Array (Machine.Surface UInt16)}
    {s : VaneState} {tr : List VaneEffect}
    (hs : slotIdx < spec.maxSlots) (hci : ci < spec.decodeChunks.size)
    (hXD : SurfaceHasDims { c := spec.hiddenSize, h := 1, w := 1 } xCur)
    (hCosD : SurfaceHasDims { c := 1, h := spec.headDim / 2, w := 1 } cos)
    (hSinD : SurfaceHasDims { c := 1, h := spec.headDim / 2, w := 1 } sin)
    (hMaskD : SurfaceHasDims { c := 1, h := 1, w := spec.ctxLen } mask)
    (hXC : SurfaceClean xCur) (hCosC : SurfaceClean cos) (hSinC : SurfaceClean sin) (hMaskC : SurfaceClean mask)
    (hkSz : kCache.size = spec.numLayers) (hvSz : vCache.size = spec.numLayers)
    (hkD : ∀ l (hl : l < spec.numLayers), SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (kCache[l]'(hkSz.symm ▸ hl)))
    (hvD : ∀ l (hl : l < spec.numLayers), SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (vCache[l]'(hvSz.symm ▸ hl)))
    (hkC : ∀ l (hl : l < spec.numLayers), SurfaceClean (kCache[l]'(hkSz.symm ▸ hl)))
    (hvC : ∀ l (hl : l < spec.numLayers), SurfaceClean (vCache[l]'(hvSz.symm ▸ hl)))
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt 1066)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hwt : WeightsMappedOk P.L s.cpu.mem wBase srv.bundleBytes.size)
    (hAneOpen : ∀ j < P.L.bundle.numProgs, isAneFd s.cpu.os (BitVec.ofNat 64 (5 + j)) = true)
    (hSlotFds : ∀ j < P.L.bundle.numProgs, s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) = BitVec.ofNat 64 (5 + j))
    (hAneSlots : ∀ j (hj : j < P.L.bundle.numProgs),
      let vh := P.progVh j (P.progsLen.symm ▸ hj)
      ∃ prog : AneLoadedProg,
        s.dev.ane.slots (BitVec.ofNat 64 (5 + j)) = some (some prog) ∧
        prog.hwx = vh.hwx ∧ prog.info = vh.info ∧ prog.sections = vh.sections ∧
        verifyHwxTasksWithFootprints prog.hwx prog.info true = .ok (prog.summary, prog.fps))
    (hXMem : s.cpu.mem.readBytes (llmBssAddr P.L (if ci % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff))
      P.L.bundle.bss.xDecBytes = surfaceToBytes xCur)
    (hCosMem : s.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.cosScratchOff) P.L.bundle.bss.ropeDecBytes = surfaceToBytes cos)
    (hSinMem : s.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.sinScratchOff) P.L.bundle.bss.ropeDecBytes = surfaceToBytes sin)
    (hMaskMem : s.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.maskScratchOff) P.L.bundle.bss.maskDecBytes = surfaceToBytes mask)
    (hkMem : ∀ l (hl : l < spec.numLayers),
      s.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes = surfaceToBytes (kCache[l]'(hkSz.symm ▸ hl)))
    (hvMem : ∀ l (hl : l < spec.numLayers),
      s.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes = surfaceToBytes (vCache[l]'(hvSz.symm ▸ hl)))
    (hx16 : s.cpu.readReg64 (.gpr 16#5) = BitVec.ofNat 64 ci)
    (hx17 : s.cpu.readReg64 (.gpr 17#5) = llmRodataAddr (P.L.decTableOff + 64 * ci))
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (hx20 : s.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff)
    (hx22 : s.cpu.readReg64 (.gpr 22#5) = wBase)
    (hx23 : s.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff)
    (hx26 : s.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride))
    (hcont : ∀ outSurfs s1 tr1,
      evalOnnxBytes (spec.decodeChunks[ci]'hci).rawOnnx spec.compileOpts
        (buildDecodeChunkInputsAux kCache vCache (spec.decodeChunks[ci]'hci).layerStart 0
          (spec.decodeChunks[ci]'hci).layerCount #[xCur, cos, sin, mask]) = .ok outSurfs →
      ∀ (hOutSz : outSurfs.size = 1 + 2 * (spec.decodeChunks[ci]'hci).layerCount),
      SurfaceHasDims { c := spec.hiddenSize, h := 1, w := 1 } (outSurfs[0]'(by omega)) →
      (∀ si (hsi : si < 2 * (spec.decodeChunks[ci]'hci).layerCount),
        SurfaceHasDims { c := spec.numKVHeads, h := 1, w := spec.headDim } (outSurfs[1 + si]'(by omega))) →
      s1.cpu.mem.readBytes (llmBssAddr P.L (if ci % 2 == 0 then P.L.bundle.bss.xBufBOff else P.L.bundle.bss.xBufAOff))
        P.L.bundle.bss.xDecBytes = surfaceToBytes (outSurfs[0]'(by omega)) →
      (∀ si (hsi : si < 2 * (spec.decodeChunks[ci]'hci).layerCount),
        s1.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewDecBytes))
          P.L.bundle.bss.kvNewDecBytes = surfaceToBytes (outSurfs[1 + si]'(by omega))) →
      s1.cpu.status = .Running →
      s1.cpu.pc = pcAt 1071 →
      MemFramePreserved s.cpu.mem s1.cpu.mem →
      (∀ a,
        (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
        s1.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      (∀ off, P.L.bundle.bss.cosScratchOff ≤ off → off < P.L.bundle.bss.kvNewScratchOff →
        s1.cpu.mem.read8 (llmBssAddr P.L off) = s.cpu.mem.read8 (llmBssAddr P.L off)) →
      s1.cpu.os = s.cpu.os →
      s1.dev = s.dev →
      accelExecCount tr1 = accelExecCount tr + (P.decChunksBound ci hci).plan.stages.size →
      aneOpenCount tr1 = aneOpenCount tr →
      aneLoadCount tr1 = aneLoadCount tr →
      aneCloseCount tr1 = aneCloseCount tr →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s1 tr1) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hOrd := llmBss_chain_order P.L
  have hDecSzLt : spec.decodeChunks.size < 2 ^ 32 := decodeChunks_size_lt_pow32 P
  have hcode := hmem.codeLoaded
  have hCfg48 := llmCfg_at hmem 48 (by decide) (by rw [P.L.cfg_fields_eq, P.decChunksLen]; rfl)
  have hCondF : ConditionHolds .CS
      (AddWithCarry64 (BitVec.ofNat 64 ci) (~~~(BitVec.ofNat 64 spec.decodeChunks.size)) true).2 = false := by
    rw [condHolds_hs_after_cmp64, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  refine ls_ldr64 1066 .x0 (.gpr 19#5) 0x180#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x180#64)
    (BitVec.ofNat 64 spec.decodeChunks.size) hrun hpc hcode (by simp [hx19]) hCfg48.1 hCfg48.2.1 ?_
  refine ls_cmpReg 1067 (.gpr 16#5) .x0 (by simp [hrun]) rfl hcode ?_
  refine ls_bCond_false 1068 .CS 0x80#64 (by simp [hrun]) rfl hcode
    (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
          show (16#5 == 31#5) = false by decide, show (16#5 == 0#5) = false by decide,
          show (0#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx16]
        exact hCondF) ?_
  refine ls_movReg 1069 .x0 (.gpr 17#5) (llmRodataAddr (P.L.decTableOff + 64 * ci))
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx17]) ?_
  refine ls_bl 1070 673 0xfffffffffffff9cc#64 (by simp [hrun]) rfl hcode ?_
  let c := spec.decodeChunks[ci]'hci
  let B := P.decChunksBound ci hci
  let frame := buildDecodeChunkInputsAux kCache vCache c.layerStart 0 c.layerCount #[xCur, cos, sin, mask]
  have hKvTotMulEq : 2 * c.layerCount * P.L.bundle.bss.kvNewDecBytes =
      2 * (spec.decodeChunks[ci]'hci).layerCount * P.L.bundle.bss.kvNewDecBytes := rfl
  obtain ⟨hInLocsSz, hDimsIn, hNN, hNorm, hInputsMem⟩ :=
    dec_chunk_inputs_ok (wBase := wBase) hci hXD hCosD hSinD hMaskD hXC hCosC hSinC hMaskC
      hkSz hvSz hkD hvD hkC hvC hXMem hCosMem hSinMem hMaskMem hkMem hvMem
  have hInLocs := llmDecodeGraphInLocs_valid P hs hci
  have hDstValid := llmDecodeDstOffs_valid P hci
  refine fn_run_chunk_chain_spec (P := P) (ctx := ctx) (B := B)
    (chunkDescOff := P.L.decTableOff + 64 * ci)
    (wBase := wBase) (kvSlotOff := P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride)
    (retPc := pcAt 1071) (frame := frame)
    (P.L.decChunkTable_at ci (P.decChunksLen.symm ▸ hci))
    hInLocs hInLocsSz hDstValid hDimsIn hNN hNorm hInputsMem
    (by simp [hrun]) rfl hmem hwt hAneOpen hSlotFds hAneSlots
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, hx20])
    (by simp [readReg64_writeReg64_gpr, hx22])
    (by simp [readReg64_writeReg64_gpr, hx23])
    (by simp [readReg64_writeReg64_gpr, hx26])
    (by simp [readReg64_writeReg64_gpr]) ?_
  intro outSurfs s1 tr1 hEvalOk h1r h1pc hf1 hOutMem1 hOutUnch1 hos1 hdev1 hEx1 hOp1 hLd1 hCl1 h1reg
  obtain ⟨hOutSz, hOut0Dim, hOutKvDim, hOut0Mem1, hOutKvMem1⟩ :=
    dec_chunk_outs_info hci hDimsIn hNN hNorm hEvalOk hOutMem1.1 hOutMem1.2
  have hXLe := P.L.bssBounds.xDec_le_xBuf
  have hScrLe := B.hScratchLe
  have hKvTot := P.hMaxDecLayers ci hci
  have h1_unch : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
      s1.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a haLA haScr =>
    hOutUnch1 a haLA (fun k hk => haScr (P.L.bundle.bss.stageScratchOff + k) (by omega) (by omega))
      (fun p hp k hk => by have hpV := hDstValid.1 p hp; exact haScr (p.1 + k) (by omega) (by omega))
  have h1_mid : ∀ off, P.L.bundle.bss.cosScratchOff ≤ off → off < P.L.bundle.bss.kvNewScratchOff →
      s1.cpu.mem.read8 (llmBssAddr P.L off) = s.cpu.mem.read8 (llmBssAddr P.L off) := fun off ho1 ho2 => by
    apply hOutUnch1 _ (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
    intro p hp j hj
    simp only [llmDecodeDstOffs, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact llmBss_addr_ne_of_lt P.L (by omega) (by split <;> omega) (by split <;> omega)
    · rcases List.getElem_of_mem hp' with ⟨idx', hidx', rfl⟩
      have hLoc := llmLayerKvDsts_getElem P.L.bundle.bss.kvNewScratchOff P.L.bundle.bss.kvNewDecBytes c.layerCount idx' (by simpa [llmLayerKvDsts_length] using hidx')
      rw [hLoc] at hj ⊢; dsimp only at hj ⊢
      have hS1 : (idx' + 1) * P.L.bundle.bss.kvNewDecBytes ≤ 2 * c.layerCount * P.L.bundle.bss.kvNewDecBytes :=
        Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (by simpa [llmLayerKvDsts_length] using hidx'))
      rw [Nat.add_mul, Nat.one_mul] at hS1
      exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
  refine hcont outSurfs s1 tr1 hEvalOk hOutSz hOut0Dim hOutKvDim hOut0Mem1 hOutKvMem1
    h1r h1pc hf1 h1_unch h1_mid hos1 hdev1 hEx1 hOp1 hLd1 hCl1 ?_
  intro r hr1 hr2
  rw [h1reg r hr1 hr2]
  have hne0 : r ≠ 0#5 := by intro h; subst h; simp at hr1
  have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
  have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
  simp [readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hne30, beq_false_of_ne hne0]

theorem dec_chunk_phase2_nan_x {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {ci : Nat} {retPc : BitVec 64} {outSurfs : Array (Machine.Surface UInt16)}
    {s1 : VaneState} {tr1 : List VaneEffect}
    (hci : ci < spec.decodeChunks.size)
    (hOutSz : outSurfs.size = 1 + 2 * (spec.decodeChunks[ci]'hci).layerCount)
    (hOut0Dim : SurfaceHasDims { c := spec.hiddenSize, h := 1, w := 1 } (outSurfs[0]'(by omega)))
    (hOut0Mem1 : s1.cpu.mem.readBytes (llmBssAddr P.L (if ci % 2 == 0 then P.L.bundle.bss.xBufBOff else P.L.bundle.bss.xBufAOff))
      P.L.bundle.bss.xDecBytes = surfaceToBytes (outSurfs[0]'(by omega)))
    (h1r : s1.cpu.status = .Running) (h1pc : s1.cpu.pc = pcAt 1071)
    (h1mem : LlmMemOk P.L ctx s1.cpu.mem)
    (h1_x16 : s1.cpu.readReg64 (.gpr 16#5) = BitVec.ofNat 64 ci)
    (h1_x17 : s1.cpu.readReg64 (.gpr 17#5) = llmRodataAddr (P.L.decTableOff + 64 * ci))
    (h1_x19 : s1.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (h1_x27 : s1.cpu.readReg64 (.gpr 27#5) = retPc)
    (hNanCont : ∀ badX sF,
      firstNaNInSurface (outSurfs[0]'(by omega)) = some badX →
      sF.cpu.status = .Running →
      sF.cpu.pc = retPc →
      MemFramePreserved s1.cpu.mem sF.cpu.mem →
      (∀ a, (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
        sF.cpu.mem.read8 a = s1.cpu.mem.read8 a) →
      sF.cpu.os = s1.cpu.os → sF.dev = s1.dev →
      sF.cpu.readReg64 .x0 = 1#64 →
      (sF.cpu.readReg64 .x1).truncate 32 = ci.toUInt32.toBitVec →
      (sF.cpu.readReg64 .x2).truncate 32 = badX.toUInt32.toBitVec →
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 27#5 → sF.cpu.readReg64 (.gpr r) = s1.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done sF tr1)
    (hOkCont : ∀ s2,
      firstNaNInSurface (outSurfs[0]'(by omega)) = none →
      s2.cpu.status = .Running →
      s2.cpu.pc = pcAt 1074 →
      MemFramePreserved s1.cpu.mem s2.cpu.mem →
      s2.cpu.readReg64 .x0 = 0#64 →
      s2.cpu.readReg64 .x1 = BitVec.ofNat 64 (P.L.bundle.bss.xDecBytes / 2) →
      s2.cpu.mem.readBytes (llmBssAddr P.L (if ci % 2 == 0 then P.L.bundle.bss.xBufBOff else P.L.bundle.bss.xBufAOff))
        P.L.bundle.bss.xDecBytes = surfaceToBytes (canonicalizeNegZeroSurface (outSurfs[0]'(by omega))) →
      (∀ a, (∀ j < P.L.bundle.bss.xDecBytes,
        a ≠ llmBssAddr P.L ((if ci % 2 == 0 then P.L.bundle.bss.xBufBOff else P.L.bundle.bss.xBufAOff) + j)) →
        s2.cpu.mem.read8 a = s1.cpu.mem.read8 a) →
      s2.cpu.os = s1.cpu.os → s2.dev = s1.dev →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s2.cpu.readReg64 (.gpr r) = s1.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s2 tr1) :
    VaneServerStepReachesTrace .h17 done s1 tr1 := by
  let xOutOff := if ci % 2 == 0 then P.L.bundle.bss.xBufBOff else P.L.bundle.bss.xBufAOff
  let B := P.decChunksBound ci hci
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have h1code := h1mem.codeLoaded
  have hDescTail := llmChunkDesc_tail_read64s h1mem (P.L.decChunkTable_at ci (P.decChunksLen.symm ▸ hci))
  have hRdXOut : (P.L.decChunks[ci]'(P.decChunksLen.symm ▸ hci)).xOutBssOff = xOutOff := by
    rw [B.hRodata.2.2.2.2.1, B.hXOut]
  have hCfg44 := llmCfg_at h1mem 44 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hXDecMod2 : P.L.bundle.bss.xDecBytes % 2 = 0 := by
    have h64 := llmSurfSpan_mod64 spec.hiddenSize 1 1; rw [P.hBssFields.2.2.2.2.2.1]; omega
  have hXLe := P.L.bssBounds.xDec_le_xBuf
  have hXDecFit : xOutOff + P.L.bundle.bss.xDecBytes ≤ P.L.seg1MemSz := by dsimp only [xOutOff]; split <;> omega
  refine ls_ldr64 1071 .x0 (.gpr 17#5) 32#64 (llmRodataAddr (P.L.decTableOff + 64 * ci) + 32#64)
    (llmBssAddr P.L xOutOff) h1r h1pc h1code (by rw [h1_x17])
    hDescTail.1.1 (by rw [hDescTail.1.2.1, hRdXOut]) ?_
  refine ls_ldr64 1072 .x1 (.gpr 19#5) 0x160#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x160#64)
    (BitVec.ofNat 64 P.L.bundle.bss.xDecBytes) (by simp [h1r]) rfl h1code
    (by simp [readReg64_writeReg64_gpr, h1_x19]) hCfg44.1 hCfg44.2.1 ?_
  refine ls_bl 1073 589 0xfffffffffffff870#64 (by simp [h1r]) rfl h1code ?_
  refine fn_check_nan_canon_spec (ptr := llmBssAddr P.L xOutOff) (retPc := pcAt 1074)
    (n := P.L.bundle.bss.xDecBytes / 2) (by omega)
    (by simp [h1r]) rfl h1code
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, show 2 * (P.L.bundle.bss.xDecBytes / 2) = P.L.bundle.bss.xDecBytes by omega])
    (by simp [readReg64_writeReg64_gpr])
    (llmBss_canRead h1mem (by omega)) (llmBss_canWrite h1mem (by omega)) ?_
  intro s2 h2r h2pc hf2 hOutUnch2 hos2 hdev2 h2reg hNanX
  have h2code := (llmMemOk_of_frame h1mem hf2).codeLoaded
  have h2_reg_eq : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
      s2.cpu.readReg64 (.gpr r) = s1.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => by
    have hne : ∀ k, k < 15 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
      subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
    rw [h2reg r (hne 0 (by omega) (by omega)) (hne 1 (by omega) (by omega)) (hne 3 (by omega) (by omega))
      (hne 4 (by omega) (by omega)) (hne 9 (by omega) (by omega)) (hne 10 (by omega) (by omega))
      (hne 11 (by omega) (by omega)) (hne 12 (by omega) (by omega)) (hne 13 (by omega) (by omega))
      (hne 14 (by omega) (by omega))]
    have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
    have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
    simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hne30,
      beq_false_of_ne (hne 1 (by omega) (by omega)), beq_false_of_ne (hne 0 (by omega) (by omega)),
      Bool.false_eq_true, ↓reduceIte]
  have hOut0Sz : (outSurfs[0]'(by omega)).size = P.L.bundle.bss.xDecBytes / 2 := by
    rw [surfaceHasDims_size hOut0Dim]; dsimp only; rw [← P.hBssFields.2.2.2.2.2.1]
  have hXOutBytesEq : s1.cpu.mem.readBytes (llmBssAddr P.L xOutOff) (2 * (P.L.bundle.bss.xDecBytes / 2)) =
      surfaceToBytes (outSurfs[0]'(by omega)) := by
    rwa [show 2 * (P.L.bundle.bss.xDecBytes / 2) = P.L.bundle.bss.xDecBytes by omega]
  have hNanXEq : firstNaNInSurface (memReadU16Surface s1.cpu.mem (llmBssAddr P.L xOutOff) (P.L.bundle.bss.xDecBytes / 2)) =
      firstNaNInSurface (outSurfs[0]'(by omega)) := by
    rw [← hOut0Sz]; exact firstNaNInSurface_memRead_eq (hOut0Sz ▸ hXOutBytesEq)
  change (match firstNaNInSurface (memReadU16Surface s1.cpu.mem (llmBssAddr P.L xOutOff) (P.L.bundle.bss.xDecBytes / 2)) with
    | none => s2.cpu.readReg64 .x0 = 0#64 ∧
        s2.cpu.readReg64 .x1 = BitVec.ofNat 64 (P.L.bundle.bss.xDecBytes / 2) ∧
        memReadU16Surface s2.cpu.mem (llmBssAddr P.L xOutOff) (P.L.bundle.bss.xDecBytes / 2) =
          canonicalizeNegZeroSurface (memReadU16Surface s1.cpu.mem (llmBssAddr P.L xOutOff) (P.L.bundle.bss.xDecBytes / 2))
    | some badIdx => s2.cpu.readReg64 .x0 = 1#64 ∧ s2.cpu.readReg64 .x1 = BitVec.ofNat 64 badIdx) at hNanX
  cases hFX : firstNaNInSurface (outSurfs[0]'(by omega)) with
  | some badX =>
    rw [hNanXEq, hFX] at hNanX; rcases hNanX with ⟨h2_x0, h2_x1⟩
    refine ls_cbnz_true 1074 1090 .x0 0x40#64 h2r h2pc h2code (by rw [h2_x0]; decide) ?_
    refine ls_movReg 1090 .x2 .x1 (BitVec.ofNat 64 badX) (by simp [h2r]) rfl h2code (by simp [h2_x1]) ?_
    refine ls_movReg 1091 .x1 (.gpr 16#5) (BitVec.ofNat 64 ci) (by simp [h2r]) rfl h2code
      (by simp [readReg64_writeReg64_gpr, h2_reg_eq 16#5 (by decide) (by decide), h1_x16]) ?_
    refine ls_movz 1092 .x0 1#16 0 1#64 (by simp [h2r]) rfl h2code ?_
    refine ls_movReg 1093 (.gpr 30#5) (.gpr 27#5) retPc (by simp [h2r]) rfl h2code
      (by simp [readReg64_writeReg64_gpr, h2_reg_eq 27#5 (by decide) (by decide), h1_x27]) ?_
    refine ls_ret 1094 retPc (by simp [h2r]) rfl h2code (by simp [readReg64_writeReg64_gpr]) ?_
    refine hNanCont badX _ hFX (by simp [h2r]) rfl hf2
      (fun a haScr => hOutUnch2 a fun j hj => by
        rw [llmBssAddr_add]; exact haScr (xOutOff + j) (by dsimp only [xOutOff]; split <;> omega) (by dsimp only [xOutOff]; split <;> omega))
      hos2 hdev2 (by simp [readReg64_writeReg64_gpr])
      (by simp [readReg64_writeReg64_gpr]; rfl) (by simp [readReg64_writeReg64_gpr]; rfl) ?_
    intro r hr1 hr2 _
    have hne : ∀ k, k < 16 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
      subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
    have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
    have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
    simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hne30,
      beq_false_of_ne (hne 0 (by omega) (by omega)), beq_false_of_ne (hne 1 (by omega) (by omega)),
      beq_false_of_ne (hne 2 (by omega) (by omega)), Bool.false_eq_true, ↓reduceIte]
    exact h2_reg_eq r (by omega) hr2
  | none =>
    rw [hNanXEq, hFX] at hNanX; rcases hNanX with ⟨h2_x0, h2_x1, h2_xCanon⟩
    have h2_xNextMem : s2.cpu.mem.readBytes (llmBssAddr P.L xOutOff) P.L.bundle.bss.xDecBytes =
        surfaceToBytes (canonicalizeNegZeroSurface (outSurfs[0]'(by omega))) := by
      have h1 := readBytes_canonicalize_of_memRead (hOut0Sz ▸ hXOutBytesEq) (hOut0Sz ▸ h2_xCanon)
      rwa [hOut0Sz, show 2 * (P.L.bundle.bss.xDecBytes / 2) = P.L.bundle.bss.xDecBytes by omega] at h1
    exact hOkCont s2 hFX h2r h2pc hf2 h2_x0 h2_x1 h2_xNextMem
      (fun a ha => hOutUnch2 a fun j hj => by rw [llmBssAddr_add]; exact ha j (by omega))
      hos2 hdev2 h2_reg_eq

theorem dec_chunk_phase3_nan_kv {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {ci : Nat} {retPc : BitVec 64} {outSurfs : Array (Machine.Surface UInt16)}
    {s2 : VaneState} {tr1 : List VaneEffect}
    (hci : ci < spec.decodeChunks.size)
    (hOutSz : outSurfs.size = 1 + 2 * (spec.decodeChunks[ci]'hci).layerCount)
    (hOutKvDim : ∀ si (hsi : si < 2 * (spec.decodeChunks[ci]'hci).layerCount),
      SurfaceHasDims { c := spec.numKVHeads, h := 1, w := spec.headDim } (outSurfs[1 + si]'(by omega)))
    (hOutKvMem2 : ∀ si (hsi : si < 2 * (spec.decodeChunks[ci]'hci).layerCount),
      s2.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewDecBytes))
        P.L.bundle.bss.kvNewDecBytes = surfaceToBytes (outSurfs[1 + si]'(by omega)))
    (h2r : s2.cpu.status = .Running) (h2pc : s2.cpu.pc = pcAt 1074)
    (h2mem : LlmMemOk P.L ctx s2.cpu.mem)
    (h2_x0 : s2.cpu.readReg64 .x0 = 0#64)
    (h2_x1 : s2.cpu.readReg64 .x1 = BitVec.ofNat 64 (P.L.bundle.bss.xDecBytes / 2))
    (h2_x16 : s2.cpu.readReg64 (.gpr 16#5) = BitVec.ofNat 64 ci)
    (h2_x17 : s2.cpu.readReg64 (.gpr 17#5) = llmRodataAddr (P.L.decTableOff + 64 * ci))
    (h2_x19 : s2.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (h2_x27 : s2.cpu.readReg64 (.gpr 27#5) = retPc)
    (hNanCont : ∀ badKv sF,
      firstNaNInSurfacesAux (outSurfs.toList.drop 1) 0 = some badKv →
      sF.cpu.status = .Running →
      sF.cpu.pc = retPc →
      MemFramePreserved s2.cpu.mem sF.cpu.mem →
      (∀ a, (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
        sF.cpu.mem.read8 a = s2.cpu.mem.read8 a) →
      sF.cpu.os = s2.cpu.os → sF.dev = s2.dev →
      sF.cpu.readReg64 .x0 = 1#64 →
      (sF.cpu.readReg64 .x1).truncate 32 = ci.toUInt32.toBitVec →
      (sF.cpu.readReg64 .x2).truncate 32 = (P.L.bundle.bss.xDecBytes / 2 + badKv).toUInt32.toBitVec →
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 27#5 → sF.cpu.readReg64 (.gpr r) = s2.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done sF tr1)
    (hOkCont : ∀ s3,
      firstNaNInSurfacesAux (outSurfs.toList.drop 1) 0 = none →
      (∀ si (hsi : si < 2 * (spec.decodeChunks[ci]'hci).layerCount), firstNaNInSurface (outSurfs[1 + si]'(by omega)) = none) →
      (∀ si (hsi : si < 2 * (spec.decodeChunks[ci]'hci).layerCount),
        s3.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewDecBytes))
          P.L.bundle.bss.kvNewDecBytes = surfaceToBytes (canonicalizeNegZeroSurface (outSurfs[1 + si]'(by omega)))) →
      s3.cpu.status = .Running →
      s3.cpu.pc = pcAt 1082 →
      MemFramePreserved s2.cpu.mem s3.cpu.mem →
      s3.cpu.readReg64 .x0 = 0#64 →
      (∀ a, (∀ j < 2 * (spec.decodeChunks[ci]'hci).layerCount * P.L.bundle.bss.kvNewDecBytes,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + j)) →
        s3.cpu.mem.read8 a = s2.cpu.mem.read8 a) →
      s3.cpu.os = s2.cpu.os → s3.dev = s2.dev →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s3.cpu.readReg64 (.gpr r) = s2.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s3 tr1) :
    VaneServerStepReachesTrace .h17 done s2 tr1 := by
  let c := spec.decodeChunks[ci]'hci
  let B := P.decChunksBound ci hci
  have hcCntEq : c.layerCount = (spec.decodeChunks[ci]'hci).layerCount := rfl
  have hKvTotMulEq : 2 * c.layerCount * P.L.bundle.bss.kvNewDecBytes =
      2 * (spec.decodeChunks[ci]'hci).layerCount * P.L.bundle.bss.kvNewDecBytes := rfl
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have h2code := h2mem.codeLoaded
  have hDescTail := llmChunkDesc_tail_read64s h2mem (P.L.decChunkTable_at ci (P.decChunksLen.symm ▸ hci))
  have hRdCnt : (P.L.decChunks[ci]'(P.decChunksLen.symm ▸ hci)).count = c.layerCount := by
    rw [B.hRodata.2.2.2.2.2.2.1, B.hCount]
  have hCfg34 := llmCfg_bss_at h2mem 34 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg41 := llmCfg_at h2mem 41 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hKvNewMod2 : P.L.bundle.bss.kvNewDecBytes % 2 = 0 := by
    have h64 := llmSurfSpan_mod64 spec.numKVHeads 1 spec.headDim; rw [P.hBssFields.2.2.2.1]; omega
  have hKvNewTotLe : 2 * c.layerCount * P.L.bundle.bss.kvNewDecBytes ≤ P.L.bssBounds.kvNewScratchBytes :=
    P.hMaxDecLayers ci hci
  have hKvNewFit : P.L.bundle.bss.kvNewScratchOff + 2 * c.layerCount * P.L.bundle.bss.kvNewDecBytes ≤ P.L.seg1MemSz := by omega
  have hKvNewN : 2 * (2 * c.layerCount * (P.L.bundle.bss.kvNewDecBytes / 2)) =
      2 * c.layerCount * P.L.bundle.bss.kvNewDecBytes := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 * c.layerCount), Nat.mul_assoc]; congr 1; omega
  refine ls_cbnz_false 1074 .x0 0x40#64 h2r h2pc h2code h2_x0 ?_
  refine ls_movReg 1075 (.gpr 15#5) .x1 (BitVec.ofNat 64 (P.L.bundle.bss.xDecBytes / 2))
    (by simp [h2r]) rfl h2code (by simp [h2_x1]) ?_
  refine ls_ldr64 1076 .x0 (.gpr 19#5) 0x110#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x110#64)
    (llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff) (by simp [h2r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr, h2_x19]) hCfg34.1 hCfg34.2.1 ?_
  refine ls_ldr64 1077 .x1 (.gpr 17#5) 48#64 (llmRodataAddr (P.L.decTableOff + 64 * ci) + 48#64)
    (BitVec.ofNat 64 c.layerCount) (by simp [h2r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr, h2_x17])
    hDescTail.2.2.1 (by change s2.cpu.mem.read64 _ = _; rw [hDescTail.2.2.2.1, hRdCnt]) ?_
  refine ls_addRegLsl 1078 .x1 .x1 .x1 0 (BitVec.ofNat 64 (2 * c.layerCount)) (by simp [h2r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr, bv64_add_self_ofNat]) ?_
  refine ls_ldr64 1079 .x2 (.gpr 19#5) 0x148#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x148#64)
    (BitVec.ofNat 64 P.L.bundle.bss.kvNewDecBytes) (by simp [h2r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr, h2_x19]) hCfg41.1 hCfg41.2.1 ?_
  refine ls_mul 1080 .x1 .x1 .x2 (BitVec.ofNat 64 (2 * c.layerCount * P.L.bundle.bss.kvNewDecBytes))
    (by simp [h2r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr, bv64_mul_nat (a := 2 * c.layerCount) (b := P.L.bundle.bss.kvNewDecBytes) (by omega)]) ?_
  refine ls_bl 1081 589 0xfffffffffffff850#64 (by simp [h2r]) rfl h2code ?_
  apply srv_with_state; intro s2b hs2b
  have h2b_mem : s2b.cpu.mem = s2.cpu.mem := by rw [hs2b]; rfl
  have h2b_os : s2b.cpu.os = s2.cpu.os := by rw [hs2b]; rfl
  have h2b_dev : s2b.dev = s2.dev := by rw [hs2b]
  refine fn_check_nan_canon_spec (ptr := llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff)
    (retPc := pcAt 1082) (n := 2 * c.layerCount * (P.L.bundle.bss.kvNewDecBytes / 2))
    (by omega) (by rw [hs2b]; simp [h2r]) (by rw [hs2b]; rfl) (h2b_mem ▸ h2code)
    (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs2b]; simp [readReg64_writeReg64_gpr, hKvNewN])
    (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
    (h2b_mem ▸ llmBss_canRead h2mem (by rw [hKvNewN]; exact hKvNewFit))
    (h2b_mem ▸ llmBss_canWrite h2mem (by rw [hKvNewN]; exact hKvNewFit)) ?_
  intro s3 h3r h3pc hf3' hOutUnch3' hos3' hdev3' h3reg hNanKv
  have hf3 : MemFramePreserved s2.cpu.mem s3.cpu.mem := h2b_mem ▸ hf3'
  have h3code := (llmMemOk_of_frame h2mem hf3).codeLoaded
  have h3_x15 : s3.cpu.readReg64 (.gpr 15#5) = BitVec.ofNat 64 (P.L.bundle.bss.xDecBytes / 2) := by
    rw [h3reg 15#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2b]
    simp [readReg64_writeReg64_gpr]
  have h3_reg_eq : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
      s3.cpu.readReg64 (.gpr r) = s2.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => by
    have hne : ∀ k, k < 16 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
      subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
    rw [h3reg r (hne 0 (by omega) (by omega)) (hne 1 (by omega) (by omega)) (hne 3 (by omega) (by omega))
      (hne 4 (by omega) (by omega)) (hne 9 (by omega) (by omega)) (hne 10 (by omega) (by omega))
      (hne 11 (by omega) (by omega)) (hne 12 (by omega) (by omega)) (hne 13 (by omega) (by omega))
      (hne 14 (by omega) (by omega)), hs2b]
    have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
    have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
    simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hne30,
      beq_false_of_ne (hne 15 (by omega) (by omega)), beq_false_of_ne (hne 2 (by omega) (by omega)),
      beq_false_of_ne (hne 1 (by omega) (by omega)), beq_false_of_ne (hne 0 (by omega) (by omega)),
      Bool.false_eq_true, ↓reduceIte]
  have hTailLen : (outSurfs.toList.drop 1).length = 2 * c.layerCount := by simp [hOutSz, hcCntEq]
  have hKvHalfEq : ∀ si (hsi : si < 2 * c.layerCount),
      (outSurfs[1 + si]'(by omega)).size = P.L.bundle.bss.kvNewDecBytes / 2 := fun si hsi => by
    rw [surfaceHasDims_size (hOutKvDim si hsi)]; dsimp only; rw [← P.hBssFields.2.2.2.1]
  have hNanKvEq : firstNaNInSurface
        (memReadU16Surface s2.cpu.mem (llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff)
          (2 * c.layerCount * (P.L.bundle.bss.kvNewDecBytes / 2))) =
      firstNaNInSurfacesAux (outSurfs.toList.drop 1) 0 := by
    have h1 := firstNaNInSurfacesAux_eq_memRead s2.cpu.mem
      (llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff) (P.L.bundle.bss.kvNewDecBytes / 2) 0 (outSurfs.toList.drop 1)
      (fun sf hsf => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsf
        simpa [List.getElem_drop, Nat.add_comm] using hKvHalfEq j (hTailLen ▸ hj))
      (fun j hj => by
        rw [llmBssAddr_add, show 2 * (P.L.bundle.bss.kvNewDecBytes / 2) = P.L.bundle.bss.kvNewDecBytes by omega]
        simpa [List.getElem_drop, Nat.add_comm] using hOutKvMem2 j (hTailLen ▸ hj))
    rw [hTailLen] at h1; simpa using h1.symm
  rw [h2b_mem] at hNanKv; dsimp only at hNanKv
  cases hFKv : firstNaNInSurfacesAux (outSurfs.toList.drop 1) 0 with
  | some badKv =>
    rw [hNanKvEq, hFKv] at hNanKv; rcases hNanKv with ⟨h3_x0, h3_x1⟩
    refine ls_cbnz_true 1082 1095 .x0 0x34#64 h3r h3pc h3code (by rw [h3_x0]; decide) ?_
    refine ls_addRegLsl 1095 .x2 (.gpr 15#5) .x1 0 (BitVec.ofNat 64 (P.L.bundle.bss.xDecBytes / 2 + badKv))
      (by simp [h3r]) rfl h3code (by simp [h3_x15, h3_x1, bv64_add_ofNat_pack]) ?_
    refine ls_movReg 1096 .x1 (.gpr 16#5) (BitVec.ofNat 64 ci) (by simp [h3r]) rfl h3code
      (by simp [readReg64_writeReg64_gpr, h3_reg_eq 16#5 (by decide) (by decide), h2_x16]) ?_
    refine ls_movz 1097 .x0 1#16 0 1#64 (by simp [h3r]) rfl h3code ?_
    refine ls_movReg 1098 (.gpr 30#5) (.gpr 27#5) retPc (by simp [h3r]) rfl h3code
      (by simp [readReg64_writeReg64_gpr, h3_reg_eq 27#5 (by decide) (by decide), h2_x27]) ?_
    refine ls_ret 1099 retPc (by simp [h3r]) rfl h3code (by simp [readReg64_writeReg64_gpr]) ?_
    refine hNanCont badKv _ hFKv (by simp [h3r]) rfl hf3
      (fun a haScr => (hOutUnch3' a fun j hj => by
        rw [llmBssAddr_add]; exact haScr (P.L.bundle.bss.kvNewScratchOff + j) (by omega) (by omega)).trans (by rw [h2b_mem]))
      (hos3'.trans h2b_os) (hdev3'.trans h2b_dev)
      (by simp [readReg64_writeReg64_gpr])
      (by simp [readReg64_writeReg64_gpr]; rfl)
      (by
        simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          show (2#5 == 31#5) = false by decide, show (2#5 == 30#5) = false by decide,
          show (2#5 == 0#5) = false by decide, show (2#5 == 1#5) = false by decide,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]) ?_
    intro r hr1 hr2 _
    have hne : ∀ k, k < 16 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
      subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
    have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
    have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
    simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hne30,
      beq_false_of_ne (hne 0 (by omega) (by omega)), beq_false_of_ne (hne 1 (by omega) (by omega)),
      beq_false_of_ne (hne 2 (by omega) (by omega)), Bool.false_eq_true, ↓reduceIte]
    exact h3_reg_eq r (by omega) hr2
  | none =>
    rw [hNanKvEq, hFKv] at hNanKv; rcases hNanKv with ⟨h3_x0, _, h3_kvCanon⟩
    have hOutKvNN : ∀ si (hsi : si < 2 * c.layerCount), firstNaNInSurface (outSurfs[1 + si]'(by omega)) = none := by
      have hAllNone : ∀ (xs : List (Machine.Surface UInt16)) (b : Nat),
          firstNaNInSurfacesAux xs b = none → ∀ sf ∈ xs, firstNaNInSurface sf = none := by
        intro xs; induction xs with
        | nil => intro _ _ _ hm; cases hm
        | cons sf rest ihx =>
          intro b hnone x hx; unfold firstNaNInSurfacesAux at hnone
          cases hsf : firstNaNInSurface sf with
          | some _ => rw [hsf] at hnone; cases hnone
          | none =>
            rw [hsf] at hnone
            rcases List.mem_cons.mp hx with rfl | hx'
            · exact hsf
            · exact ihx (b + sf.size) hnone x hx'
      intro si hsi
      have hMem : outSurfs[1 + si]'(by omega) ∈ outSurfs.toList.drop 1 := by
        have hGet := List.getElem_mem (l := outSurfs.toList.drop 1) (n := si) (by rw [hTailLen]; exact hsi)
        simpa [List.getElem_drop, Nat.add_comm] using hGet
      exact hAllNone _ 0 hFKv _ hMem
    have h3_kvCanonSlice : ∀ si (hsi : si < 2 * c.layerCount),
        s3.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewDecBytes))
          P.L.bundle.bss.kvNewDecBytes =
          surfaceToBytes (canonicalizeNegZeroSurface (outSurfs[1 + si]'(by omega))) := fun si hsi => by
      have h1 := readBytes_canonicalize_slice (m := s2.cpu.mem) (m' := s3.cpu.mem)
        (kvBase := llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff)
        (kvHalf := P.L.bundle.bss.kvNewDecBytes / 2) (cnt := 2 * c.layerCount)
        (j := si) (sf := outSurfs[1 + si]'(by omega))
        hsi (hKvHalfEq si hsi)
        (by rw [llmBssAddr_add, show 2 * (P.L.bundle.bss.kvNewDecBytes / 2) = P.L.bundle.bss.kvNewDecBytes by omega]
            exact hOutKvMem2 si hsi)
        h3_kvCanon
      rwa [llmBssAddr_add, show 2 * (P.L.bundle.bss.kvNewDecBytes / 2) = P.L.bundle.bss.kvNewDecBytes by omega] at h1
    exact hOkCont s3 hFKv hOutKvNN h3_kvCanonSlice h3r h3pc hf3 h3_x0
      (fun a ha => (hOutUnch3' a fun j hj => by rw [llmBssAddr_add]; exact ha j (by omega)).trans (by rw [h2b_mem]))
      (hos3'.trans h2b_os) (hdev3'.trans h2b_dev) h3_reg_eq

theorem dec_chunk_phase4_write_kv {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {slotIdx pos ci : Nat} {s3 : VaneState} {tr1 : List VaneEffect}
    (hs : slotIdx < spec.maxSlots) (hPosLt : pos < spec.ctxLen) (hci : ci < spec.decodeChunks.size)
    (h3r : s3.cpu.status = .Running) (h3pc : s3.cpu.pc = pcAt 1082)
    (h3mem : LlmMemOk P.L ctx s3.cpu.mem)
    (h3_x0 : s3.cpu.readReg64 .x0 = 0#64)
    (h3_x16 : s3.cpu.readReg64 (.gpr 16#5) = BitVec.ofNat 64 ci)
    (h3_x17 : s3.cpu.readReg64 (.gpr 17#5) = llmRodataAddr (P.L.decTableOff + 64 * ci))
    (h3_x18 : s3.cpu.readReg64 (.gpr 18#5) = BitVec.ofNat 64 pos)
    (h3_x19 : s3.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (h3_x26 : s3.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride))
    (hcont : ∀ s5,
      s5.cpu.status = .Running →
      s5.cpu.pc = pcAt 1066 →
      MemFramePreserved s3.cpu.mem s5.cpu.mem →
      (if pos < spec.ctxLen - 1 then
        (∀ si < 2 * (spec.decodeChunks[ci]'hci).layerCount, ∀ h < spec.numKVHeads, ∀ b < P.L.bundle.bss.kvRowBytes,
          s5.cpu.mem.read8 (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride) +
            BitVec.ofNat 64 (2 * (spec.decodeChunks[ci]'hci).layerStart * P.L.bundle.bss.kvPersistBytes) +
            BitVec.ofNat 64 (si * P.L.bundle.bss.kvPersistBytes + pos * P.L.bundle.bss.kvRowBytes +
              h * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) + b)) =
          s3.cpu.mem.read8 (llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff +
            BitVec.ofNat 64 (si * P.L.bundle.bss.kvNewDecBytes + h * P.L.bundle.bss.kvRowBytes + b))) ∧
        (∀ a,
          (∀ si < 2 * (spec.decodeChunks[ci]'hci).layerCount, ∀ h < spec.numKVHeads, ∀ b < P.L.bundle.bss.kvRowBytes,
            a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride) +
              BitVec.ofNat 64 (2 * (spec.decodeChunks[ci]'hci).layerStart * P.L.bundle.bss.kvPersistBytes) +
              BitVec.ofNat 64 (si * P.L.bundle.bss.kvPersistBytes + pos * P.L.bundle.bss.kvRowBytes +
                h * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) + b)) →
          s5.cpu.mem.read8 a = s3.cpu.mem.read8 a)
       else s5.cpu.mem = s3.cpu.mem) →
      (∀ a,
        (∀ off < P.L.bundle.bss.kvSlotStride,
          a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off)) →
        s5.cpu.mem.read8 a = s3.cpu.mem.read8 a) →
      s5.cpu.os = s3.cpu.os → s5.dev = s3.dev →
      s5.cpu.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (ci + 1) →
      s5.cpu.readReg64 (.gpr 17#5) = llmRodataAddr (P.L.decTableOff + 64 * (ci + 1)) →
      (∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat ≤ 28 → s5.cpu.readReg64 (.gpr r) = s3.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s5 tr1) :
    VaneServerStepReachesTrace .h17 done s3 tr1 := by
  let c := spec.decodeChunks[ci]'hci
  let B := P.decChunksBound ci hci
  have hcStartEq : c.layerStart = (spec.decodeChunks[ci]'hci).layerStart := rfl
  have hcCntEq : c.layerCount = (spec.decodeChunks[ci]'hci).layerCount := rfl
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hSlotFit := llmBss_kvSlot_fit P.L hs
  have hCtxGe2 := specValid_ctxGe2 P.specValid
  have hCtxLt32 := specValid_ctxLt P.specValid
  have hCBnd := specValid_decodeChunk_bounds P.specValid ci hci
  have hKvNewTotLe : 2 * c.layerCount * P.L.bundle.bss.kvNewDecBytes ≤ P.L.bssBounds.kvNewScratchBytes :=
    P.hMaxDecLayers ci hci
  have h3code := h3mem.codeLoaded
  have hDescTail := llmChunkDesc_tail_read64s h3mem (P.L.decChunkTable_at ci (P.decChunksLen.symm ▸ hci))
  have hRdStart : (P.L.decChunks[ci]'(P.decChunksLen.symm ▸ hci)).startIdx = c.layerStart := by
    rw [B.hRodata.2.2.2.2.2.1, B.hStart]
  have hRdCnt : (P.L.decChunks[ci]'(P.decChunksLen.symm ▸ hci)).count = c.layerCount := by
    rw [B.hRodata.2.2.2.2.2.2.1, B.hCount]
  have hCfg18 := llmCfg_at h3mem 18 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg43 := llmCfg_at h3mem 43 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg60 := llmCfg_at h3mem 60 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg34_3 := llmCfg_bss_at h3mem 34 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg39 := llmCfg_at h3mem 39 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg41_3 := llmCfg_at h3mem 41 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg23 := llmCfg_at h3mem 23 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hRowMod8 : P.L.bundle.bss.kvRowBytes % 8 = 0 := by
    rw [P.hBssFields.1]; unfold llmSurfRow; have h := alignUp64_mod (2 * spec.headDim); omega
  have hPersPlaneLe : P.L.bundle.bss.kvRowBytes ≤ (spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes :=
    Nat.le_mul_of_pos_left _ (by omega)
  have hHeadsPersLe : spec.numKVHeads * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) ≤ P.L.bundle.bss.kvPersistBytes := by
    rw [P.hBssFields.2.1, P.hBssFields.1]; exact Nat.le_refl _
  have hMulDstLt : (2 * c.layerStart + 2 * c.layerCount) * P.L.bundle.bss.kvPersistBytes < 2 ^ 64 := by
    have h1 : (2 * c.layerStart + 2 * c.layerCount) * P.L.bundle.bss.kvPersistBytes ≤ P.L.bundle.bss.kvSlotStride := by
      rw [P.L.bssBounds.kvSlotStride_eq]; exact Nat.mul_le_mul_right _ (by omega)
    omega
  have hPersPosFit : ∀ (hPLt : pos < spec.ctxLen - 1),
      pos * P.L.bundle.bss.kvRowBytes + P.L.bundle.bss.kvRowBytes ≤ (spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes := fun hPLt => by
    have h1 : (pos + 1) * P.L.bundle.bss.kvRowBytes ≤ (spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
  have hKvCellInSlot : ∀ (hPLt : pos < spec.ctxLen - 1) (si : Nat) (_hsi : si < 2 * c.layerCount) (h : Nat) (hh : h < spec.numKVHeads),
      2 * c.layerStart * P.L.bundle.bss.kvPersistBytes +
        (si * P.L.bundle.bss.kvPersistBytes + pos * P.L.bundle.bss.kvRowBytes +
          h * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes)) + P.L.bundle.bss.kvRowBytes ≤ P.L.bundle.bss.kvSlotStride := by
    intro hPLt si hsi h hh
    have hPf := hPersPosFit hPLt
    have hH1 : (h + 1) * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) ≤ P.L.bundle.bss.kvPersistBytes :=
      Nat.le_trans (Nat.mul_le_mul_right _ (by omega : h + 1 ≤ spec.numKVHeads)) hHeadsPersLe
    rw [Nat.add_mul, Nat.one_mul] at hH1
    have hS1 : (2 * c.layerStart + si + 1) * P.L.bundle.bss.kvPersistBytes ≤ P.L.bundle.bss.kvSlotStride := by
      rw [P.L.bssBounds.kvSlotStride_eq]; exact Nat.mul_le_mul_right _ (by omega : 2 * c.layerStart + si + 1 ≤ spec.numLayers * 2)
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hS1; omega
  have hSrcCellInNew : ∀ (si : Nat) (hsi : si < 2 * c.layerCount) (h : Nat) (hh : h < spec.numKVHeads),
      si * P.L.bundle.bss.kvNewDecBytes + h * P.L.bundle.bss.kvRowBytes + P.L.bundle.bss.kvRowBytes ≤
        2 * c.layerCount * P.L.bundle.bss.kvNewDecBytes := by
    intro si hsi h hh
    have hH1 : (h + 1) * P.L.bundle.bss.kvRowBytes ≤ P.L.bundle.bss.kvNewDecBytes := by
      rw [P.hBssFields.2.2.2.1, P.hBssFields.1]; unfold llmSurfSpan llmSurfPlane
      rw [Nat.one_mul]; exact Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hH1
    have hS1 : (si + 1) * P.L.bundle.bss.kvNewDecBytes ≤ 2 * c.layerCount * P.L.bundle.bss.kvNewDecBytes :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hS1; omega
  have hPosPoisV : POS_POISONED.toNat = 2 ^ 32 - 1 := rfl
  have hRowPos : 0 < P.L.bundle.bss.kvRowBytes := by
    rw [P.hBssFields.1]; unfold llmSurfRow
    exact Nat.lt_of_lt_of_le (by have hH := specValid_headDimPos P.specValid; omega) (alignUp64_ge (2 * spec.headDim))
  have hPersPos : 0 < P.L.bundle.bss.kvPersistBytes :=
    Nat.lt_of_lt_of_le (Nat.mul_pos (specValid_numKVHeadsPos P.specValid) (Nat.mul_pos (by omega) hRowPos)) hHeadsPersLe
  refine ls_cbnz_false 1082 .x0 0x34#64 h3r h3pc h3code h3_x0 ?_
  refine ls_ldr64 1083 .x0 (.gpr 17#5) 40#64 (llmRodataAddr (P.L.decTableOff + 64 * ci) + 40#64)
    (BitVec.ofNat 64 c.layerStart) (by simp [h3r]) rfl h3code (by simp [h3_x17])
    hDescTail.2.1.1 (by change s3.cpu.mem.read64 _ = _; rw [hDescTail.2.1.2.1, hRdStart]) ?_
  refine ls_ldr64 1084 .x1 (.gpr 17#5) 48#64 (llmRodataAddr (P.L.decTableOff + 64 * ci) + 48#64)
    (BitVec.ofNat 64 c.layerCount) (by simp [h3r]) rfl h3code
    (by simp [readReg64_writeReg64_gpr, h3_x17])
    hDescTail.2.2.1 (by change s3.cpu.mem.read64 _ = _; rw [hDescTail.2.2.2.1, hRdCnt]) ?_
  refine ls_movReg 1085 .x2 (.gpr 18#5) (BitVec.ofNat 64 pos) (by simp [h3r]) rfl h3code
    (by simp [readReg64_writeReg64_gpr, h3_x18]) ?_
  refine ls_bl 1086 935 0xfffffffffffffda4#64 (by simp [h3r]) rfl h3code ?_
  apply srv_with_state; intro s3b hs3b
  have h3b_mem : s3b.cpu.mem = s3.cpu.mem := by rw [hs3b]; rfl
  have h3b_os : s3b.cpu.os = s3.cpu.os := by rw [hs3b]; rfl
  have h3b_dev : s3b.dev = s3.dev := by rw [hs3b]
  refine fn_write_kv_decode_spec
    (cfgPtr := BitVec.ofNat 64 LLM_CFG_VADDR)
    (kvSlotBase := llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride))
    (kvNewScratch := llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff)
    (retPc := pcAt 1087)
    (layerStart := c.layerStart) (layerCount := c.layerCount) (pos := pos)
    (ctxLen := spec.ctxLen) (kvRowBytes := P.L.bundle.bss.kvRowBytes)
    (persistPlaneBytes := (spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes)
    (kvPersistBytes := P.L.bundle.bss.kvPersistBytes)
    (kvNewDecBytes := P.L.bundle.bss.kvNewDecBytes)
    (numKVHeads := spec.numKVHeads)
    (by omega) (by omega) (by omega)
    (by have hP : P.L.bundle.bss.kvPersistBytes < 2 ^ 64 := by
          have h1 : 1 * P.L.bundle.bss.kvPersistBytes ≤ P.L.bundle.bss.kvSlotStride := by
            rw [P.L.bssBounds.kvSlotStride_eq]; exact Nat.mul_le_mul_right _ (by have := specValid_numLayersPos P.specValid; omega)
          omega
        have h1 : spec.numKVHeads ≤ spec.numKVHeads * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) :=
          Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) hRowPos)
        omega)
    (by have h1 : 2 * c.layerCount ≤ (2 * c.layerStart + 2 * c.layerCount) * P.L.bundle.bss.kvPersistBytes :=
          Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ hPersPos)
        omega) hRowMod8 hPersPlaneLe
    (by have h1 : (spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes ≤ P.L.bundle.bss.kvPersistBytes :=
          Nat.le_trans (Nat.le_mul_of_pos_left _ (specValid_numKVHeadsPos P.specValid)) hHeadsPersLe
        have h2 : P.L.bundle.bss.kvPersistBytes ≤ P.L.bundle.bss.kvSlotStride := by
          rw [P.L.bssBounds.kvSlotStride_eq]; exact Nat.le_mul_of_pos_left _ (by have := specValid_numLayersPos P.specValid; omega)
        omega)
    hPersPosFit hHeadsPersLe hMulDstLt
    (fun hPLt s1' hs1' h1' hh1' i hi s2' hs2' h2' hh2' j hj => by
      rw [llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]
      have hIn1 := hKvCellInSlot hPLt s1' hs1' h1' hh1'
      have hIn2 := hSrcCellInNew s2' hs2' h2' hh2'
      exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
    (by rw [hs3b]; simp [h3r]) (by rw [hs3b]; rfl) (h3b_mem ▸ h3code)
    (by rw [hs3b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs3b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs3b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs3b]; simp [readReg64_writeReg64_gpr, h3_x19])
    (by rw [hs3b]; simp [readReg64_writeReg64_gpr, h3_x26])
    (by rw [hs3b]; simp [readReg64_writeReg64_gpr])
    (h3b_mem ▸ hCfg18) (h3b_mem ▸ hCfg43) (h3b_mem ▸ hCfg60) (h3b_mem ▸ hCfg34_3)
    (h3b_mem ▸ hCfg39) (h3b_mem ▸ hCfg41_3) (h3b_mem ▸ hCfg23)
    (fun _ si hsi h hh => by rw [h3b_mem, llmBssAddr_add]; have hIn := hSrcCellInNew si hsi h hh; exact llmBss_canRead h3mem (by omega))
    (fun hPLt si hsi h hh => by rw [h3b_mem, llmBssAddr_add, llmBssAddr_add]; have hIn := hKvCellInSlot hPLt si hsi h hh; exact llmBss_canWrite h3mem (by omega)) ?_
  intro s4 h4r h4pc hf4' hWriteKv hos4' hdev4' h4reg
  have hf4 : MemFramePreserved s3.cpu.mem s4.cpu.mem := h3b_mem ▸ hf4'
  rw [h3b_mem] at hWriteKv
  have h4code := (llmMemOk_of_frame h3mem hf4).codeLoaded
  have h4_reg_eq : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
      s4.cpu.readReg64 (.gpr r) = s3.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => by
    rw [h4reg r hr1 hr2, hs3b]
    have hne : ∀ k, k < 16 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
      subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
    have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
    have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
    simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hne30,
      beq_false_of_ne (hne 2 (by omega) (by omega)), beq_false_of_ne (hne 1 (by omega) (by omega)),
      beq_false_of_ne (hne 0 (by omega) (by omega)), Bool.false_eq_true, ↓reduceIte]
  have h4_unch_not_kv : ∀ a,
      (∀ off < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off)) →
      s4.cpu.mem.read8 a = s3.cpu.mem.read8 a := fun a haKv => by
    by_cases hPLt : pos < spec.ctxLen - 1
    · simp only [hPLt, ↓reduceIte] at hWriteKv
      refine hWriteKv.2 a fun si hsi h hh b hb => ?_
      rw [llmBssAddr_add, llmBssAddr_add]
      have hIn := hKvCellInSlot hPLt si hsi h hh
      have hEq : P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
          2 * c.layerStart * P.L.bundle.bss.kvPersistBytes +
          (si * P.L.bundle.bss.kvPersistBytes + pos * P.L.bundle.bss.kvRowBytes +
            h * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) + b) =
          P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
          (2 * c.layerStart * P.L.bundle.bss.kvPersistBytes +
           si * P.L.bundle.bss.kvPersistBytes + pos * P.L.bundle.bss.kvRowBytes +
           h * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) + b) := by omega
      rw [hEq]; exact haKv _ (by omega)
    · simp only [hPLt, ↓reduceIte] at hWriteKv; rw [hWriteKv]
  refine ls_addImm 1087 (.gpr 16#5) (.gpr 16#5) 1#12 false (BitVec.ofNat 64 (ci + 1)) h4r h4pc h4code
    (by simp [h4_reg_eq 16#5 (by decide) (by decide), h3_x16, show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_pack]) ?_
  refine ls_addImm 1088 (.gpr 17#5) (.gpr 17#5) 64#12 false (llmRodataAddr (P.L.decTableOff + 64 * (ci + 1)))
    (by simp [h4r]) rfl h4code
    (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          show (17#5 == 31#5) = false by decide, show (17#5 == 16#5) = false by decide,
          Bool.false_eq_true, ↓reduceIte, h4_reg_eq 17#5 (by decide) (by decide), h3_x17,
          show BitVec.zeroExtend 64 64#12 = BitVec.ofNat 64 64 from rfl]
        rw [llmRodataAddr_add, show P.L.decTableOff + 64 * ci + 64 = P.L.decTableOff + 64 * (ci + 1) by omega]) ?_
  refine ls_b 1089 1066 0xffffffffffffffa4#64 (by simp [h4r]) rfl h4code ?_
  apply srv_with_state; intro s5 hs5
  have h5_mem : s5.cpu.mem = s4.cpu.mem := by rw [hs5]; rfl
  refine hcont s5 (by rw [hs5]; simp [h4r]) (by rw [hs5]; rfl) (h5_mem.symm ▸ hf4)
    (h5_mem.symm ▸ hWriteKv) (h5_mem.symm ▸ h4_unch_not_kv)
    (by rw [hs5]; exact hos4'.trans h3b_os) (by rw [hs5]; exact hdev4'.trans h3b_dev)
    (by rw [hs5]; simp [readReg64_writeReg64_gpr]) (by rw [hs5]; simp [readReg64_writeReg64_gpr]) ?_
  intro r hr1 hr2
  rw [hs5]
  have hne16 : r ≠ 16#5 := by intro h; subst h; simp at hr1
  have hne17 : r ≠ 17#5 := by intro h; subst h; simp at hr1
  have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
  simp only [setPC_readReg64, readReg64_writeReg64_gpr,
    beq_false_of_ne hne31, beq_false_of_ne hne17, beq_false_of_ne hne16, Bool.false_eq_true, ↓reduceIte]
  exact h4_reg_eq r (by omega) hr2

-- ============================================================================
-- 3. Pure NaN-Index & Post-Step Preservation Helpers
-- ============================================================================

theorem firstNaNInSurfaces_split {outSurfs : Array (Machine.Surface UInt16)} {n0 : Nat}
    (hPos : 0 < outSurfs.size) (hSz0 : (outSurfs[0]'hPos).size = n0) :
    firstNaNInSurfaces outSurfs =
      match firstNaNInSurface (outSurfs[0]'hPos) with
      | some badX => some badX
      | none => (firstNaNInSurfacesAux (outSurfs.toList.drop 1) 0).map (fun k => n0 + k) := by
  unfold firstNaNInSurfaces
  have hCons : outSurfs.toList = (outSurfs[0]'hPos) :: outSurfs.toList.drop 1 := by
    cases hl : outSurfs.toList with
    | nil => have hL : outSurfs.toList.length = outSurfs.size := Array.length_toList; rw [hl] at hL; simp at hL; omega
    | cons a rest =>
      simp only [List.drop_succ_cons, List.drop_zero, List.cons.injEq, and_true]
      have : outSurfs[0]'hPos = outSurfs.toList[0]'(by rw [Array.length_toList]; exact hPos) := rfl
      rw [this]; simp [hl]
  rw [hCons]; conv => lhs; unfold firstNaNInSurfacesAux
  cases hFX : firstNaNInSurface (outSurfs[0]'hPos) with
  | some badX => simp
  | none =>
    simp only [hSz0, Nat.zero_add]
    have hShift : ∀ (xs : List (Machine.Surface UInt16)) (a b : Nat),
        firstNaNInSurfacesAux xs (a + b) = (firstNaNInSurfacesAux xs b).map (fun k => a + k) := by
      intro xs; induction xs with
      | nil => intro a b; rfl
      | cons sf rest ihx =>
        intro a b; unfold firstNaNInSurfacesAux
        cases firstNaNInSurface sf with
        | some idx => simp [Nat.add_assoc]
        | none => rw [show a + b + sf.size = a + (b + sf.size) by omega, ihx a (b + sf.size)]
    simpa using hShift (outSurfs.toList.drop 1) n0 0

theorem dec_chunk_pres_after_step {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {slotIdx ci : Nat} {m m1 m2 m3 m5 : Arm64.Memory}
    {xNext cos sin mask : Machine.Surface UInt16}
    (hs : slotIdx < spec.maxSlots) (hci : ci < spec.decodeChunks.size)
    (h1_unch : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
      m1.read8 a = m.read8 a)
    (h1_mid : ∀ off, P.L.bundle.bss.cosScratchOff ≤ off → off < P.L.bundle.bss.kvNewScratchOff →
      m1.read8 (llmBssAddr P.L off) = m.read8 (llmBssAddr P.L off))
    (h2_unch : ∀ a, (∀ j < P.L.bundle.bss.xDecBytes,
      a ≠ llmBssAddr P.L ((if ci % 2 == 0 then P.L.bundle.bss.xBufBOff else P.L.bundle.bss.xBufAOff) + j)) →
      m2.read8 a = m1.read8 a)
    (h3_unch : ∀ a, (∀ j < 2 * (spec.decodeChunks[ci]'hci).layerCount * P.L.bundle.bss.kvNewDecBytes,
      a ≠ llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + j)) →
      m3.read8 a = m2.read8 a)
    (h5_unch : ∀ a, (∀ off < P.L.bundle.bss.kvSlotStride,
      a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off)) →
      m5.read8 a = m3.read8 a)
    (hSlotFds : ∀ j < P.L.bundle.numProgs, m.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) = BitVec.ofNat 64 (5 + j))
    (h2_xNextMem : m2.readBytes (llmBssAddr P.L (if ci % 2 == 0 then P.L.bundle.bss.xBufBOff else P.L.bundle.bss.xBufAOff))
      P.L.bundle.bss.xDecBytes = surfaceToBytes xNext)
    (hCosMem : m.readBytes (llmBssAddr P.L P.L.bundle.bss.cosScratchOff) P.L.bundle.bss.ropeDecBytes = surfaceToBytes cos)
    (hSinMem : m.readBytes (llmBssAddr P.L P.L.bundle.bss.sinScratchOff) P.L.bundle.bss.ropeDecBytes = surfaceToBytes sin)
    (hMaskMem : m.readBytes (llmBssAddr P.L P.L.bundle.bss.maskScratchOff) P.L.bundle.bss.maskDecBytes = surfaceToBytes mask) :
    (∀ j < P.L.bundle.numProgs, m5.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) = BitVec.ofNat 64 (5 + j)) ∧
    m5.readBytes (llmBssAddr P.L (if (ci + 1) % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff))
      P.L.bundle.bss.xDecBytes = surfaceToBytes xNext ∧
    m5.readBytes (llmBssAddr P.L P.L.bundle.bss.cosScratchOff) P.L.bundle.bss.ropeDecBytes = surfaceToBytes cos ∧
    m5.readBytes (llmBssAddr P.L P.L.bundle.bss.sinScratchOff) P.L.bundle.bss.ropeDecBytes = surfaceToBytes sin ∧
    m5.readBytes (llmBssAddr P.L P.L.bundle.bss.maskScratchOff) P.L.bundle.bss.maskDecBytes = surfaceToBytes mask := by
  have hOrd := llmBss_chain_order P.L
  have hSlotFit := llmBss_kvSlot_fit P.L hs
  have hXLe := P.L.bssBounds.xDec_le_xBuf
  have hKvTot := P.hMaxDecLayers ci hci
  have hRopeLe := P.L.bssBounds.ropeDec_le_ropeBuf
  have hMaskLe := P.L.bssBounds.maskDec_le_maskBuf
  let xOutOff := if ci % 2 == 0 then P.L.bundle.bss.xBufBOff else P.L.bundle.bss.xBufAOff
  have h5_lt_kv : ∀ off < P.L.bundle.bss.kvBaseOff, m5.read8 (llmBssAddr P.L off) = m3.read8 (llmBssAddr P.L off) := fun off hoff =>
    h5_unch _ fun off' hoff' => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
  have h5_mid : ∀ off, P.L.bundle.bss.cosScratchOff ≤ off → off < P.L.bundle.bss.kvNewScratchOff →
      m5.read8 (llmBssAddr P.L off) = m.read8 (llmBssAddr P.L off) := fun off ho1 ho2 => by
    rw [h5_lt_kv off (by omega),
        h3_unch _ (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
        h2_unch _ (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by split <;> omega) (by split <;> omega)),
        h1_mid off ho1 ho2]
  have hXOutNextEq : (if (ci + 1) % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff) = xOutOff := by
    dsimp only [xOutOff]
    by_cases he : ci % 2 = 0
    · simp [he, show (ci + 1) % 2 = 1 by omega]
    · simp [show ci % 2 = 1 by omega, show (ci + 1) % 2 = 0 by omega]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro j hj; rw [← hSlotFds j hj]; refine read64_eq_of_read8 fun k hk => ?_
    rw [llmBssAddr_add, h5_lt_kv _ (by omega),
        h3_unch _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
        h2_unch _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by split <;> omega) (by split <;> omega))]
    exact h1_unch _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun off ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
  · rw [hXOutNextEq, ← h2_xNextMem]
    apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
    intro k hk1 _; have hk : k < P.L.bundle.bss.xDecBytes := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
    rw [h5_lt_kv _ (by dsimp only [xOutOff]; split <;> omega)]
    exact h3_unch _ fun j hj => llmBss_addr_ne_of_lt P.L (by dsimp only [xOutOff]; split <;> omega) (by omega) (by dsimp only [xOutOff]; split <;> omega)
  · rw [← hCosMem]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
    intro k hk1 _; have hk : k < P.L.bundle.bss.ropeDecBytes := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
    exact h5_mid _ (by omega) (by omega)
  · rw [← hSinMem]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
    intro k hk1 _; have hk : k < P.L.bundle.bss.ropeDecBytes := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
    exact h5_mid _ (by omega) (by omega)
  · rw [← hMaskMem]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
    intro k hk1 _; have hk : k < P.L.bundle.bss.maskDecBytes := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
    exact h5_mid _ (by omega) (by omega)

end Vane.Proofs.Elf.LlmDecodeCore
