module

import Vane.Proofs.Elf.Llm.Inv
import all Vane.Elf.LlmBundle
import Vane.Proofs.Elf.Core.StepRules
public import Vane.Proofs.Elf.Llm.ExecBridge.Helpers
public import Vane.Proofs.Elf.Llm.LeafLoops.Mem

public section

/-!
# Surface Bridge Foundations (`Vane.Proofs.Elf.LlmSurfaceBridgeBase`)

Pure semantic bridge lemmas shared by `LlmDecodeCore` and `LlmRequest`:
1. `LlmModelSpec.Valid` projections & contiguous chunk bounds for decode,
   prefill, `finalNorm`, and `lmHead` chunks.
2. Expected-dims matching & `LlmGraphInLocsValid` / `LlmDstOffsValid` for
   decode, prefill, `finalNorm`, and `lmHead` chunks.
3. Surface ↔ byte / halfword memory bridges, including `firstNaNInSurface`
   / `firstNaNInSurfaces` splitting across `xOut` + contiguous
   `kvNewScratch`, and `canonicalizeNegZeroSurface` preservation of
   `SurfaceHasDims` and `SurfaceClean`.
-/

namespace Vane.Proofs.Elf.LlmSurfaceBridge

open Arm64
open Vane.Pe
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Padding
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmTopKProps
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmInv
open Vane.Proofs.Elf.LlmExecBridge


-- ============================================================================
-- 1. `LlmModelSpec.Valid` & Contiguous Chunk Bounds Helpers
-- ============================================================================

theorem specValid_hiddenPos {spec : LlmModelSpec} (hv : spec.Valid) : 0 < spec.hiddenSize := hv.1
theorem specValid_numLayersPos {spec : LlmModelSpec} (hv : spec.Valid) : 0 < spec.numLayers := hv.2.1
theorem specValid_numKVHeadsPos {spec : LlmModelSpec} (hv : spec.Valid) : 0 < spec.numKVHeads := hv.2.2.1
theorem specValid_headDimPos {spec : LlmModelSpec} (hv : spec.Valid) : 0 < spec.headDim := hv.2.2.2.1
theorem specValid_headDimEven {spec : LlmModelSpec} (hv : spec.Valid) : spec.headDim % 2 = 0 := hv.2.2.2.2.1
theorem specValid_vocabPos {spec : LlmModelSpec} (hv : spec.Valid) : 0 < spec.vocabSize := hv.2.2.2.2.2.1
theorem specValid_ctxGe2 {spec : LlmModelSpec} (hv : spec.Valid) : 2 ≤ spec.ctxLen := hv.2.2.2.2.2.2.2.1
theorem specValid_maxSlotsGe2 {spec : LlmModelSpec} (hv : spec.Valid) : 2 ≤ spec.maxSlots := hv.2.2.2.2.2.2.2.2.2.1
theorem specValid_topKPos {spec : LlmModelSpec} (hv : spec.Valid) : 1 ≤ spec.topK := hv.2.2.2.2.2.2.2.2.2.2.2.1
theorem specValid_topKLeVocab {spec : LlmModelSpec} (hv : spec.Valid) : spec.topK ≤ spec.vocabSize := hv.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem specValid_prefillCond {spec : LlmModelSpec} (hv : spec.Valid) :
    if spec.prefillChunks.isEmpty then spec.prefillLen = 0
    else 1 < spec.prefillLen ∧ spec.prefillLen < spec.ctxLen ∧
      spec.prefillLen ≤ spec.maxPrefillTokens ∧
      layerChunksContiguous spec.prefillChunks.toList 0 spec.numLayers = true := by
  rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hPre, _⟩; exact hPre
theorem specValid_decodeNonEmpty {spec : LlmModelSpec} (hv : spec.Valid) :
    !spec.decodeChunks.isEmpty = true := by
  rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
theorem specValid_decodeContig {spec : LlmModelSpec} (hv : spec.Valid) :
    layerChunksContiguous spec.decodeChunks.toList 0 spec.numLayers = true := by
  rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
theorem specValid_lmHeadNonEmpty {spec : LlmModelSpec} (hv : spec.Valid) :
    !spec.lmHeadChunks.isEmpty = true := by
  rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
theorem specValid_lmHeadContig {spec : LlmModelSpec} (hv : spec.Valid) :
    lmHeadChunksContiguous spec.lmHeadChunks.toList 0 spec.vocabSize = true := by
  rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
theorem specValid_embedSize {spec : LlmModelSpec} (hv : spec.Valid) :
    spec.embedTable.size = spec.vocabSize * spec.hiddenSize * 2 := by
  rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
theorem specValid_cosSize {spec : LlmModelSpec} (hv : spec.Valid) :
    spec.cosTable.size = spec.ctxLen * (spec.headDim / 2) * 2 := by
  rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
theorem specValid_sinSize {spec : LlmModelSpec} (hv : spec.Valid) :
    spec.sinTable.size = spec.ctxLen * (spec.headDim / 2) * 2 := by
  rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
theorem specValid_embedClean {spec : LlmModelSpec} (hv : spec.Valid) :
    fp16TableClean spec.embedTable := by
  rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
theorem specValid_cosClean {spec : LlmModelSpec} (hv : spec.Valid) :
    fp16TableClean spec.cosTable := by
  rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
theorem specValid_sinClean {spec : LlmModelSpec} (hv : spec.Valid) :
    fp16TableClean spec.sinTable := by
  rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩; exact h
theorem specValid_maskClean {spec : LlmModelSpec} (hv : spec.Valid) :
    isF16NaN spec.maskFP16 = false ∧ neNorm spec.maskFP16 = spec.maskFP16 := by
  rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, h2⟩
  exact ⟨h1, h2⟩

theorem layerChunksContiguous_bounds (cs : List LlmLayerChunkSpec) (next total : Nat)
    (h : layerChunksContiguous cs next total = true) :
    ∀ i (hi : i < cs.length),
      0 < (cs[i]'hi).layerCount ∧
      (cs[i]'hi).layerStart + (cs[i]'hi).layerCount ≤ total := by
  induction cs generalizing next with
  | nil => intro i hi; cases hi
  | cons c rest ih =>
    simp only [layerChunksContiguous, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hPos, hSt⟩, hRest⟩
    have hLeTot : next + c.layerCount ≤ total := by
      have hAux : ∀ (xs : List LlmLayerChunkSpec) (n : Nat),
          layerChunksContiguous xs n total = true → n ≤ total := by
        intro xs; induction xs with
        | nil => intro n hn; simp [layerChunksContiguous] at hn; omega
        | cons y ys ihy =>
          intro n hn
          simp only [layerChunksContiguous, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hn
          have := ihy (n + y.layerCount) hn.2; omega
      exact hAux rest (next + c.layerCount) hRest
    intro i hi
    cases i with
    | zero => exact ⟨hPos, by simpa [hSt] using hLeTot⟩
    | succ i' => exact ih (next + c.layerCount) hRest i' (by simpa using hi)

theorem lmHeadChunksContiguous_bounds (cs : List LlmLmHeadChunkSpec) (next total : Nat)
    (h : lmHeadChunksContiguous cs next total = true) :
    ∀ i (hi : i < cs.length),
      0 < (cs[i]'hi).vocabCount ∧
      (cs[i]'hi).vocabStart + (cs[i]'hi).vocabCount ≤ total := by
  induction cs generalizing next with
  | nil => intro i hi; cases hi
  | cons c rest ih =>
    simp only [lmHeadChunksContiguous, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨⟨hPos, hSt⟩, hRest⟩
    have hLeTot : next + c.vocabCount ≤ total := by
      have hAux : ∀ (xs : List LlmLmHeadChunkSpec) (n : Nat),
          lmHeadChunksContiguous xs n total = true → n ≤ total := by
        intro xs; induction xs with
        | nil => intro n hn; simp [lmHeadChunksContiguous] at hn; omega
        | cons y ys ihy =>
          intro n hn
          simp only [lmHeadChunksContiguous, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hn
          have := ihy (n + y.vocabCount) hn.2; omega
      exact hAux rest (next + c.vocabCount) hRest
    intro i hi
    cases i with
    | zero => exact ⟨hPos, by simpa [hSt] using hLeTot⟩
    | succ i' => exact ih (next + c.vocabCount) hRest i' (by simpa using hi)

theorem specValid_decodeChunk_bounds {spec : LlmModelSpec} (hv : spec.Valid)
    (ci : Nat) (hci : ci < spec.decodeChunks.size) :
    0 < (spec.decodeChunks[ci]'hci).layerCount ∧
    (spec.decodeChunks[ci]'hci).layerStart + (spec.decodeChunks[ci]'hci).layerCount ≤ spec.numLayers := by
  have hCont := specValid_decodeContig hv
  have h := layerChunksContiguous_bounds spec.decodeChunks.toList 0 spec.numLayers hCont ci (by simpa using hci)
  simpa using h

theorem specValid_prefillChunk_bounds {spec : LlmModelSpec} (hv : spec.Valid)
    (ci : Nat) (hci : ci < spec.prefillChunks.size) :
    0 < (spec.prefillChunks[ci]'hci).layerCount ∧
    (spec.prefillChunks[ci]'hci).layerStart + (spec.prefillChunks[ci]'hci).layerCount ≤ spec.numLayers := by
  have hPre := specValid_prefillCond hv
  cases hEmp : spec.prefillChunks.isEmpty with
  | true => rw [Array.isEmpty_iff] at hEmp; rw [hEmp] at hci; exact absurd hci (Nat.not_lt_zero _)
  | false =>
    simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hPre
    have h := layerChunksContiguous_bounds spec.prefillChunks.toList 0 spec.numLayers hPre.2.2.2 ci (by simpa using hci)
    simpa using h

theorem specValid_lmHeadChunk_bounds {spec : LlmModelSpec} (hv : spec.Valid)
    (ci : Nat) (hci : ci < spec.lmHeadChunks.size) :
    0 < (spec.lmHeadChunks[ci]'hci).vocabCount ∧
    (spec.lmHeadChunks[ci]'hci).vocabStart + (spec.lmHeadChunks[ci]'hci).vocabCount ≤ spec.vocabSize := by
  have hCont := specValid_lmHeadContig hv
  have h := lmHeadChunksContiguous_bounds spec.lmHeadChunks.toList 0 spec.vocabSize hCont ci (by simpa using hci)
  simpa using h

-- ============================================================================
-- 2. Expected Dims Matching & `LlmGraphInLocsValid` / `LlmDstOffsValid`
-- ============================================================================

private theorem replicatePairsAux_eq {α : Type} (a b : α) (n : Nat) (acc : List α) :
    replicatePairsAux a b n acc = acc.reverse ++ (List.replicate n [a, b]).flatten := by
  induction n generalizing acc with
  | zero => simp [replicatePairsAux]
  | succ k ih =>
    unfold replicatePairsAux
    rw [ih, List.replicate_succ, List.flatten_cons]
    simp [List.reverse_cons, List.append_assoc]

private theorem list_replicate_pair_flatten_map {α β : Type} (f : α → β) (n : Nat) (a b : α) :
    ((List.replicate n [a, b]).flatten).map f = (List.replicate n [f a, f b]).flatten := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

theorem expectedInDims_map_eq_inDims (spec : LlmModelSpec) (wLen layerCount : Nat) :
    (llmLayerChunkExpectedInDims spec wLen layerCount).toList.map
        (fun t => ({ c := t.1, h := t.2.1, w := t.2.2 } : TensorDims)) =
      llmLayerChunkInDims spec wLen layerCount := by
  unfold llmLayerChunkExpectedInDims llmLayerChunkInDims
  dsimp only
  rw [replicatePairsAux_eq]
  simp only [List.reverse_nil, List.nil_append, List.map_append, List.map_cons, List.map_nil]
  rw [list_replicate_pair_flatten_map]

theorem expectedOutDims_map_eq_outDims (spec : LlmModelSpec) (wLen layerCount : Nat) :
    (llmLayerChunkExpectedOutDims spec wLen layerCount).toList.map
        (fun t => ({ c := t.1, h := t.2.1, w := t.2.2 } : TensorDims)) =
      llmLayerChunkOutDims spec wLen layerCount := by
  unfold llmLayerChunkExpectedOutDims llmLayerChunkOutDims
  dsimp only
  rw [replicatePairsAux_eq]
  simp only [List.reverse_nil, List.nil_append, List.map_cons]
  rw [list_replicate_pair_flatten_map]

theorem llmFinalNormExpectedDims_map (spec : LlmModelSpec) :
    (llmFinalNormExpectedDims spec).toList.map
        (fun t => ({ c := t.1, h := t.2.1, w := t.2.2 } : TensorDims)) =
      [{ c := spec.hiddenSize, h := 1, w := 1 }] := by
  simp [llmFinalNormExpectedDims]

theorem llmLmHeadExpectedInDims_map (spec : LlmModelSpec) :
    (llmLmHeadChunkExpectedInDims spec).toList.map
        (fun t => ({ c := t.1, h := t.2.1, w := t.2.2 } : TensorDims)) =
      [{ c := spec.hiddenSize, h := 1, w := 1 }] := by
  simp [llmLmHeadChunkExpectedInDims]

theorem llmLmHeadExpectedOutDims_map (vocabCount : Nat) :
    (llmLmHeadChunkExpectedOutDims vocabCount).toList.map
        (fun t => ({ c := t.1, h := t.2.1, w := t.2.2 } : TensorDims)) =
      [{ c := vocabCount, h := 1, w := 1 }] := by
  simp [llmLmHeadChunkExpectedOutDims]

theorem llmLayerKvDsts_length (baseOff kvBytes layerCount : Nat) :
    (llmLayerKvDsts baseOff kvBytes layerCount).length = 2 * layerCount := by
  unfold llmLayerKvDsts
  have hAux : ∀ xs : List Nat,
      (xs.map fun k => [(baseOff + (2 * k) * kvBytes, kvBytes),
        (baseOff + (2 * k + 1) * kvBytes, kvBytes)]).flatten.length = 2 * xs.length := by
    intro xs; induction xs with | nil => simp | cons _ _ ih => simp [ih]; omega
  rw [hAux, List.length_range]

theorem llmLayerKvDsts_getElem (baseOff kvBytes layerCount j : Nat) (hj : j < 2 * layerCount) :
    (llmLayerKvDsts baseOff kvBytes layerCount)[j]'(by rw [llmLayerKvDsts_length]; exact hj) =
      (baseOff + j * kvBytes, kvBytes) := by
  unfold llmLayerKvDsts
  have hAux : ∀ (n m : Nat) (hm : m < 2 * n),
      ((List.range n).map fun k => [(baseOff + (2 * k) * kvBytes, kvBytes),
        (baseOff + (2 * k + 1) * kvBytes, kvBytes)]).flatten[m]'(by
          have hL : ((List.range n).map fun k => [(baseOff + (2 * k) * kvBytes, kvBytes),
            (baseOff + (2 * k + 1) * kvBytes, kvBytes)]).flatten.length = 2 * n := by
            simpa [llmLayerKvDsts] using llmLayerKvDsts_length baseOff kvBytes n
          omega) = (baseOff + m * kvBytes, kvBytes) := by
    intro n; induction n with
    | zero => intro m hm; omega
    | succ r ih =>
      intro m hm
      simp only [List.range_succ, List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton]
      have hLenL : ((List.range r).map fun k => [(baseOff + (2 * k) * kvBytes, kvBytes),
          (baseOff + (2 * k + 1) * kvBytes, kvBytes)]).flatten.length = 2 * r := by
        simpa [llmLayerKvDsts] using llmLayerKvDsts_length baseOff kvBytes r
      by_cases hlt : m < 2 * r
      · rw [List.getElem_append_left (by omega)]
        exact ih m hlt
      · rw [List.getElem_append_right (by omega)]
        by_cases heq : m = 2 * r
        · subst heq; simp [hLenL]
        · have hmEq : m = 2 * r + 1 := by omega
          simp [hLenL, hmEq]
  exact hAux layerCount j hj

theorem llmDecodeKvIns_length (kvPersistBytes layerStart layerCount : Nat) :
    (llmDecodeKvIns kvPersistBytes layerStart layerCount).length = 2 * layerCount := by
  unfold llmDecodeKvIns
  have hAux : ∀ xs : List Nat,
      (xs.map fun k =>
        let layer := layerStart + k
        [(LLM_BASE_KVSLOT, (2 * layer) * kvPersistBytes, kvPersistBytes),
         (LLM_BASE_KVSLOT, (2 * layer + 1) * kvPersistBytes, kvPersistBytes)]).flatten.length = 2 * xs.length := by
    intro xs; induction xs with | nil => simp | cons _ _ ih => simp [ih]; omega
  rw [hAux, List.length_range]

theorem llmDecodeKvIns_getElem (kvPersistBytes layerStart layerCount j : Nat) (hj : j < 2 * layerCount) :
    (llmDecodeKvIns kvPersistBytes layerStart layerCount)[j]'(by rw [llmDecodeKvIns_length]; exact hj) =
      (LLM_BASE_KVSLOT, (2 * layerStart + j) * kvPersistBytes, kvPersistBytes) := by
  unfold llmDecodeKvIns
  have hAux : ∀ (n m : Nat) (hm : m < 2 * n),
      ((List.range n).map fun k =>
        let layer := layerStart + k
        [(LLM_BASE_KVSLOT, (2 * layer) * kvPersistBytes, kvPersistBytes),
         (LLM_BASE_KVSLOT, (2 * layer + 1) * kvPersistBytes, kvPersistBytes)]).flatten[m]'(by
          have hL := llmDecodeKvIns_length kvPersistBytes layerStart n
          unfold llmDecodeKvIns at hL; omega) =
        (LLM_BASE_KVSLOT, (2 * layerStart + m) * kvPersistBytes, kvPersistBytes) := by
    intro n; induction n with
    | zero => intro m hm; omega
    | succ r ih =>
      intro m hm
      simp only [List.range_succ, List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton]
      have hLenL : ((List.range r).map fun k =>
          [(LLM_BASE_KVSLOT, (2 * (layerStart + k)) * kvPersistBytes, kvPersistBytes),
           (LLM_BASE_KVSLOT, (2 * (layerStart + k) + 1) * kvPersistBytes, kvPersistBytes)]).flatten.length = 2 * r := by
        simpa [llmDecodeKvIns] using llmDecodeKvIns_length kvPersistBytes layerStart r
      by_cases hlt : m < 2 * r
      · rw [List.getElem_append_left (by omega)]
        exact ih m hlt
      · rw [List.getElem_append_right (by omega)]
        by_cases heq : m = 2 * r
        · subst heq; simp [hLenL, show 2 * (layerStart + r) = 2 * layerStart + 2 * r by omega]
        · have hm2 : m - 2 * r = 1 := by omega
          simp [hLenL, hm2, show 2 * (layerStart + r) + 1 = 2 * layerStart + m by omega]
  exact hAux layerCount j hj

theorem llmPrefillKvIns_length (prefillKvScratchOff kvPrefillCacheBytes layerCount : Nat) :
    (llmPrefillKvIns prefillKvScratchOff kvPrefillCacheBytes layerCount).length = 2 * layerCount := by
  unfold llmPrefillKvIns
  have hAux : ∀ xs : List Nat,
      (xs.map fun k =>
        [(LLM_BASE_BSS, prefillKvScratchOff + (2 * k) * kvPrefillCacheBytes, kvPrefillCacheBytes),
         (LLM_BASE_BSS, prefillKvScratchOff + (2 * k + 1) * kvPrefillCacheBytes, kvPrefillCacheBytes)]).flatten.length = 2 * xs.length := by
    intro xs; induction xs with | nil => simp | cons _ _ ih => simp [ih]; omega
  rw [hAux, List.length_range]

theorem llmPrefillKvIns_getElem (prefillKvScratchOff kvPrefillCacheBytes layerCount j : Nat) (hj : j < 2 * layerCount) :
    (llmPrefillKvIns prefillKvScratchOff kvPrefillCacheBytes layerCount)[j]'(by rw [llmPrefillKvIns_length]; exact hj) =
      (LLM_BASE_BSS, prefillKvScratchOff + j * kvPrefillCacheBytes, kvPrefillCacheBytes) := by
  unfold llmPrefillKvIns
  have hAux : ∀ (n m : Nat) (hm : m < 2 * n),
      ((List.range n).map fun k =>
        [(LLM_BASE_BSS, prefillKvScratchOff + (2 * k) * kvPrefillCacheBytes, kvPrefillCacheBytes),
         (LLM_BASE_BSS, prefillKvScratchOff + (2 * k + 1) * kvPrefillCacheBytes, kvPrefillCacheBytes)]).flatten[m]'(by
          have hL := llmPrefillKvIns_length prefillKvScratchOff kvPrefillCacheBytes n
          unfold llmPrefillKvIns at hL; omega) =
        (LLM_BASE_BSS, prefillKvScratchOff + m * kvPrefillCacheBytes, kvPrefillCacheBytes) := by
    intro n; induction n with
    | zero => intro m hm; omega
    | succ r ih =>
      intro m hm
      simp only [List.range_succ, List.map_append, List.flatten_append, List.map_singleton, List.flatten_singleton]
      have hLenL : ((List.range r).map fun k =>
          [(LLM_BASE_BSS, prefillKvScratchOff + (2 * k) * kvPrefillCacheBytes, kvPrefillCacheBytes),
           (LLM_BASE_BSS, prefillKvScratchOff + (2 * k + 1) * kvPrefillCacheBytes, kvPrefillCacheBytes)]).flatten.length = 2 * r := by
        simpa [llmPrefillKvIns] using llmPrefillKvIns_length prefillKvScratchOff kvPrefillCacheBytes r
      by_cases hlt : m < 2 * r
      · rw [List.getElem_append_left (by omega)]
        exact ih m hlt
      · rw [List.getElem_append_right (by omega)]
        by_cases heq : m = 2 * r
        · subst heq; simp [hLenL]
        · have hm2 : m - 2 * r = 1 := by omega
          simp [hLenL, hm2, show 2 * r + 1 = m by omega]
  exact hAux layerCount j hj

private theorem bss_le_chain {spec buf srv} (L : CompiledLlmLayout spec buf srv) :
    L.bundle.bss.xBufAOff + L.bssBounds.xBufBytes ≤ L.bundle.bss.xBufBOff ∧
    L.bundle.bss.xBufBOff + L.bssBounds.xBufBytes ≤ L.bundle.bss.cosScratchOff ∧
    L.bundle.bss.cosScratchOff + L.bssBounds.ropeBufBytes ≤ L.bundle.bss.sinScratchOff ∧
    L.bundle.bss.sinScratchOff + L.bssBounds.ropeBufBytes ≤ L.bundle.bss.maskScratchOff ∧
    L.bundle.bss.maskScratchOff + L.bssBounds.maskBufBytes ≤ L.bundle.bss.kvNewScratchOff ∧
    L.bundle.bss.kvNewScratchOff + L.bssBounds.kvNewScratchBytes ≤ L.bundle.bss.prefillKvScratchOff ∧
    L.bundle.bss.prefillKvScratchOff + L.bssBounds.prefillKvScratchBytes ≤ L.bundle.bss.lmOutScratchOff ∧
    L.bundle.bss.lmOutScratchOff + L.bssBounds.lmOutScratchBytes ≤ L.bundle.bss.stageScratchOff ∧
    L.bundle.bss.stageScratchOff + L.bssBounds.stageScratchBytes ≤ L.bundle.bss.kvBaseOff :=
  ⟨L.bssBounds.xBufA_le_xBufB, L.bssBounds.xBufB_le_cosScratch, L.bssBounds.cosScratch_le_sinScratch,
   L.bssBounds.sinScratch_le_maskScratch, L.bssBounds.maskScratch_le_kvNewScratch,
   L.bssBounds.kvNewScratch_le_prefillKv, L.bssBounds.prefillKv_le_lmOut,
   L.bssBounds.lmOut_le_stageScratch, L.bssBounds.stageScratch_le_kvBase⟩

private theorem llmLayerKvDsts_pairwise (baseOff kvBytes layerCount : Nat) :
    (llmLayerKvDsts baseOff kvBytes layerCount).Pairwise
      (fun a b => BssRangesDisjoint a.1 a.2 b.1 b.2) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hL := llmLayerKvDsts_length baseOff kvBytes layerCount
  rw [llmLayerKvDsts_getElem baseOff kvBytes layerCount i (by omega),
      llmLayerKvDsts_getElem baseOff kvBytes layerCount j (by omega)]
  left
  have hmul : (i + 1) * kvBytes ≤ j * kvBytes := Nat.mul_le_mul_right kvBytes hij
  rw [Nat.add_mul, Nat.one_mul] at hmul; omega

theorem llmDecodeGraphInLocs_valid {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {slotIdx ci : Nat} (hSlot : slotIdx < spec.maxSlots) (hci : ci < spec.decodeChunks.size) :
    let c := spec.decodeChunks[ci]'hci
    LlmGraphInLocsValid P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride)
      (llmDecodeGraphInLocs P.L.bundle.bss ci c.layerStart c.layerCount) := by
  intro c gi hgi
  have hBnd := specValid_decodeChunk_bounds P.specValid ci hci
  have hCh := bss_le_chain P.L
  have hXD := P.L.bssBounds.xDec_le_xBuf
  have hRD := P.L.bssBounds.ropeDec_le_ropeBuf
  have hMD := P.L.bssBounds.maskDec_le_maskBuf
  have hTot := llmBss_total_le_seg1MemSz P.L
  have hSlotIn := P.L.bssBounds.kvSlot_in_bounds hSlot
  simp only [llmDecodeGraphInLocs, List.getElem_toArray]
  by_cases h4 : gi < 4
  · rw [List.getElem_append_left (by simp; omega)]
    match gi with
    | 0 => left; simp only [List.getElem_cons_zero, true_and]; split <;> exact ⟨by omega, by omega⟩
    | 1 => left; simp only [List.getElem_cons_succ, List.getElem_cons_zero, true_and]; exact ⟨by omega, by omega⟩
    | 2 => left; simp only [List.getElem_cons_succ, List.getElem_cons_zero, true_and]; exact ⟨by omega, by omega⟩
    | 3 => left; simp only [List.getElem_cons_succ, List.getElem_cons_zero, true_and]; exact ⟨by omega, by omega⟩
  · have hgi' : gi - 4 < 2 * c.layerCount := by
      simp only [llmDecodeGraphInLocs, List.size_toArray, List.length_append, List.length_cons,
        List.length_nil, llmDecodeKvIns_length] at hgi
      omega
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_cons, List.length_nil, Nat.zero_add]
    rw [llmDecodeKvIns_getElem _ _ _ (gi - 4) hgi']
    right
    refine ⟨rfl, by omega, ?_⟩
    dsimp only [c] at hgi' ⊢
    have hmul : (2 * (spec.decodeChunks[ci]'hci).layerStart + (gi - 4) + 1) * P.L.bundle.bss.kvPersistBytes ≤
        spec.numLayers * 2 * P.L.bundle.bss.kvPersistBytes :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul, ← P.L.bssBounds.kvSlotStride_eq] at hmul
    omega

theorem llmDecodeDstOffs_valid {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {ci : Nat} (hci : ci < spec.decodeChunks.size) :
    let c := spec.decodeChunks[ci]'hci
    LlmDstOffsValid P.L (llmDecodeDstOffs P.L.bundle.bss ci c.layerCount) := by
  intro c
  have hCh := bss_le_chain P.L
  have hXD := P.L.bssBounds.xDec_le_xBuf
  have hMaxL : 2 * c.layerCount * P.L.bundle.bss.kvNewDecBytes ≤ P.L.bssBounds.kvNewScratchBytes :=
    P.hMaxDecLayers ci hci
  have hXD64 : P.L.bundle.bss.xDecBytes % 64 = 0 := by rw [P.hBssFields.2.2.2.2.2.1]; exact llmSurfSpan_mod64 _ _ _
  have hKv64 : P.L.bundle.bss.kvNewDecBytes % 64 = 0 := by rw [P.hBssFields.2.2.2.1]; exact llmSurfSpan_mod64 _ _ _
  unfold LlmDstOffsValid llmDecodeDstOffs
  constructor
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · split <;> exact ⟨by omega, by omega, by omega⟩
    · rcases List.getElem_of_mem hmem with ⟨j, hj, rfl⟩
      have hj' : j < 2 * c.layerCount := by rw [llmLayerKvDsts_length] at hj; exact hj
      rw [llmLayerKvDsts_getElem _ _ _ j hj']
      have hmul : (j + 1) * P.L.bundle.bss.kvNewDecBytes ≤ 2 * c.layerCount * P.L.bundle.bss.kvNewDecBytes :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      exact ⟨by omega, by omega, by omega⟩
  · apply List.pairwise_cons.mpr
    refine ⟨fun b hb => ?_, llmLayerKvDsts_pairwise _ _ _⟩
    rcases List.getElem_of_mem hb with ⟨j, hj, rfl⟩
    have hj' : j < 2 * c.layerCount := by rw [llmLayerKvDsts_length] at hj; exact hj
    rw [llmLayerKvDsts_getElem _ _ _ j hj']
    left; dsimp only; split <;> omega

theorem llmPrefillGraphInLocs_valid {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {slotIdx ci : Nat} (hci : ci < spec.prefillChunks.size) :
    let c := spec.prefillChunks[ci]'hci
    LlmGraphInLocsValid P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride)
      (llmPrefillGraphInLocs P.L.bundle.bss ci c.layerCount) := by
  intro c gi hgi
  have hCh := bss_le_chain P.L
  have hXP := P.L.bssBounds.xPre_le_xBuf
  have hRP := P.L.bssBounds.ropePre_le_ropeBuf
  have hMP := P.L.bssBounds.maskPre_le_maskBuf
  have hMaxP : 2 * c.layerCount * P.L.bundle.bss.kvPrefillCacheBytes ≤ P.L.bssBounds.prefillKvScratchBytes :=
    (P.hMaxPreLayers ci hci).2
  simp only [llmPrefillGraphInLocs, List.getElem_toArray]
  by_cases h4 : gi < 4
  · rw [List.getElem_append_left (by simp; omega)]
    match gi with
    | 0 => left; simp only [List.getElem_cons_zero, true_and]; split <;> exact ⟨by omega, by omega⟩
    | 1 => left; simp only [List.getElem_cons_succ, List.getElem_cons_zero, true_and]; exact ⟨by omega, by omega⟩
    | 2 => left; simp only [List.getElem_cons_succ, List.getElem_cons_zero, true_and]; exact ⟨by omega, by omega⟩
    | 3 => left; simp only [List.getElem_cons_succ, List.getElem_cons_zero, true_and]; exact ⟨by omega, by omega⟩
  · have hgi' : gi - 4 < 2 * c.layerCount := by
      simp only [llmPrefillGraphInLocs, List.size_toArray, List.length_append, List.length_cons,
        List.length_nil, llmPrefillKvIns_length] at hgi
      omega
    rw [List.getElem_append_right (by simp; omega)]
    simp only [List.length_cons, List.length_nil, Nat.zero_add]
    rw [llmPrefillKvIns_getElem _ _ _ (gi - 4) hgi']
    left
    dsimp only
    have hmul : (gi - 4 + 1) * P.L.bundle.bss.kvPrefillCacheBytes ≤
        2 * c.layerCount * P.L.bundle.bss.kvPrefillCacheBytes :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    exact ⟨rfl, by omega, by omega⟩

theorem llmPrefillDstOffs_valid {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {ci : Nat} (hci : ci < spec.prefillChunks.size) :
    let c := spec.prefillChunks[ci]'hci
    LlmDstOffsValid P.L (llmPrefillDstOffs P.L.bundle.bss ci c.layerCount) := by
  intro c
  have hCh := bss_le_chain P.L
  have hXP := P.L.bssBounds.xPre_le_xBuf
  have hMaxL : 2 * c.layerCount * P.L.bundle.bss.kvNewPreBytes ≤ P.L.bssBounds.kvNewScratchBytes :=
    (P.hMaxPreLayers ci hci).1
  have hHasPre : (!spec.prefillChunks.isEmpty) = true := by
    cases hne : spec.prefillChunks.isEmpty with
    | false => rfl
    | true => rw [Array.isEmpty_iff] at hne; rw [hne] at hci; exact absurd hci (Nat.not_lt_zero _)
  have hXP64 : P.L.bundle.bss.xPreBytes % 64 = 0 := by
    rw [P.hBssFields.2.2.2.2.2.2.1, hHasPre]; exact llmSurfSpan_mod64 _ _ _
  have hKv64 : P.L.bundle.bss.kvNewPreBytes % 64 = 0 := by
    rw [P.hBssFields.2.2.2.2.1, hHasPre]; exact llmSurfSpan_mod64 _ _ _
  unfold LlmDstOffsValid llmPrefillDstOffs
  constructor
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hmem
    · split <;> exact ⟨by omega, by omega, by omega⟩
    · rcases List.getElem_of_mem hmem with ⟨j, hj, rfl⟩
      have hj' : j < 2 * c.layerCount := by rw [llmLayerKvDsts_length] at hj; exact hj
      rw [llmLayerKvDsts_getElem _ _ _ j hj']
      have hmul : (j + 1) * P.L.bundle.bss.kvNewPreBytes ≤ 2 * c.layerCount * P.L.bundle.bss.kvNewPreBytes :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hmul
      exact ⟨by omega, by omega, by omega⟩
  · apply List.pairwise_cons.mpr
    refine ⟨fun b hb => ?_, llmLayerKvDsts_pairwise _ _ _⟩
    rcases List.getElem_of_mem hb with ⟨j, hj, rfl⟩
    have hj' : j < 2 * c.layerCount := by rw [llmLayerKvDsts_length] at hj; exact hj
    rw [llmLayerKvDsts_getElem _ _ _ j hj']
    left; dsimp only; split <;> omega

theorem llmFinalNormGraphInLocs_valid {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    (kvSlotOff : Nat) :
    let xAfterDec := if spec.decodeChunks.size % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff
    LlmGraphInLocsValid P.L kvSlotOff #[(LLM_BASE_BSS, xAfterDec, P.L.bundle.bss.xDecBytes)] := by
  intro xAfterDec gi hgi
  have hgi0 : gi = 0 := by simp at hgi; omega
  subst hgi0
  have hCh := bss_le_chain P.L
  have hXD := P.L.bssBounds.xDec_le_xBuf
  left; dsimp only [xAfterDec]; split <;> exact ⟨rfl, by omega, by omega⟩

theorem llmFinalNormDstOffs_valid {spec buf srv} (P : CompiledLlmPlan spec buf srv) :
    let xAfterDec := if spec.decodeChunks.size % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff
    let xOutOff := if xAfterDec == P.L.bundle.bss.xBufAOff then P.L.bundle.bss.xBufBOff else P.L.bundle.bss.xBufAOff
    LlmDstOffsValid P.L [(xOutOff, P.L.bundle.bss.xDecBytes)] := by
  intro xAfterDec xOutOff
  have hCh := bss_le_chain P.L
  have hXD := P.L.bssBounds.xDec_le_xBuf
  have hXD64 : P.L.bundle.bss.xDecBytes % 64 = 0 := by rw [P.hBssFields.2.2.2.2.2.1]; exact llmSurfSpan_mod64 _ _ _
  refine ⟨fun p hp => ?_, by simp⟩
  simp only [List.mem_singleton] at hp; subst hp
  dsimp only [xOutOff]; split <;> exact ⟨by omega, by omega, by omega⟩

theorem llmLmHeadGraphInLocs_valid {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    (kvSlotOff : Nat) :
    LlmGraphInLocsValid P.L kvSlotOff
      #[(LLM_BASE_BSS, P.L.bundle.finalNormOutBssOff, P.L.bundle.bss.xDecBytes)] := by
  intro gi hgi
  have hgi0 : gi = 0 := by simp at hgi; omega
  subst hgi0
  have hCh := bss_le_chain P.L
  have hXD := P.L.bssBounds.xDec_le_xBuf
  have hFn := P.fnBound
  have hOutAOrB : P.L.bundle.finalNormOutBssOff = P.L.bundle.bss.xBufAOff ∨
      P.L.bundle.finalNormOutBssOff = P.L.bundle.bss.xBufBOff := by
    cases h : spec.finalNorm with
    | none =>
      rw [h] at hFn; dsimp only at hFn
      rw [hFn.2.1]
      split
      · exact Or.inl rfl
      · exact Or.inr rfl
    | some _ =>
      rw [h] at hFn; dsimp only at hFn
      rcases hFn with ⟨_, _, hEq, _, _⟩
      rw [hEq]
      cases hC : ((if spec.decodeChunks.size % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff) == P.L.bundle.bss.xBufAOff) <;> simp
  left
  rcases hOutAOrB with hA | hB
  · rw [hA]; exact ⟨rfl, by omega, by omega⟩
  · rw [hB]; exact ⟨rfl, by omega, by omega⟩

theorem llmLmHeadDstOffs_valid {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {ci : Nat} (hci : ci < spec.lmHeadChunks.size) :
    let c := spec.lmHeadChunks[ci]'hci
    LlmDstOffsValid P.L [(P.L.bundle.bss.lmOutScratchOff, llmSurfSpan c.vocabCount 1 1)] := by
  intro c
  have hCh := bss_le_chain P.L
  have hMaxV : llmSurfSpan c.vocabCount 1 1 ≤ P.L.bssBounds.lmOutScratchBytes :=
    P.hMaxLmVocab ci hci
  have hMod := llmSurfSpan_mod64 c.vocabCount 1 1
  refine ⟨fun p hp => ?_, by simp⟩
  simp only [List.mem_singleton] at hp; subst hp
  exact ⟨by omega, by omega, by omega⟩

-- ============================================================================
-- 3. Surface ↔ Byte / Halfword Memory Bridges
-- ============================================================================

theorem surfaceOf_size_eq (d : TensorDims) (t : Tensor UInt16 d) :
    (surfaceOf d t).size = llmSurfSpan d.c d.h d.w / 2 := by
  unfold surfaceOf
  rw [Array.size_ofFn, ← llmSurfSpan_eq_surfSpan]

theorem surfaceHasDims_size {d : TensorDims} {sf : Machine.Surface UInt16}
    (h : SurfaceHasDims d sf) : sf.size = llmSurfSpan d.c d.h d.w / 2 := by
  rcases h with ⟨t, rfl⟩; exact surfaceOf_size_eq d t

theorem surfaceHasDims_bytes_len {d : TensorDims} {sf : Machine.Surface UInt16}
    (h : SurfaceHasDims d sf) : (surfaceToBytes sf).length = llmSurfSpan d.c d.h d.w := by
  have h64 := llmSurfSpan_mod64 d.c d.h d.w
  rw [surfaceToBytes_length, surfaceHasDims_size h]; omega

theorem surfaceHasDims_canonicalize {d : TensorDims} {sf : Machine.Surface UInt16}
    (h : SurfaceHasDims d sf) : SurfaceHasDims d (canonicalizeNegZeroSurface sf) := by
  rcases h with ⟨t, rfl⟩
  refine ⟨fun c r col => canonicalizeNegZeroU16 (t c r col), ?_⟩
  apply Array.ext (by simp [canonicalizeNegZeroSurface, surfaceOf])
  intro i hi1 hi2
  simp only [canonicalizeNegZeroSurface, Array.getElem_map, surfaceOf, Array.getElem_ofFn]
  split <;> rfl

theorem u16_toBitVec_lo_hi (u : UInt16) :
    BitVec.ofNat 8 u.toUInt8.toNat = u.toBitVec.extractLsb' 0 8 ∧
    BitVec.ofNat 8 (u >>> 8).toUInt8.toNat = u.toBitVec.extractLsb' 8 8 := by
  constructor
  · apply BitVec.eq_of_toNat_eq
    simp [UInt16.toNat_toUInt8, UInt16.toNat_toBitVec]
  · apply BitVec.eq_of_toNat_eq
    simp [UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, UInt16.toNat_toBitVec, Nat.shiftRight_eq_div_pow]

theorem surfaceToBytes_getElem_even (sf : Machine.Surface UInt16) {i : Nat} (hi : i < sf.size) :
    (surfaceToBytes sf)[2 * i]'(by rw [surfaceToBytes_length]; omega) =
      BitVec.ofNat 8 ((sf[i]'hi).getD 0).toUInt8.toNat := by
  simp only [surfaceToBytes, byteArrayToBytes, List.getElem_map, Array.getElem_toList]
  have hkData : 2 * i < (bytesOfSurface sf).data.size := by
    change 2 * i < (bytesOfSurface sf).size; rw [bytesOfSurface_size]; omega
  change BitVec.ofNat 8 ((bytesOfSurface sf).data[2 * i]'hkData).toNat = _
  simp only [bytesOfSurface, Array.getElem_ofFn]
  have hdiv : 2 * i / 2 = i := by omega
  have hmod : 2 * i % 2 = 0 := by omega
  rw [Array.getD_eq_getD_getElem?, hdiv, Array.getElem?_eq_getElem hi, Option.getD_some]
  simp only [hmod, beq_self_eq_true, ↓reduceIte]
  cases sf[i]'hi <;> rfl

theorem surfaceToBytes_getElem_odd (sf : Machine.Surface UInt16) {i : Nat} (hi : i < sf.size) :
    (surfaceToBytes sf)[2 * i + 1]'(by rw [surfaceToBytes_length]; omega) =
      BitVec.ofNat 8 (((sf[i]'hi).getD 0) >>> 8).toUInt8.toNat := by
  simp only [surfaceToBytes, byteArrayToBytes, List.getElem_map, Array.getElem_toList]
  have hkData : 2 * i + 1 < (bytesOfSurface sf).data.size := by
    change 2 * i + 1 < (bytesOfSurface sf).size; rw [bytesOfSurface_size]; omega
  change BitVec.ofNat 8 ((bytesOfSurface sf).data[2 * i + 1]'hkData).toNat = _
  simp only [bytesOfSurface, Array.getElem_ofFn]
  have hdiv : (2 * i + 1) / 2 = i := by omega
  have hmod : (2 * i + 1) % 2 = 1 := by omega
  rw [Array.getD_eq_getD_getElem?, hdiv, Array.getElem?_eq_getElem hi, Option.getD_some]
  simp only [hmod, show (1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  cases sf[i]'hi <;> rfl

theorem read16_of_bytes_u16 (m : Arm64.Memory) (addr : BitVec 64) (u : UInt16)
    (h0 : m.read8 addr = BitVec.ofNat 8 u.toUInt8.toNat)
    (h1 : m.read8 (addr + 1#64) = BitVec.ofNat 8 (u >>> 8).toUInt8.toNat) :
    m.read16 addr = u.toBitVec := by
  unfold Mem.read16
  rw [BitVec.add_zero, h0, h1]
  have ⟨hl, hh⟩ := u16_toBitVec_lo_hi u
  rw [hl, hh]
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h8 : k < 8
  · simp [h8]
  · simp [h8, show k - 8 < 8 by omega, show 8 + (k - 8) = k by omega]

theorem read8_of_read16_u16 {m : Arm64.Memory} {addr : BitVec 64} {u : UInt16}
    (h : m.read16 addr = u.toBitVec) :
    m.read8 addr = BitVec.ofNat 8 u.toUInt8.toNat ∧
    m.read8 (addr + 1#64) = BitVec.ofNat 8 (u >>> 8).toUInt8.toNat := by
  have ⟨hl, hh⟩ := u16_toBitVec_lo_hi u
  rw [hl, hh]
  have hlo : m.read8 addr = (m.read16 addr).extractLsb' 0 8 := by
    unfold Mem.read16
    rw [BitVec.add_zero]
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, Nat.zero_add,
      BitVec.getLsbD_append, ↓reduceIte]
  have hhi : m.read8 (addr + 1#64) = (m.read16 addr).extractLsb' 8 8 := by
    unfold Mem.read16
    apply BitVec.eq_of_getLsbD_eq; intro k hk
    simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and, BitVec.getLsbD_append,
      show ¬(8 + k < 8) by omega, ↓reduceIte, show 8 + k - 8 = k by omega]
  rw [hlo, hhi, h]; exact ⟨rfl, rfl⟩

/-- `m.readBytes ptr (2 * sf.size) = surfaceToBytes sf` iff every halfword `i < sf.size`
    has `m.read16 (ptr + 2*i) = (sf[i].getD 0).toBitVec`. -/
theorem readBytes_eq_surfaceToBytes_iff (m : Arm64.Memory) (ptr : BitVec 64)
    (sf : Machine.Surface UInt16) :
    m.readBytes ptr (2 * sf.size) = surfaceToBytes sf ↔
      ∀ i (hi : i < sf.size),
        m.read16 (ptr + BitVec.ofNat 64 (2 * i)) = ((sf[i]'hi).getD 0).toBitVec := by
  constructor
  · intro h i hi
    have h0 := congrArg (fun l => l[2 * i]?) h
    have h1 := congrArg (fun l => l[2 * i + 1]?) h
    rw [List.getElem?_eq_getElem (by rw [readBytes_len]; omega),
        List.getElem?_eq_getElem (by rw [surfaceToBytes_length]; omega),
        Option.some.injEq, readBytes_getElem _ _ _ (2 * i) (by omega),
        surfaceToBytes_getElem_even sf hi] at h0
    rw [List.getElem?_eq_getElem (by rw [readBytes_len]; omega),
        List.getElem?_eq_getElem (by rw [surfaceToBytes_length]; omega),
        Option.some.injEq, readBytes_getElem _ _ _ (2 * i + 1) (by omega),
        surfaceToBytes_getElem_odd sf hi] at h1
    have hAddr1 : ptr + BitVec.ofNat 64 (2 * i) + 1#64 = ptr + BitVec.ofNat 64 (2 * i + 1) := by
      rw [BitVec.add_assoc, show BitVec.ofNat 64 (2 * i) + 1#64 = BitVec.ofNat 64 (2 * i + 1) by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]]
    exact read16_of_bytes_u16 m (ptr + BitVec.ofNat 64 (2 * i)) ((sf[i]'hi).getD 0) h0 (hAddr1.symm ▸ h1)
  · intro h
    apply List.ext_getElem (by rw [readBytes_len, surfaceToBytes_length])
    intro k hk1 _
    have hk : k < 2 * sf.size := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk]
    have hi : k / 2 < sf.size := by omega
    have ⟨hlo, hhi⟩ := read8_of_read16_u16 (h (k / 2) hi)
    by_cases hev : k % 2 = 0
    · have hkEq : k = 2 * (k / 2) := by omega
      have hStep : (surfaceToBytes sf)[k]'(by rw [surfaceToBytes_length]; omega) =
          (surfaceToBytes sf)[2 * (k / 2)]'(by rw [surfaceToBytes_length]; omega) := by congr 1
      rw [hStep, surfaceToBytes_getElem_even sf hi, ← hlo, ← hkEq]
    · have hkEq : k = 2 * (k / 2) + 1 := by omega
      have hStep : (surfaceToBytes sf)[k]'(by rw [surfaceToBytes_length]; omega) =
          (surfaceToBytes sf)[2 * (k / 2) + 1]'(by rw [surfaceToBytes_length]; omega) := by congr 1
      rw [hStep, surfaceToBytes_getElem_odd sf hi, ← hhi, BitVec.add_assoc,
          show BitVec.ofNat 64 (2 * (k / 2)) + 1#64 = BitVec.ofNat 64 k by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]; congr 1; omega]

/-- If `m.readBytes ptr (2 * sf.size) = surfaceToBytes sf`, then `memReadU16Surface m ptr sf.size`
    agrees with `sf` on every active cell and holds `some 0x0000` on every padding (`none`) cell. -/
theorem memReadU16Surface_getElem_of_readBytes {m : Arm64.Memory} {ptr : BitVec 64}
    {sf : Machine.Surface UInt16}
    (h : m.readBytes ptr (2 * sf.size) = surfaceToBytes sf)
    (i : Nat) (hi : i < sf.size) :
    (memReadU16Surface m ptr sf.size)[i]'(by rw [memReadU16Surface_size]; exact hi) =
      some ((sf[i]'hi).getD 0) := by
  rw [memReadU16Surface_getElem _ _ _ _ hi]
  have h16 := (readBytes_eq_surfaceToBytes_iff m ptr sf).mp h i hi
  rw [h16]

/-- `firstNaNInSurface` on `memReadU16Surface m ptr sf.size` equals `firstNaNInSurface sf`
    whenever `m.readBytes ptr (2 * sf.size) = surfaceToBytes sf` (because padding `none` cells
    are `0x0000`, which is non-NaN!). -/
theorem firstNaNInSurface_memRead_eq {m : Arm64.Memory} {ptr : BitVec 64}
    {sf : Machine.Surface UInt16}
    (h : m.readBytes ptr (2 * sf.size) = surfaceToBytes sf) :
    firstNaNInSurface (memReadU16Surface m ptr sf.size) = firstNaNInSurface sf := by
  unfold firstNaNInSurface
  have hAux : ∀ (rem idx : Nat), idx + rem = sf.size →
      firstNaNInSurfaceAux (memReadU16Surface m ptr sf.size) idx = firstNaNInSurfaceAux sf idx := by
    intro rem; induction rem with
    | zero =>
      intro idx hSum
      conv => lhs; rw [firstNaNInSurfaceAux.eq_def]
      conv => rhs; rw [firstNaNInSurfaceAux.eq_def]
      simp [memReadU16Surface_size, show ¬(idx < sf.size) by omega]
    | succ r ih =>
      intro idx hSum
      have hi : idx < sf.size := by omega
      conv => lhs; rw [firstNaNInSurfaceAux.eq_def]
      conv => rhs; rw [firstNaNInSurfaceAux.eq_def]
      simp only [memReadU16Surface_size, hi, ↓reduceDIte]
      rw [memReadU16Surface_getElem_of_readBytes h idx hi]
      cases hc : sf[idx]'hi with
      | none =>
        simp only [Option.getD_none, show isF16NaN 0 = false by decide, Bool.false_eq_true, ↓reduceIte]
        exact ih (idx + 1) (by omega)
      | some u =>
        simp only [Option.getD_some]
        by_cases hn : isF16NaN u = true
        · simp [hn]
        · simp only [hn, Bool.false_eq_true, ↓reduceIte]
          exact ih (idx + 1) (by omega)
  exact hAux sf.size 0 (by omega)

/-- Updating memory in place so `memReadU16Surface m' ptr sf.size = canonicalizeNegZeroSurface (memReadU16Surface m ptr sf.size)`
    yields `m'.readBytes ptr (2 * sf.size) = surfaceToBytes (canonicalizeNegZeroSurface sf)`. -/
theorem readBytes_canonicalize_of_memRead {m m' : Arm64.Memory} {ptr : BitVec 64}
    {sf : Machine.Surface UInt16}
    (hOrig : m.readBytes ptr (2 * sf.size) = surfaceToBytes sf)
    (hCan : memReadU16Surface m' ptr sf.size = canonicalizeNegZeroSurface (memReadU16Surface m ptr sf.size)) :
    m'.readBytes ptr (2 * sf.size) = surfaceToBytes (canonicalizeNegZeroSurface sf) := by
  have hSz : (canonicalizeNegZeroSurface sf).size = sf.size := by simp [canonicalizeNegZeroSurface]
  rw [← hSz, readBytes_eq_surfaceToBytes_iff]
  intro i hi
  have hi' : i < sf.size := hSz ▸ hi
  have hElem := congrArg (fun a => a[i]?) hCan
  rw [Array.getElem?_eq_getElem (by rw [memReadU16Surface_size]; exact hi'),
      Array.getElem?_eq_getElem (by simp [canonicalizeNegZeroSurface, memReadU16Surface_size]; exact hi'),
      Option.some.injEq, memReadU16Surface_getElem _ _ _ _ hi'] at hElem
  simp only [canonicalizeNegZeroSurface, Array.getElem_map, memReadU16Surface_getElem_of_readBytes hOrig i hi',
    Option.map_some, Option.some.injEq] at hElem
  have hEq : m'.read16 (ptr + BitVec.ofNat 64 (2 * i)) = (canonicalizeNegZeroU16 ((sf[i]'hi').getD 0)).toBitVec := by
    have := congrArg UInt16.toBitVec hElem
    simpa using this
  rw [hEq]
  simp only [canonicalizeNegZeroSurface, Array.getElem_map]
  cases sf[i]'hi' with
  | none => rfl
  | some u => rfl

/-- Split `firstNaNInSurfaceAux` across two contiguous memory halves `[ptr, ptr + 2*n1)` and `[ptr + 2*n1, ptr + 2*(n1+n2))`. -/
theorem firstNaNInSurface_memRead_add (m : Arm64.Memory) (ptr : BitVec 64) (n1 n2 : Nat) :
    firstNaNInSurface (memReadU16Surface m ptr (n1 + n2)) =
      match firstNaNInSurface (memReadU16Surface m ptr n1) with
      | some i => some i
      | none => (firstNaNInSurface (memReadU16Surface m (ptr + BitVec.ofNat 64 (2 * n1)) n2)).map (n1 + ·) := by
  unfold firstNaNInSurface
  have hShift : ∀ (rem idx : Nat), idx + rem = n2 →
      firstNaNInSurfaceAux (memReadU16Surface m ptr (n1 + n2)) (n1 + idx) =
        (firstNaNInSurfaceAux (memReadU16Surface m (ptr + BitVec.ofNat 64 (2 * n1)) n2) idx).map (n1 + ·) := by
    intro rem; induction rem with
    | zero =>
      intro idx hSum
      conv => lhs; rw [firstNaNInSurfaceAux.eq_def]
      conv => rhs; rw [firstNaNInSurfaceAux.eq_def]
      simp [memReadU16Surface_size, show ¬(n1 + idx < n1 + n2) by omega, show ¬(idx < n2) by omega]
    | succ r ih =>
      intro idx hSum
      conv => lhs; rw [firstNaNInSurfaceAux.eq_def]
      conv => rhs; rw [firstNaNInSurfaceAux.eq_def]
      simp only [memReadU16Surface_size, show n1 + idx < n1 + n2 by omega, show idx < n2 by omega, ↓reduceDIte]
      rw [memReadU16Surface_getElem _ _ _ _ (by omega), memReadU16Surface_getElem _ _ _ _ (by omega)]
      have hAddr : ptr + BitVec.ofNat 64 (2 * (n1 + idx)) =
          ptr + BitVec.ofNat 64 (2 * n1) + BitVec.ofNat 64 (2 * idx) := by
        rw [BitVec.add_assoc, bv64_add_ofNat]; congr 2; omega
      rw [hAddr]
      by_cases hNaN : isF16NaN (UInt16.ofBitVec (m.read16 (ptr + BitVec.ofNat 64 (2 * n1) + BitVec.ofNat 64 (2 * idx)))) = true
      · simp [hNaN]
      · simp only [hNaN, Bool.false_eq_true, ↓reduceIte]
        rw [show n1 + idx + 1 = n1 + (idx + 1) by omega]
        exact ih (idx + 1) (by omega)
  have hFirst : ∀ (rem idx : Nat), idx + rem = n1 →
      firstNaNInSurfaceAux (memReadU16Surface m ptr (n1 + n2)) idx =
        match firstNaNInSurfaceAux (memReadU16Surface m ptr n1) idx with
        | some i => some i
        | none => (firstNaNInSurfaceAux (memReadU16Surface m (ptr + BitVec.ofNat 64 (2 * n1)) n2) 0).map (n1 + ·) := by
    intro rem; induction rem with
    | zero =>
      intro idx hSum
      have hEq : idx = n1 := by omega
      have hNone : firstNaNInSurfaceAux (memReadU16Surface m ptr n1) idx = none := by
        rw [firstNaNInSurfaceAux.eq_def]
        simp [memReadU16Surface_size, hEq]
      rw [hNone, hEq]
      simpa [Nat.add_zero] using hShift n2 0 (by omega)
    | succ r ih =>
      intro idx hSum
      conv => lhs; rw [firstNaNInSurfaceAux.eq_def]
      conv => rhs; rw [firstNaNInSurfaceAux.eq_def]
      simp only [memReadU16Surface_size, show idx < n1 + n2 by omega, show idx < n1 by omega, ↓reduceDIte]
      rw [memReadU16Surface_getElem _ _ _ _ (by omega), memReadU16Surface_getElem _ _ _ _ (by omega)]
      by_cases hNaN : isF16NaN (UInt16.ofBitVec (m.read16 (ptr + BitVec.ofNat 64 (2 * idx)))) = true
      · simp [hNaN]
      · simp only [hNaN, Bool.false_eq_true, ↓reduceIte]
        exact ih (idx + 1) (by omega)
  exact hFirst n1 0 (by omega)

/-- Relate `firstNaNInSurfacesAux` over `cnt` contiguous equal-size (`kvHalf`) surfaces stored
    starting at `kvBase` to a single `firstNaNInSurface (memReadU16Surface m kvBase (cnt * kvHalf))`! -/
theorem firstNaNInSurfacesAux_eq_memRead (m : Arm64.Memory) (kvBase : BitVec 64)
    (kvHalf baseOff : Nat) (surfs : List (Machine.Surface UInt16))
    (hSz : ∀ sf ∈ surfs, sf.size = kvHalf)
    (hMem : ∀ j (hj : j < surfs.length),
      m.readBytes (kvBase + BitVec.ofNat 64 (j * (2 * kvHalf))) (2 * kvHalf) =
        surfaceToBytes (surfs[j]'hj)) :
    firstNaNInSurfacesAux surfs baseOff =
      (firstNaNInSurface (memReadU16Surface m kvBase (surfs.length * kvHalf))).map (baseOff + ·) := by
  induction surfs generalizing kvBase baseOff with
  | nil =>
    simp [firstNaNInSurfacesAux, firstNaNInSurface, firstNaNInSurfaceAux.eq_def, memReadU16Surface_size]
  | cons sf rest ih =>
    have hSfSz : sf.size = kvHalf := hSz sf List.mem_cons_self
    have hLen : (sf :: rest).length * kvHalf = kvHalf + rest.length * kvHalf := by
      simp [Nat.add_mul, Nat.one_mul]; omega
    rw [hLen, firstNaNInSurface_memRead_add]
    have hHeadMem : m.readBytes kvBase (2 * sf.size) = surfaceToBytes sf := by
      rw [hSfSz]; simpa using hMem 0 (Nat.zero_lt_succ _)
    have hHeadNaN : firstNaNInSurface (memReadU16Surface m kvBase kvHalf) = firstNaNInSurface sf := by
      rw [← hSfSz]; exact firstNaNInSurface_memRead_eq hHeadMem
    rw [hHeadNaN]
    unfold firstNaNInSurfacesAux
    cases h1 : firstNaNInSurface sf with
    | some idx => simp
    | none =>
      simp only [Option.map_map]
      rw [hSfSz, ih (kvBase + BitVec.ofNat 64 (2 * kvHalf)) (baseOff + kvHalf)
        (fun s hs => hSz s (List.mem_cons_of_mem _ hs))
        (fun j hj => by
          have h := hMem (j + 1) (Nat.succ_lt_succ hj)
          rw [List.getElem_cons_succ] at h
          rw [BitVec.add_assoc, bv64_add_ofNat, show 2 * kvHalf + j * (2 * kvHalf) = (j + 1) * (2 * kvHalf) by
            rw [Nat.add_mul, Nat.one_mul]; omega]
          exact h)]
      cases firstNaNInSurface (memReadU16Surface m (kvBase + BitVec.ofNat 64 (2 * kvHalf)) (rest.length * kvHalf)) with
      | none => rfl
      | some idx => simp [Nat.add_assoc]

/-- If `memReadU16Surface m' kvBase (cnt * kvHalf) = canonicalizeNegZeroSurface (memReadU16Surface m kvBase (cnt * kvHalf))`,
    then every individual slice `j < cnt` was updated to `canonicalizeNegZeroSurface (surfs[j])`. -/
theorem readBytes_canonicalize_slice {m m' : Arm64.Memory} {kvBase : BitVec 64}
    {kvHalf cnt j : Nat} {sf : Machine.Surface UInt16}
    (hj : j < cnt) (hSfSz : sf.size = kvHalf)
    (hOrig : m.readBytes (kvBase + BitVec.ofNat 64 (j * (2 * kvHalf))) (2 * kvHalf) = surfaceToBytes sf)
    (hCan : memReadU16Surface m' kvBase (cnt * kvHalf) =
      canonicalizeNegZeroSurface (memReadU16Surface m kvBase (cnt * kvHalf))) :
    m'.readBytes (kvBase + BitVec.ofNat 64 (j * (2 * kvHalf))) (2 * kvHalf) =
      surfaceToBytes (canonicalizeNegZeroSurface sf) := by
  have hSubCan : memReadU16Surface m' (kvBase + BitVec.ofNat 64 (j * (2 * kvHalf))) kvHalf =
      canonicalizeNegZeroSurface (memReadU16Surface m (kvBase + BitVec.ofNat 64 (j * (2 * kvHalf))) kvHalf) := by
    apply Array.ext (by simp [canonicalizeNegZeroSurface, memReadU16Surface_size])
    intro i hi1 _
    rw [memReadU16Surface_size] at hi1
    have hIdx : j * kvHalf + i < cnt * kvHalf := by
      have hmul : (j + 1) * kvHalf ≤ cnt * kvHalf := Nat.mul_le_mul_right kvHalf hj
      rw [Nat.add_mul, Nat.one_mul] at hmul; omega
    have hElem := congrArg (fun a => a[j * kvHalf + i]?) hCan
    rw [Array.getElem?_eq_getElem (by rw [memReadU16Surface_size]; exact hIdx),
        Array.getElem?_eq_getElem (by simp [canonicalizeNegZeroSurface, memReadU16Surface_size]; exact hIdx),
        Option.some.injEq, memReadU16Surface_getElem _ _ _ _ hIdx] at hElem
    simp only [canonicalizeNegZeroSurface, Array.getElem_map, memReadU16Surface_getElem _ _ _ _ hIdx,
      memReadU16Surface_getElem _ _ _ _ hi1] at hElem ⊢
    have hAddr : kvBase + BitVec.ofNat 64 (2 * (j * kvHalf + i)) =
        kvBase + BitVec.ofNat 64 (j * (2 * kvHalf)) + BitVec.ofNat 64 (2 * i) := by
      rw [BitVec.add_assoc, bv64_add_ofNat]
      congr 2; rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 j, Nat.mul_assoc]
    rw [hAddr] at hElem; exact hElem
  rw [← hSfSz] at hOrig hSubCan ⊢
  exact readBytes_canonicalize_of_memRead hOrig hSubCan


end Vane.Proofs.Elf.LlmSurfaceBridge
