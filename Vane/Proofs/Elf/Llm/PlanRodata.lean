module
public import Vane.Proofs.Elf.Llm.PlanChunk
public import Vane.Proofs.Elf.Llm.PlanMatch
public import Vane.Proofs.Elf.Llm.PlanBundle


import all Vane.Elf.LlmBundle
import all Vane.Elf.LlmServerEmit
import all Vane.Proofs.Elf.Llm.LayoutSeg0
public import Vane.Proofs.Elf.Llm.LayoutBundle


public section

/-! Single-chunk / bundle / rodata / extraction sub-module of `Vane.Proofs.Elf.LlmPlan` (`LlmPlanRodata`). -/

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

-- ============================================================================
-- 4. `.rodata` Layout Correspondence & `CompiledLlmPlan`
-- ============================================================================

/-- Exact structural correspondence between a chunk's `LlmChunkExecPlan` and its emitted
    `LlmChunkRodataInfo` in Segment 0 `.rodata`. -/
@[expose]
def ChunkRodataMatches (ep : LlmChunkExecPlan) (rd : LlmChunkRodataInfo) : Prop :=
  rd.numSteps = ep.steps.length ∧
  ∃ (hStLen : rd.steps.length = ep.steps.length),
    rd.outCopyCount = ep.outCopies.length ∧
    rd.outCopies = ep.outCopies ∧
    rd.xOutBssOff = ep.xOutBssOff ∧
    rd.startIdx = ep.startIdx ∧
    rd.count = ep.count ∧
    ∀ s (hs : s < ep.steps.length),
      let st := ep.steps[s]'hs
      let sr := rd.steps[s]'(hStLen.symm ▸ hs)
      sr.progIdx = st.progIdx ∧
      sr.bufCount = st.bufs.length ∧
      sr.bufs = st.bufs ∧
      sr.copyCount = st.copies.length ∧
      sr.copies = st.copies

private theorem layoutLlmStepsRodataAux_matches (steps : List LlmStepPlan) (curOff : Nat)
    (acc : List LlmStepRodataLayout) :
    let res := (layoutLlmStepsRodataAux steps curOff acc).1
    ∃ (hResLen : res.length = acc.length + steps.length),
      res.take acc.length = acc.reverse ∧
      ∀ s (hs : s < steps.length),
        let st := steps[s]'hs
        let sr := toLlmStepInfo (res[acc.length + s]'(by omega))
        sr.progIdx = st.progIdx ∧ sr.bufCount = st.bufs.length ∧ sr.bufs = st.bufs ∧
        sr.copyCount = st.copies.length ∧ sr.copies = st.copies := by
  induction steps generalizing curOff acc with
  | nil =>
    simp only [layoutLlmStepsRodataAux, List.length_nil, Nat.add_zero]
    exact ⟨by simp, by rw [show acc.length = acc.reverse.length from List.length_reverse.symm, List.take_length],
      fun _ hs => by cases hs⟩
  | cons st rest ih =>
    dsimp only; unfold layoutLlmStepsRodataAux; dsimp only
    let copyPair := if st.copies.isEmpty then (0, alignUpNat curOff 8 + st.bufs.length * 24)
      else let co := alignUpNat (alignUpNat curOff 8 + st.bufs.length * 24) 8; (co, co + st.copies.length * 32)
    let lay : LlmStepRodataLayout := {
      progIdx := st.progIdx, bufTableOff := alignUpNat curOff 8, bufCount := st.bufs.length,
      copyTableOff := copyPair.1, copyCount := st.copies.length, bufs := st.bufs, copies := st.copies
    }
    obtain ⟨hLen, hTake, hRest⟩ := ih copyPair.2 (lay :: acc)
    have hLen' : (layoutLlmStepsRodataAux rest copyPair.2 (lay :: acc)).1.length = acc.length + (rest.length + 1) := by
      simp only [List.length_cons] at hLen; omega
    have hTk' : (layoutLlmStepsRodataAux rest copyPair.2 (lay :: acc)).1.take acc.length = acc.reverse := by
      have h := congrArg (List.take acc.length) hTake
      simp only [List.length_cons, List.take_take, Nat.min_eq_left (Nat.le_succ _), List.reverse_cons] at h
      rw [List.take_append_of_le_length (by simp)] at h
      exact h.trans (by rw [show acc.length = acc.reverse.length from List.length_reverse.symm, List.take_length])
    refine ⟨hLen', hTk', fun s hs => ?_⟩
    cases s with
    | zero =>
      have hTakeLen : acc.length < ((layoutLlmStepsRodataAux rest copyPair.2 (lay :: acc)).1.take (acc.length + 1)).length := by
        have h1 : (lay :: acc).length = acc.length + 1 := rfl
        rw [← h1, hTake]; simp
      have hAt : (layoutLlmStepsRodataAux rest copyPair.2 (lay :: acc)).1[acc.length]'(by omega) = lay := by
        have h1 : ((layoutLlmStepsRodataAux rest copyPair.2 (lay :: acc)).1.take (acc.length + 1))[acc.length]'hTakeLen = lay := by
          have hEq1 : (lay :: acc).length = acc.length + 1 := rfl
          simp only [← hEq1, hTake, List.reverse_cons]
          rw [List.getElem_append_right (by simp)]; simp
        rwa [List.getElem_take] at h1
      change let sr := toLlmStepInfo ((layoutLlmStepsRodataAux rest copyPair.2 (lay :: acc)).1[acc.length + 0]'(by omega))
        sr.progIdx = st.progIdx ∧ sr.bufCount = st.bufs.length ∧ sr.bufs = st.bufs ∧
        sr.copyCount = st.copies.length ∧ sr.copies = st.copies
      dsimp only; simp only [Nat.add_zero, hAt, toLlmStepInfo, lay]
      exact ⟨trivial, trivial, trivial, trivial, trivial⟩
    | succ s' =>
      have hs' : s' < rest.length := by simpa using hs
      have h1 := hRest s' hs'
      have hidx : acc.length + (s' + 1) = (lay :: acc).length + s' := by simp; omega
      change let st' := rest[s']'hs'
        let sr := toLlmStepInfo ((layoutLlmStepsRodataAux rest copyPair.2 (lay :: acc)).1[acc.length + (s' + 1)]'(by omega))
        sr.progIdx = st'.progIdx ∧ sr.bufCount = st'.bufs.length ∧ sr.bufs = st'.bufs ∧
        sr.copyCount = st'.copies.length ∧ sr.copies = st'.copies
      simpa [hidx] using h1

private theorem layoutOneLlmChunkRodata_matches (ep : LlmChunkExecPlan) (curOff : Nat) :
    ChunkRodataMatches ep (toLlmChunkInfo (layoutOneLlmChunkRodata ep curOff).1) := by
  unfold layoutOneLlmChunkRodata toLlmChunkInfo ChunkRodataMatches
  dsimp only
  obtain ⟨hLen, _, hAt⟩ := layoutLlmStepsRodataAux_matches ep.steps curOff []
  simp only [List.length_nil, Nat.zero_add] at hLen hAt
  refine ⟨hLen, by simp [hLen], rfl, rfl, rfl, rfl, rfl, fun s hs => ?_⟩
  simpa [List.getElem_map] using hAt s hs

private theorem layoutLlmChunksRodataAux_matches (eps : List LlmChunkExecPlan) (curOff : Nat)
    (acc : List LlmChunkRodataLayout) :
    let res := (layoutLlmChunksRodataAux eps curOff acc).1
    ∃ (hResLen : res.length = acc.length + eps.length),
      res.take acc.length = acc.reverse ∧
      ∀ i (hi : i < eps.length),
        ChunkRodataMatches (eps[i]'hi) (toLlmChunkInfo (res[acc.length + i]'(by omega))) := by
  induction eps generalizing curOff acc with
  | nil =>
    simp only [layoutLlmChunksRodataAux, List.length_nil, Nat.add_zero]
    exact ⟨by simp, by rw [show acc.length = acc.reverse.length from List.length_reverse.symm, List.take_length],
      fun _ hi => by cases hi⟩
  | cons ep rest ih =>
    dsimp only; unfold layoutLlmChunksRodataAux; dsimp only
    let p := layoutOneLlmChunkRodata ep curOff
    obtain ⟨hLen, hTake, hRest⟩ := ih p.2 (p.1 :: acc)
    have hLen' : (layoutLlmChunksRodataAux rest p.2 (p.1 :: acc)).1.length = acc.length + (rest.length + 1) := by
      simp only [List.length_cons] at hLen; omega
    have hTk' : (layoutLlmChunksRodataAux rest p.2 (p.1 :: acc)).1.take acc.length = acc.reverse := by
      have h := congrArg (List.take acc.length) hTake
      simp only [List.length_cons, List.take_take, Nat.min_eq_left (Nat.le_succ _), List.reverse_cons] at h
      rw [List.take_append_of_le_length (by simp)] at h
      exact h.trans (by rw [show acc.length = acc.reverse.length from List.length_reverse.symm, List.take_length])
    refine ⟨hLen', hTk', fun i hi => ?_⟩
    cases i with
    | zero =>
      have hTakeLen : acc.length < ((layoutLlmChunksRodataAux rest p.2 (p.1 :: acc)).1.take (acc.length + 1)).length := by
        have h1 : (p.1 :: acc).length = acc.length + 1 := rfl
        rw [← h1, hTake]; simp
      have hAt : (layoutLlmChunksRodataAux rest p.2 (p.1 :: acc)).1[acc.length]'(by omega) = p.1 := by
        have h1 : ((layoutLlmChunksRodataAux rest p.2 (p.1 :: acc)).1.take (acc.length + 1))[acc.length]'hTakeLen = p.1 := by
          have hEq1 : (p.1 :: acc).length = acc.length + 1 := rfl
          simp only [← hEq1, hTake, List.reverse_cons]
          rw [List.getElem_append_right (by simp)]; simp
        rwa [List.getElem_take] at h1
      simp only [Nat.add_zero, List.getElem_cons_zero]
      rw [hAt]
      exact layoutOneLlmChunkRodata_matches ep curOff
    | succ i' =>
      have h1 := hRest i' (by simpa using hi)
      have hidx : acc.length + (i' + 1) = (p.1 :: acc).length + i' := by simp; omega
      simpa [hidx] using h1

/-- Public KV destination list for `layerCount` layers starting at `baseOff` with stride `kvBytes`. -/
@[expose]
def llmLayerKvDsts (baseOff kvBytes layerCount : Nat) : List (Nat × Nat) :=
  ((List.range layerCount).map fun k =>
    [(baseOff + (2 * k) * kvBytes, kvBytes), (baseOff + (2 * k + 1) * kvBytes, kvBytes)]).flatten

/-- Public decode KV input locations for `layerCount` layers starting at `layerStart`. -/
@[expose]
def llmDecodeKvIns (kvPersistBytes layerStart layerCount : Nat) : List (Nat × Nat × Nat) :=
  ((List.range layerCount).map fun k =>
    let layer := layerStart + k
    [(LLM_BASE_KVSLOT, (2 * layer) * kvPersistBytes, kvPersistBytes),
     (LLM_BASE_KVSLOT, (2 * layer + 1) * kvPersistBytes, kvPersistBytes)]).flatten

/-- Public prefill KV input locations for `layerCount` layers in `prefillKvScratch`. -/
@[expose]
def llmPrefillKvIns (prefillKvScratchOff kvPrefillCacheBytes layerCount : Nat) : List (Nat × Nat × Nat) :=
  ((List.range layerCount).map fun k =>
    [(LLM_BASE_BSS, prefillKvScratchOff + (2 * k) * kvPrefillCacheBytes, kvPrefillCacheBytes),
     (LLM_BASE_BSS, prefillKvScratchOff + (2 * k + 1) * kvPrefillCacheBytes, kvPrefillCacheBytes)]).flatten

private theorem buildLayerKvDstsAux_eq (baseOff kvBytes k rem : Nat) (acc : List (Nat × Nat)) :
    buildLayerKvDstsAux baseOff kvBytes k rem acc =
      acc.reverse ++ ((List.range rem).map fun j =>
        [(baseOff + (2 * (k + j)) * kvBytes, kvBytes),
         (baseOff + (2 * (k + j) + 1) * kvBytes, kvBytes)]).flatten := by
  induction rem generalizing k acc with
  | zero => simp [buildLayerKvDstsAux]
  | succ r ih =>
    unfold buildLayerKvDstsAux
    rw [ih (k + 1), List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map]
    simp only [Nat.add_zero, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    congr 3; apply congrArg List.flatten; apply List.map_congr_left; intro j _
    simp only [Function.comp_apply, show k + 1 + j = k + (j + 1) by omega]

private theorem buildDecodeKvInsAux_eq (kvPersistBytes layerStart k rem : Nat) (acc : List (Nat × Nat × Nat)) :
    buildDecodeKvInsAux kvPersistBytes layerStart k rem acc =
      acc.reverse ++ ((List.range rem).map fun j =>
        let layer := layerStart + (k + j)
        [(LLM_BASE_KVSLOT, (2 * layer) * kvPersistBytes, kvPersistBytes),
         (LLM_BASE_KVSLOT, (2 * layer + 1) * kvPersistBytes, kvPersistBytes)]).flatten := by
  induction rem generalizing k acc with
  | zero => simp [buildDecodeKvInsAux]
  | succ r ih =>
    unfold buildDecodeKvInsAux
    rw [ih (k + 1), List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map]
    simp only [Nat.add_zero, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    congr 3; apply congrArg List.flatten; apply List.map_congr_left; intro j _
    simp only [Function.comp_apply, show k + 1 + j = k + (j + 1) by omega]

private theorem buildPrefillKvInsAux_eq (prefillKvScratchOff kvPrefillCacheBytes k rem : Nat)
    (acc : List (Nat × Nat × Nat)) :
    buildPrefillKvInsAux prefillKvScratchOff kvPrefillCacheBytes k rem acc =
      acc.reverse ++ ((List.range rem).map fun j =>
        [(LLM_BASE_BSS, prefillKvScratchOff + (2 * (k + j)) * kvPrefillCacheBytes, kvPrefillCacheBytes),
         (LLM_BASE_BSS, prefillKvScratchOff + (2 * (k + j) + 1) * kvPrefillCacheBytes, kvPrefillCacheBytes)]).flatten := by
  induction rem generalizing k acc with
  | zero => simp [buildPrefillKvInsAux]
  | succ r ih =>
    unfold buildPrefillKvInsAux
    rw [ih (k + 1), List.range_succ_eq_map, List.map_cons, List.flatten_cons, List.map_map]
    simp only [Nat.add_zero, List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
    congr 3; apply congrArg List.flatten; apply List.map_congr_left; intro j _
    simp only [Function.comp_apply, show k + 1 + j = k + (j + 1) by omega]

/-- Graph input locations for prefill chunk `ci` covering `layerCount` layers. -/
@[expose]
def llmPrefillGraphInLocs (bss : LlmBssLayout) (ci layerCount : Nat) : Array (Nat × Nat × Nat) :=
  let xInOff := if ci % 2 == 0 then bss.xBufAOff else bss.xBufBOff
  let baseIns : List (Nat × Nat × Nat) := [
    (LLM_BASE_BSS, xInOff, bss.xPreBytes),
    (LLM_BASE_BSS, bss.cosScratchOff, bss.ropePreBytes),
    (LLM_BASE_BSS, bss.sinScratchOff, bss.ropePreBytes),
    (LLM_BASE_BSS, bss.maskScratchOff, bss.maskPreBytes)
  ]
  (baseIns ++ llmPrefillKvIns bss.prefillKvScratchOff bss.kvPrefillCacheBytes layerCount).toArray

/-- Output destinations for prefill chunk `ci`. -/
@[expose]
def llmPrefillDstOffs (bss : LlmBssLayout) (ci layerCount : Nat) : List (Nat × Nat) :=
  let xOutOff := if ci % 2 == 0 then bss.xBufBOff else bss.xBufAOff
  (xOutOff, bss.xPreBytes) :: llmLayerKvDsts bss.kvNewScratchOff bss.kvNewPreBytes layerCount

/-- Graph input locations for decode chunk `ci` covering `(layerStart, layerCount)`. -/
@[expose]
def llmDecodeGraphInLocs (bss : LlmBssLayout) (ci layerStart layerCount : Nat) : Array (Nat × Nat × Nat) :=
  let xInOff := if ci % 2 == 0 then bss.xBufAOff else bss.xBufBOff
  let baseIns : List (Nat × Nat × Nat) := [
    (LLM_BASE_BSS, xInOff, bss.xDecBytes),
    (LLM_BASE_BSS, bss.cosScratchOff, bss.ropeDecBytes),
    (LLM_BASE_BSS, bss.sinScratchOff, bss.ropeDecBytes),
    (LLM_BASE_BSS, bss.maskScratchOff, bss.maskDecBytes)
  ]
  (baseIns ++ llmDecodeKvIns bss.kvPersistBytes layerStart layerCount).toArray

/-- Output destinations for decode chunk `ci`. -/
@[expose]
def llmDecodeDstOffs (bss : LlmBssLayout) (ci layerCount : Nat) : List (Nat × Nat) :=
  let xOutOff := if ci % 2 == 0 then bss.xBufBOff else bss.xBufAOff
  (xOutOff, bss.xDecBytes) :: llmLayerKvDsts bss.kvNewScratchOff bss.kvNewDecBytes layerCount

/-- Complete bound witness for one compiled LLM chunk inside `CompiledLlmPlan`. -/
structure LlmChunkBound {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    (progsLen : L.bundle.progs.length = L.bundle.numProgs)
    (progVh : ∀ i, i < L.bundle.progs.length → VerifiedHwx)
    (rawOnnx : ByteArray) (expIn expOut : Array (Nat × Nat × Nat))
    (graphInLocs : Array (Nat × Nat × Nat)) (dstOffs : List (Nat × Nat))
    (xOutBssOff startIdx count : Nat) (rd : LlmChunkRodataInfo) where
  plan : CompiledChunkPlan
  compiled : LlmChunkCompiled rawOnnx spec.compileOpts expIn expOut plan
  progStartIdx : Nat
  constRelOff : Nat
  stageOutLocs : Array (Nat × Nat)
  stagePackLocs : Array (Array Nat)
  scratchBytes : Nat
  hProgEnd : progStartIdx + plan.stages.size ≤ L.bundle.numProgs
  hScratchLe : scratchBytes ≤ L.bssBounds.stageScratchBytes
  hScratchBounds : ChunkScratchBounds plan.stages stageOutLocs stagePackLocs scratchBytes
  hConstAt : plan.constantsBlob.size > 0 →
    BytesAt (baBytes srv.bundleBytes) constRelOff (baBytes plan.constantsBlob)
  hProgsMatch : ∀ s (hs : s < plan.stages.size),
    progVh (progStartIdx + s) (by rw [progsLen]; omega) =
      compiled.chain.stageHwx[s]'(compiled.hHwxSz.symm ▸ hs)
  execPlan : LlmChunkExecPlan
  hStepsLen : execPlan.steps.length = plan.stages.size
  hStepsMatch : ∀ s (hs : s < plan.stages.size),
    let sp := plan.stages[s]'hs
    let (outLocOff, outSpan) := stageOutLocs.getD s (0, 0)
    let packLocs := stagePackLocs.getD s #[]
    let st := execPlan.steps[s]'(hStepsLen.symm ▸ hs)
    st.progIdx = progStartIdx + s ∧
    LlmStageSurfacesMatched constRelOff plan.constantsBlob.size graphInLocs plan.stages
      stageOutLocs packLocs L.bundle.bss.stageScratchOff s (L.bundle.bss.stageScratchOff + outLocOff) outSpan
      sp.inputRefs sp.surfaces.toList 0 0 st.bufs st.copies
  hOutCopiesMatch : LlmOutCopiesMatched stageOutLocs L.bundle.bss.stageScratchOff
      plan.outputRefs.toList dstOffs execPlan.outCopies
  hXOut : execPlan.xOutBssOff = xOutBssOff
  hStart : execPlan.startIdx = startIdx
  hCount : execPlan.count = count
  hRodata : ChunkRodataMatches execPlan rd
  hRodataAt : LlmChunkPayloadsAt srv.elfBytes L.seg1Vaddr rd

/-- Complete semantic compilation plan for a persistent LLM `VaneServer` ELF64. -/
structure CompiledLlmPlan (spec : LlmModelSpec) (buf : ByteArray) (srv : CompiledLlmServer) where
  L : CompiledLlmLayout spec buf srv
  specValid : spec.Valid
  chunksTotal : LlmModelChunksTotal spec
  shmWf : shmSlotLayoutWellFormed srv.shmSlotLayout
  shmEqSpec : srv.shmSlotLayout = llmShmSlotLayout spec.maxSlots spec.topK
  execCountsValid : srv.execCounts.ValidFor spec
  numProgsTotal : srv.numProgs = srv.execCounts.totalProgs
  progsLen : L.bundle.progs.length = L.bundle.numProgs
  progVh : ∀ i, i < L.bundle.progs.length → VerifiedHwx
  progBounds : ∀ i (hi : i < L.bundle.progs.length),
    LlmProgBound srv.bundleBytes (L.bundle.progs[i]'hi) (progVh i hi)
  -- Prefill chunks
  preChunksLen : L.preChunks.length = spec.prefillChunks.size
  preChunksBound : ∀ ci (hci : ci < spec.prefillChunks.size),
    let c := spec.prefillChunks[ci]'hci
    let xOutOff := if ci % 2 == 0 then L.bundle.bss.xBufBOff else L.bundle.bss.xBufAOff
    LlmChunkBound L progsLen progVh c.rawOnnx
      (llmLayerChunkExpectedInDims spec spec.prefillLen c.layerCount)
      (llmLayerChunkExpectedOutDims spec spec.prefillLen c.layerCount)
      (llmPrefillGraphInLocs L.bundle.bss ci c.layerCount)
      (llmPrefillDstOffs L.bundle.bss ci c.layerCount)
      xOutOff c.layerStart c.layerCount
      (L.preChunks[ci]'(preChunksLen.symm ▸ hci))
  preStepsEq : ∀ ci (hci : ci < spec.prefillChunks.size),
    srv.execCounts.prefillSteps.getD ci 0 = (preChunksBound ci hci).plan.stages.size
  -- Decode chunks
  decChunksLen : L.decChunks.length = spec.decodeChunks.size
  decChunksBound : ∀ ci (hci : ci < spec.decodeChunks.size),
    let c := spec.decodeChunks[ci]'hci
    let xOutOff := if ci % 2 == 0 then L.bundle.bss.xBufBOff else L.bundle.bss.xBufAOff
    LlmChunkBound L progsLen progVh c.rawOnnx
      (llmLayerChunkExpectedInDims spec 1 c.layerCount)
      (llmLayerChunkExpectedOutDims spec 1 c.layerCount)
      (llmDecodeGraphInLocs L.bundle.bss ci c.layerStart c.layerCount)
      (llmDecodeDstOffs L.bundle.bss ci c.layerCount)
      xOutOff c.layerStart c.layerCount
      (L.decChunks[ci]'(decChunksLen.symm ▸ hci))
  decStepsEq : ∀ ci (hci : ci < spec.decodeChunks.size),
    srv.execCounts.decodeSteps.getD ci 0 = (decChunksBound ci hci).plan.stages.size
  -- Optional finalNorm
  fnBound :
    let xAfterDec := if spec.decodeChunks.size % 2 == 0 then L.bundle.bss.xBufAOff else L.bundle.bss.xBufBOff
    match spec.finalNorm with
    | none =>
      L.fnChunk = none ∧
      L.bundle.finalNormOutBssOff = xAfterDec ∧
      srv.execCounts.finalNormSteps = 0
    | some fnOnnx =>
      let xOutOff := if xAfterDec == L.bundle.bss.xBufAOff then L.bundle.bss.xBufBOff else L.bundle.bss.xBufAOff
      ∃ rd, L.fnChunk = some rd ∧
        L.bundle.finalNormOutBssOff = xOutOff ∧
        Nonempty (LlmChunkBound L progsLen progVh fnOnnx
          (llmFinalNormExpectedDims spec) (llmFinalNormExpectedDims spec)
          #[(LLM_BASE_BSS, xAfterDec, L.bundle.bss.xDecBytes)]
          [(xOutOff, L.bundle.bss.xDecBytes)]
          xOutOff 0 0 rd) ∧
        srv.execCounts.finalNormSteps = rd.numSteps
  -- LM-head chunks
  lmChunksLen : L.lmChunks.length = spec.lmHeadChunks.size
  lmChunksBound : ∀ ci (hci : ci < spec.lmHeadChunks.size),
    let c := spec.lmHeadChunks[ci]'hci
    LlmChunkBound L progsLen progVh c.rawOnnx
      (llmLmHeadChunkExpectedInDims spec)
      (llmLmHeadChunkExpectedOutDims c.vocabCount)
      #[(LLM_BASE_BSS, L.bundle.finalNormOutBssOff, L.bundle.bss.xDecBytes)]
      [(L.bundle.bss.lmOutScratchOff, llmSurfSpan c.vocabCount 1 1)]
      L.bundle.bss.lmOutScratchOff c.vocabStart c.vocabCount
      (L.lmChunks[ci]'(lmChunksLen.symm ▸ hci))
  lmStepsEq : ∀ ci (hci : ci < spec.lmHeadChunks.size),
    srv.execCounts.lmHeadSteps.getD ci 0 = (lmChunksBound ci hci).plan.stages.size
  -- Extra `.bss` sizing bounds needed by `LlmExecBridge` & `LlmRequest`
  hMaxDecLayers : ∀ ci (hci : ci < spec.decodeChunks.size),
    2 * (spec.decodeChunks[ci]'hci).layerCount * L.bundle.bss.kvNewDecBytes ≤ L.bssBounds.kvNewScratchBytes
  hMaxPreLayers : ∀ ci (hci : ci < spec.prefillChunks.size),
    2 * (spec.prefillChunks[ci]'hci).layerCount * L.bundle.bss.kvNewPreBytes ≤ L.bssBounds.kvNewScratchBytes ∧
    2 * (spec.prefillChunks[ci]'hci).layerCount * L.bundle.bss.kvPrefillCacheBytes ≤ L.bssBounds.prefillKvScratchBytes
  hMaxLmVocab : ∀ ci (hci : ci < spec.lmHeadChunks.size),
    llmSurfSpan (spec.lmHeadChunks[ci]'hci).vocabCount 1 1 ≤ L.bssBounds.lmOutScratchBytes
  hShmTotalLe : L.bundle.shmLayout.totalSize ≤ 256 * 1024 * 1024
  hShmTotalPos : 0 < L.bundle.shmLayout.totalSize
  hBssFields :
    L.bundle.bss.kvRowBytes = llmSurfRow spec.headDim ∧
    L.bundle.bss.kvPersistBytes = llmSurfSpan spec.numKVHeads (spec.ctxLen - 1) spec.headDim ∧
    L.bundle.bss.kvPrefillCacheBytes = (if !spec.prefillChunks.isEmpty then llmSurfSpan spec.numKVHeads (spec.ctxLen - spec.prefillLen) spec.headDim else 0) ∧
    L.bundle.bss.kvNewDecBytes = llmSurfSpan spec.numKVHeads 1 spec.headDim ∧
    L.bundle.bss.kvNewPreBytes = (if !spec.prefillChunks.isEmpty then llmSurfSpan spec.numKVHeads spec.prefillLen spec.headDim else 0) ∧
    L.bundle.bss.xDecBytes = llmSurfSpan spec.hiddenSize 1 1 ∧
    L.bundle.bss.xPreBytes = (if !spec.prefillChunks.isEmpty then llmSurfSpan spec.hiddenSize 1 spec.prefillLen else 0) ∧
    L.bundle.bss.ropeDecBytes = llmSurfSpan 1 (spec.headDim / 2) 1 ∧
    L.bundle.bss.ropePreBytes = (if !spec.prefillChunks.isEmpty then llmSurfSpan 1 (spec.headDim / 2) spec.prefillLen else 0) ∧
    L.bundle.bss.maskDecBytes = llmSurfSpan 1 1 spec.ctxLen ∧
    L.bundle.bss.maskPreBytes = (if !spec.prefillChunks.isEmpty then llmSurfSpan 1 spec.prefillLen spec.ctxLen else 0)

end Vane.Proofs.Elf.LlmPlan
