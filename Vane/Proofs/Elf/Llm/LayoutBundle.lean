module

public import Vane.Proofs.Elf.Llm.LayoutRodata
public import Vane.Proofs.Elf.Llm.LayoutBss
import all Vane.Elf.LlmBundle
import all Vane.Elf.LlmServerEmit
import all Vane.Proofs.Elf.Core.Layout
import Vane.Proofs.Elf.Llm.TopKProps
public import Vane.Proofs.Elf.Llm.StepRules
public section

/-!
# LLM Server Bundle Layout (`Vane.Proofs.Elf.LlmLayoutBundle`)

`CompiledLlmLayout` witness and `assembleLlmBundle_layout` extraction.
Submodule of `Vane.Proofs.Elf.LlmLayout`.
-/
namespace Vane.Proofs.Elf.LlmLayout

open AsmCore
open AsmCore.Process
open Arm64
open Arm64.Process
open Vane.Elf
open Vane.Elf.AArch64
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmTopKProps
-- ============================================================================
-- 3. `CompiledLlmLayout` & Extraction from `assembleLlmServerRaw` / `compileLlmToServerElf`
-- ============================================================================

/-- Complete Segment 0, Segment 1 (`.bss`), and `fd 4` bundle layout witness for a compiled
    persistent LLM server ELF64. -/
structure CompiledLlmLayout (spec : LlmModelSpec) (buf : ByteArray) (srv : CompiledLlmServer) where
  bundle : AssembledLlmBundle
  bundleBytes_eq : srv.bundleBytes = bundle.bundleBytes
  bundleSize_pos : 0 < srv.bundleBytes.size
  bundleSize_le : srv.bundleBytes.size ≤ MAX_LLM_BUNDLE_BYTES
  bundleSize_mod : srv.bundleBytes.size % ANE_PAGE_SIZE_16K = 0
  shmLayout_eq : srv.shmSlotLayout = bundle.shmLayout
  maxSlots_eq : srv.maxSlots = spec.maxSlots
  topK_eq : srv.topK = spec.topK
  numProgs_eq : srv.numProgs = bundle.numProgs
  numProgs_pos : 0 < srv.numProgs
  numProgs_le : srv.numProgs ≤ LLM_MAX_PROGRAM_SLOTS
  execCounts_eq : srv.execCounts = bundle.execCounts
  bssBounds : LlmBssBounds spec bundle.numProgs bundle.bss
  -- `fd 4` bundle table placement
  embed_at : BytesAt (baBytes srv.bundleBytes) bundle.embedRelOff (baBytes spec.embedTable)
  cos_at : BytesAt (baBytes srv.bundleBytes) bundle.cosRelOff (baBytes spec.cosTable)
  sin_at : BytesAt (baBytes srv.bundleBytes) bundle.sinRelOff (baBytes spec.sinTable)
  -- Segment 0 & Segment 1 geometry
  devPathOff : Nat
  devPathOff_eq : devPathOff = LLM_CFG_OFFSET + LLM_CFG_U64_COUNT * 8
  progTableOff : Nat
  preChunks : List LlmChunkRodataInfo
  preTableOff : Nat
  decChunks : List LlmChunkRodataInfo
  decTableOff : Nat
  fnChunk : Option LlmChunkRodataInfo
  fnDescOff : Nat
  lmChunks : List LlmChunkRodataInfo
  lmTableOff : Nat
  seg0Len : Nat
  seg1Vaddr : Nat
  seg1MemSz : Nat
  buf_size : buf.size = seg0Len
  elfBytes_eq : srv.elfBytes = baBytes buf
  seg0Len_ge_hdr : LLM_CFG_OFFSET + LLM_CFG_U64_COUNT * 8 ≤ seg0Len
  seg1Vaddr_eq : seg1Vaddr = alignUp (SEG0_VADDR + seg0Len) PAGE_ALIGN
  seg1MemSz_eq : seg1MemSz = alignUp (Nat.max 1 bundle.bss.totalBssUsed) PAGE_ALIGN
  userEnd_le : seg1Vaddr + seg1MemSz ≤ MAX_USER_END
  -- Exact Segment 0 byte contents
  ehdr_at : BytesAt srv.elfBytes 0 elfHeaderBytes
  phdr0_at : BytesAt srv.elfBytes 64 (phdrBytes 5 0 SEG0_VADDR seg0Len seg0Len)
  phdr1_at : BytesAt srv.elfBytes 120 (phdrBytes 6 0 seg1Vaddr 0 seg1MemSz)
  text_at : BytesAt srv.elfBytes ENTRY_OFFSET (baBytes (encodeInstrs llmServerStartInstrs))
  cfg_fields : List Nat
  cfg_fields_len : cfg_fields.length = LLM_CFG_U64_COUNT
  cfg_fields_eq : cfg_fields =
    [ SEG0_VADDR + devPathOff,
      bundle.numProgs,
      SEG0_VADDR + progTableOff,
      bundle.bundleBytes.size,
      seg1Vaddr + bundle.bss.slotFdsOff,
      seg1Vaddr + bundle.bss.loadArgsOff,
      seg1Vaddr + bundle.bss.reqBufOff,
      seg1Vaddr + bundle.bss.respBufOff,
      seg1Vaddr + bundle.bss.seenSlotsOff,
      seg1Vaddr + bundle.bss.slotPosOff,
      seg1Vaddr + bundle.bss.topKBufOff,
      bundle.shmLayout.slotStride,
      bundle.shmLayout.outOffset,
      bundle.shmLayout.outBytes,
      bundle.shmLayout.totalSize,
      spec.maxSlots,
      spec.topK,
      spec.maxPrefillTokens,
      spec.ctxLen,
      spec.prefillLen,
      spec.vocabSize,
      spec.hiddenSize,
      spec.numLayers,
      spec.numKVHeads,
      spec.headDim / 2,
      spec.maskFP16.toNat,
      bundle.embedRelOff,
      bundle.cosRelOff,
      bundle.sinRelOff,
      seg1Vaddr + bundle.bss.xBufAOff,
      seg1Vaddr + bundle.bss.xBufBOff,
      seg1Vaddr + bundle.bss.cosScratchOff,
      seg1Vaddr + bundle.bss.sinScratchOff,
      seg1Vaddr + bundle.bss.maskScratchOff,
      seg1Vaddr + bundle.bss.kvNewScratchOff,
      seg1Vaddr + bundle.bss.prefillKvScratchOff,
      seg1Vaddr + bundle.bss.lmOutScratchOff,
      seg1Vaddr + bundle.bss.kvBaseOff,
      bundle.bss.kvSlotStride,
      bundle.bss.kvPersistBytes,
      bundle.bss.kvPrefillCacheBytes,
      bundle.bss.kvNewDecBytes,
      bundle.bss.kvNewPreBytes,
      bundle.bss.kvRowBytes,
      bundle.bss.xDecBytes,
      bundle.bss.xPreBytes,
      preChunks.length,
      if preChunks.isEmpty then 0 else SEG0_VADDR + preTableOff,
      decChunks.length,
      SEG0_VADDR + decTableOff,
      if fnChunk.isSome then SEG0_VADDR + fnDescOff else 0,
      seg1Vaddr + bundle.finalNormOutBssOff,
      lmChunks.length,
      SEG0_VADDR + lmTableOff,
      bundle.bss.ropeDecBytes,
      bundle.bss.ropePreBytes,
      bundle.bss.maskDecBytes,
      bundle.bss.maskPreBytes,
      if !spec.prefillChunks.isEmpty then llmSurfRow spec.prefillLen else 0,
      llmSurfRow spec.ctxLen,
      (spec.ctxLen - 1) * bundle.bss.kvRowBytes,
      if !spec.prefillChunks.isEmpty then (spec.ctxLen - spec.prefillLen) * bundle.bss.kvRowBytes else 0,
      if !spec.prefillChunks.isEmpty then spec.prefillLen * bundle.bss.kvRowBytes else 0 ]
  cfg_at : ∀ k (hk : k < cfg_fields.length),
    BytesAt srv.elfBytes (LLM_CFG_OFFSET + 8 * k) (u64BytesLE (cfg_fields[k]'hk))
  devPath_at : BytesAt srv.elfBytes devPathOff (baBytes ABI_ANE_DEV_PATH.toUTF8 ++ [0#8])
  progTable_at : ∀ i (hi : i < bundle.progs.length),
    BytesAt srv.elfBytes (progTableOff + 80 * i) (llmProgEntryBytes (bundle.progs[i]'hi))
  preChunks_payloads_at : ∀ i (hi : i < preChunks.length),
    LlmChunkPayloadsAt srv.elfBytes seg1Vaddr (preChunks[i]'hi)
  preChunkTable_at : ∀ i (hi : i < preChunks.length),
    BytesAt srv.elfBytes (preTableOff + 64 * i) (llmChunkDescBytes seg1Vaddr (preChunks[i]'hi))
  decChunks_payloads_at : ∀ i (hi : i < decChunks.length),
    LlmChunkPayloadsAt srv.elfBytes seg1Vaddr (decChunks[i]'hi)
  decChunkTable_at : ∀ i (hi : i < decChunks.length),
    BytesAt srv.elfBytes (decTableOff + 64 * i) (llmChunkDescBytes seg1Vaddr (decChunks[i]'hi))
  fnChunk_at : ∀ ch, fnChunk = some ch →
    LlmChunkPayloadsAt srv.elfBytes seg1Vaddr ch ∧
    BytesAt srv.elfBytes fnDescOff (llmChunkDescBytes seg1Vaddr ch)
  lmChunks_payloads_at : ∀ i (hi : i < lmChunks.length),
    LlmChunkPayloadsAt srv.elfBytes seg1Vaddr (lmChunks[i]'hi)
  lmChunkTable_at : ∀ i (hi : i < lmChunks.length),
    BytesAt srv.elfBytes (lmTableOff + 64 * i) (llmChunkDescBytes seg1Vaddr (lmChunks[i]'hi))

/-- Segment 1 `.bss` virtual address at byte offset `off` inside an LLM server ELF. -/
@[expose] def llmBssAddr {spec buf srv} (L : CompiledLlmLayout spec buf srv) (off : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (L.seg1Vaddr + off)

theorem llmBssAddr_add {spec buf srv} (L : CompiledLlmLayout spec buf srv) (off d : Nat) :
    llmBssAddr L off + BitVec.ofNat 64 d = llmBssAddr L (off + d) := by
  unfold llmBssAddr; rw [bv64_add_ofNat, Nat.add_assoc]

private theorem packStageBlobsAux_prefix (stages : Array CompiledStagePlan) (idx : Nat)
    (buf : ByteArray) (acc : List LlmProgBundleLayout) :
    ∃ suf, baBytes (packStageBlobsAux stages idx buf acc).1 = baBytes buf ++ suf := by
  induction hrem : stages.size - idx generalizing idx buf acc with
  | zero =>
    unfold packStageBlobsAux
    have hge : ¬ (idx < stages.size) := by omega
    simp only [hge, ↓reduceDIte]; exact ⟨[], by simp⟩
  | succ r ih =>
    have hlt : idx < stages.size := by omega
    unfold packStageBlobsAux
    simp only [hlt, ↓reduceDIte]
    obtain ⟨sNext, hNext⟩ := ih (idx + 1) _ _ (by omega)
    rw [hNext]
    simp only [baBytes_append, baBytes_padToAlign, List.append_assoc]
    exact ⟨_, rfl⟩

private theorem packOneChunkBundle_prefix (plan : CompiledChunkPlan) (progStart : Nat)
    (buf : ByteArray) (acc : List LlmProgBundleLayout) :
    ∃ suf, baBytes (packOneChunkBundle plan progStart buf acc).1 = baBytes buf ++ suf := by
  unfold packOneChunkBundle
  obtain ⟨s1, hs1⟩ := packStageBlobsAux_prefix plan.stages 0 buf acc
  dsimp only
  split
  · exact ⟨s1, hs1⟩
  · rw [baBytes_append, baBytes_padToAlign, hs1]; simp only [List.append_assoc]; exact ⟨_, rfl⟩

private theorem packChunkListAux_prefix (plans : List CompiledChunkPlan) (progStart : Nat)
    (buf : ByteArray) (accP : List LlmProgBundleLayout) (accL : List ChunkStageLocalLayout) :
    ∃ suf, baBytes (packChunkListAux plans progStart buf accP accL).1 = baBytes buf ++ suf := by
  induction plans generalizing progStart buf accP accL with
  | nil => exact ⟨[], by simp [packChunkListAux]⟩
  | cons p rest ih =>
    unfold packChunkListAux
    obtain ⟨s1, hs1⟩ := packOneChunkBundle_prefix p progStart buf accP
    obtain ⟨s2, hs2⟩ := ih _ _ _ _
    rw [hs2, hs1, List.append_assoc]; exact ⟨_, rfl⟩

private theorem packStageBlobsAux_len (sts : Array CompiledStagePlan) (idx : Nat) (b : ByteArray)
    (accP : List LlmProgBundleLayout) :
    (packStageBlobsAux sts idx b accP).2.length = accP.length + (sts.size - idx) := by
  induction hrem : sts.size - idx generalizing idx b accP with
  | zero =>
    unfold packStageBlobsAux
    have hge : sts.size ≤ idx := by omega
    simp [Nat.not_lt.mpr hge]
  | succ k ih =>
    unfold packStageBlobsAux
    have hlt : idx < sts.size := by omega
    simp only [hlt, ↓reduceDIte]
    rw [ih (idx + 1) _ _ (by omega)]
    simp only [List.length_cons]; omega

private theorem packChunkListAux_len (ps : List CompiledChunkPlan) (p0 : Nat) (b : ByteArray)
    (accP : List LlmProgBundleLayout) (accL : List ChunkStageLocalLayout) :
    (packChunkListAux ps p0 b accP accL).2.1.length - accP.length =
      (packChunkListAux ps p0 b accP accL).2.2.2 - p0 ∧
    accP.length ≤ (packChunkListAux ps p0 b accP accL).2.1.length ∧
    p0 ≤ (packChunkListAux ps p0 b accP accL).2.2.2 := by
  induction ps generalizing p0 b accP accL with
  | nil => simp [packChunkListAux]
  | cons p rest ih =>
    unfold packChunkListAux
    rcases hp : packOneChunkBundle p p0 b accP with ⟨buf', progs', lay, nextProg⟩
    have hOne : progs'.length = accP.length + p.stages.size ∧ nextProg = p0 + p.stages.size := by
      have h1 : (packOneChunkBundle p p0 b accP).2.1.length = accP.length + p.stages.size := by
        unfold packOneChunkBundle
        have hst := packStageBlobsAux_len p.stages 0 b accP
        simp only [Nat.sub_zero] at hst; exact hst
      have h2 : (packOneChunkBundle p p0 b accP).2.2.2 = p0 + p.stages.size := rfl
      rw [hp] at h1 h2; exact ⟨h1, h2⟩
    obtain ⟨h1, h2, h3⟩ := ih nextProg buf' progs' (lay :: accL)
    dsimp only; omega

theorem except_bind_ok {ε α β : Type} {x : Except ε α} {f : α → Except ε β} {b : β}
    (h : (x >>= f) = .ok b) : ∃ a, x = .ok a ∧ f a = .ok b := by
  cases x with | error _ => cases h | ok a => exact ⟨a, rfl, h⟩

theorem ite_err_ok {α : Type} {c : Bool} {e : String} {k : Except String α} {v : α}
    (h : (if c = true then .error e else k) = .ok v) : c = false ∧ k = .ok v := by
  cases hc : c with | true => simp [hc] at h | false => simp [hc] at h; exact ⟨rfl, h⟩

theorem ite_prop_jp_ok {α : Type} {P : Prop} [Decidable P] {e : String}
    {k : Unit → Except String α} {v : α}
    (h : (if P then (Except.error e >>= k) else k ()) = .ok v) : ¬ P ∧ k () = .ok v := by
  by_cases hp : P
  · simp [hp, bind, Except.bind] at h
  · simp [hp] at h; exact ⟨hp, h⟩

/-- Extract `.bss` monotone bounds, bundle table placements, and static invariants from
    `assembleLlmBundle`. -/
theorem assembleLlmBundle_layout {spec : LlmModelSpec}
    {prePlans decPlans lmPlans : Array CompiledChunkPlan} {fnPlan : Option CompiledChunkPlan}
    {bundle : AssembledLlmBundle}
    (hBun : assembleLlmBundle spec prePlans decPlans fnPlan lmPlans = .ok bundle) :
    0 < bundle.bundleBytes.size ∧
    bundle.bundleBytes.size % ANE_PAGE_SIZE_16K = 0 ∧
    0 < bundle.numProgs ∧
    bundle.numProgs ≤ LLM_MAX_PROGRAM_SLOTS ∧
    bundle.progs.length = bundle.numProgs ∧
    Nonempty (LlmBssBounds spec bundle.numProgs bundle.bss) ∧
    BytesAt (baBytes bundle.bundleBytes) bundle.embedRelOff (baBytes spec.embedTable) ∧
    BytesAt (baBytes bundle.bundleBytes) bundle.cosRelOff (baBytes spec.cosTable) ∧
    BytesAt (baBytes bundle.bundleBytes) bundle.sinRelOff (baBytes spec.sinTable) := by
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
        let r3 := match fnPlan' with
          | none => (r2.1, r2.2.1, none, r2.2.2.2)
          | some fp => let r := packOneChunkBundle fp r2.2.2.2 r2.1 r2.2.1; (r.1, r.2.1, some r.2.2.1, r.2.2.2)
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
      0 < bundle.bundleBytes.size ∧
      bundle.bundleBytes.size % ANE_PAGE_SIZE_16K = 0 ∧
      0 < bundle.numProgs ∧
      bundle.numProgs ≤ LLM_MAX_PROGRAM_SLOTS ∧
      bundle.progs.length = bundle.numProgs ∧
      Nonempty (LlmBssBounds spec bundle.numProgs bundle.bss) ∧
      BytesAt (baBytes bundle.bundleBytes) bundle.embedRelOff (baBytes spec.embedTable) ∧
      BytesAt (baBytes bundle.bundleBytes) bundle.cosRelOff (baBytes spec.cosTable) ∧
      BytesAt (baBytes bundle.bundleBytes) bundle.sinRelOff (baBytes spec.sinTable) := by
    intro fnPlan' ec hb5
    obtain ⟨hnum, hb5⟩ := ite_err_ok hb5
    let buf1 := padToAlign (ByteArray.empty ++ spec.embedTable) 64
    let buf2 := padToAlign (buf1 ++ spec.cosTable) 64
    let buf3 := padToAlign (buf2 ++ spec.sinTable) 64
    let r1 := packChunkListAux prePlans.toList 0 buf3 [] []
    let r2 := packChunkListAux decPlans.toList r1.2.2.2 r1.1 r1.2.1 []
    let r3 := match fnPlan' with
      | none => (r2.1, r2.2.1, none, r2.2.2.2)
      | some fp => let r := packOneChunkBundle fp r2.2.2.2 r2.1 r2.2.1; (r.1, r.2.1, some r.2.2.1, r.2.2.2)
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
    obtain ⟨hNeq, hb5⟩ := ite_err_ok hb5
    simp only [bne_eq_false_iff_eq] at hNeq
    obtain ⟨preEp, _, hb6⟩ := except_bind_ok hb5
    obtain ⟨decEp, _, hb7⟩ := except_bind_ok hb6
    have hSub : ∃ (fnEp : Option LlmChunkExecPlan) (xNorm : Nat),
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
      | none => dsimp only [bind, Except.bind, pure, Except.pure] at hb7; exact ⟨none, _, hb7⟩
      | some fp =>
        dsimp only [bind, Except.bind, pure, Except.pure] at hb7
        obtain ⟨steps, _, hb7a⟩ := except_bind_ok hb7
        obtain ⟨outCopies, _, hb7b⟩ := except_bind_ok hb7a
        exact ⟨some _, _, hb7b⟩
    obtain ⟨fnEp, xNorm, hb8⟩ := hSub
    obtain ⟨lmEp, _, hb9⟩ := except_bind_ok hb8
    obtain ⟨_, hb9⟩ := ite_err_ok hb9
    have hBunEq : bundle = _ := (Except.ok.inj hb9).symm
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hnum
    have hTargetGe : Nat.max 1 r4.1.size ≤ alignUp16K (Nat.max 1 r4.1.size) := alignUp16K_ge _
    have hMax1 : 1 ≤ Nat.max 1 r4.1.size := Nat.le_max_left 1 r4.1.size
    have hBunSzEq : (pushZeroBytes r4.1 (alignUp16K (Nat.max 1 r4.1.size) - r4.1.size)).size =
        alignUp16K (Nat.max 1 r4.1.size) := by
      rw [Layout.pushZeroBytes_size]
      have hle : r4.1.size ≤ alignUp16K (Nat.max 1 r4.1.size) := Nat.le_trans (Nat.le_max_right 1 _) hTargetGe
      omega
    have hR4Pref : ∃ sTot, baBytes (pushZeroBytes r4.1 (alignUp16K (Nat.max 1 r4.1.size) - r4.1.size)) =
        baBytes buf3 ++ sTot := by
      obtain ⟨s1, hs1⟩ := packChunkListAux_prefix prePlans.toList 0 buf3 [] []
      obtain ⟨s2, hs2⟩ := packChunkListAux_prefix decPlans.toList r1.2.2.2 r1.1 r1.2.1 []
      have hs3 : ∃ s3, baBytes r3.1 = baBytes r2.1 ++ s3 := by
        cases fnPlan' with
        | none => exact ⟨[], by simp [r3]⟩
        | some fp => exact packOneChunkBundle_prefix fp r2.2.2.2 r2.1 r2.2.1
      rcases hs3 with ⟨s3, hs3⟩
      obtain ⟨s4, hs4⟩ := packChunkListAux_prefix lmPlans.toList r3.2.2.2 r3.1 r3.2.1 []
      rw [baBytes_pushZeroBytes, hs4, hs3, hs2, hs1]
      simp only [List.append_assoc]; exact ⟨_, rfl⟩
    rcases hR4Pref with ⟨sTot, hsTot⟩
    have hEmbAt : BytesAt (baBytes buf3 ++ sTot) 0 (baBytes spec.embedTable) := by
      have h1 : BytesAt (baBytes buf1) 0 (baBytes spec.embedTable) := by
        simp only [buf1, baBytes_padToAlign, baBytes_append]
        have h0 : baBytes ByteArray.empty = [] := rfl
        rw [h0, List.nil_append]
        exact (BytesAt.self_right [] (baBytes spec.embedTable)).append_left
      have h2 : BytesAt (baBytes buf2) 0 (baBytes spec.embedTable) := by
        simp only [buf2, baBytes_padToAlign, baBytes_append, List.append_assoc]
        exact h1.append_left
      have h3 : BytesAt (baBytes buf3) 0 (baBytes spec.embedTable) := by
        simp only [buf3, baBytes_padToAlign, baBytes_append, List.append_assoc]
        exact h2.append_left
      exact h3.append_left
    have hCosAt : BytesAt (baBytes buf3 ++ sTot) buf1.size (baBytes spec.cosTable) := by
      have h2 : BytesAt (baBytes buf2) buf1.size (baBytes spec.cosTable) := by
        simp only [buf2, baBytes_padToAlign, baBytes_append]
        rw [← baBytes_length buf1]
        exact (BytesAt.self_right (baBytes buf1) (baBytes spec.cosTable)).append_left
      have h3 : BytesAt (baBytes buf3) buf1.size (baBytes spec.cosTable) := by
        simp only [buf3, baBytes_padToAlign, baBytes_append, List.append_assoc]
        exact h2.append_left
      exact h3.append_left
    have hSinAt : BytesAt (baBytes buf3 ++ sTot) buf2.size (baBytes spec.sinTable) := by
      have h3 : BytesAt (baBytes buf3) buf2.size (baBytes spec.sinTable) := by
        simp only [buf3, baBytes_padToAlign, baBytes_append]
        rw [← baBytes_length buf2]
        exact (BytesAt.self_right (baBytes buf2) (baBytes spec.sinTable)).append_left
      exact h3.append_left
    have hBssB : LlmBssBounds spec ec.totalProgs bssVal := {
      reqBufBytes := reqBufBytes, respBufBytes := respBufBytes, seenSlotsBytes := seenSlotsBytes,
      slotPosBytes := slotPosBytes, topKBufBytes := topKBufBytes, xBufBytes := xBufBytes,
      ropeBufBytes := ropeBufBytes, maskBufBytes := maskBufBytes,
      kvNewScratchBytes := kvNewScratchBytes, prefillKvScratchBytes := prefillKvScratchBytes,
      lmOutScratchBytes := lmOutScratchBytes, stageScratchBytes := stageScratchBytes,
      slotFdsOff_eq := rfl,
      slotFds_le_loadArgs := alignUp_ge _ 64,
      loadArgs_le_reqBuf := alignUp_ge _ 64,
      reqBuf_le_respBuf := alignUp_ge _ 64,
      respBuf_le_seenSlots := alignUp_ge _ 64,
      seenSlots_le_slotPos := alignUp_ge _ 64,
      slotPos_le_topKBuf := alignUp_ge _ 64,
      topKBuf_le_xBufA := alignUp_ge _ 64,
      xBufA_le_xBufB := alignUp_ge _ 64,
      xBufB_le_cosScratch := alignUp_ge _ 64,
      cosScratch_le_sinScratch := alignUp_ge _ 64,
      sinScratch_le_maskScratch := alignUp_ge _ 64,
      maskScratch_le_kvNewScratch := alignUp_ge _ 64,
      kvNewScratch_le_prefillKv := alignUp_ge _ 64,
      prefillKv_le_lmOut := alignUp_ge _ 64,
      lmOut_le_stageScratch := alignUp_ge _ 64,
      stageScratch_le_kvBase := alignUp_ge _ 64,
      kvSlotStride_eq := rfl,
      totalBssUsed_eq := rfl,
      reqBuf_ge_prefill := Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) (alignUp_ge _ 64),
      reqBuf_ge_decode := Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) (alignUp_ge _ 64),
      respBuf_ge := Nat.le_trans (Nat.le_max_right _ _) (alignUp_ge _ 64),
      seenSlots_ge := alignUp_ge _ 64,
      slotPos_ge := alignUp_ge _ 64,
      topKBuf_ge := alignUp_ge _ 64,
      xDec_le_xBuf := Nat.le_max_left _ _,
      xPre_le_xBuf := Nat.le_max_right _ _,
      ropeDec_le_ropeBuf := Nat.le_max_left _ _,
      ropePre_le_ropeBuf := Nat.le_max_right _ _,
      maskDec_le_maskBuf := Nat.le_max_left _ _,
      maskPre_le_maskBuf := Nat.le_max_right _ _
    }
    have hR4Len : r4.2.1.reverse.length = ec.totalProgs := by
      have h1 := packChunkListAux_len prePlans.toList 0 buf3 [] []
      have h2 := packChunkListAux_len decPlans.toList r1.2.2.2 r1.1 r1.2.1 []
      have h4 := packChunkListAux_len lmPlans.toList r3.2.2.2 r3.1 r3.2.1 []
      have hr1 : r1.2.1.length = r1.2.2.2 := by dsimp only [r1]; simp only [List.length_nil, Nat.sub_zero] at h1; omega
      have hr2 : r2.2.1.length = r2.2.2.2 := by dsimp only [r2] at h2 ⊢; omega
      have h3 : r3.2.1.length = r3.2.2.2 := by
        cases fnPlan' with
        | none => dsimp only [r3]; exact hr2
        | some fp =>
          dsimp only [r3, packOneChunkBundle]
          have hst := packStageBlobsAux_len fp.stages 0 r2.1 r2.2.1
          simp only [Nat.sub_zero] at hst
          omega
      have hr4 : r4.2.1.length = r4.2.2.2 := by dsimp only [r4] at h4 ⊢; omega
      rw [List.length_reverse, hr4]
      exact hNeq
    rw [hBunEq]
    refine ⟨by dsimp only; rw [hBunSzEq]; omega,
      by dsimp only; rw [hBunSzEq]; exact alignUp16K_mod _,
      by dsimp only; omega, by dsimp only; omega,
      by dsimp only; exact hR4Len, ⟨hBssB⟩,
      by dsimp only; rw [hsTot]; exact hEmbAt,
      by dsimp only; rw [hsTot]; exact hCosAt,
      by dsimp only; rw [hsTot]; exact hSinAt⟩
  unfold assembleLlmBundle at hBun
  obtain ⟨⟨⟩, _, hb1⟩ := except_bind_ok hBun
  obtain ⟨⟨⟩, _, hb2⟩ := except_bind_ok hb1
  obtain ⟨⟨⟩, _, hb3⟩ := except_bind_ok hb2
  obtain ⟨⟨⟩, _, hb4⟩ := except_bind_ok hb3
  clear hBun hb1 hb2 hb3
  cases hs : spec.finalNorm with
  | none =>
    cases hf : fnPlan with
    | none => rw [hs, hf] at hb4; dsimp only at hb4; exact hAux none hb4
    | some _ => rw [hs, hf] at hb4; simp [bind, Except.bind] at hb4
  | some _ =>
    cases hf : fnPlan with
    | none => rw [hs, hf] at hb4; simp [bind, Except.bind] at hb4
    | some fp =>
      rw [hs, hf] at hb4; dsimp only at hb4
      obtain ⟨⟨⟩, _, hb5⟩ := except_bind_ok hb4
      exact hAux (some fp) hb5


end Vane.Proofs.Elf.LlmLayout
