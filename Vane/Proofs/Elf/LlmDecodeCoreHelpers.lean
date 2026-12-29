module

import all Vane.Proofs.Elf.LlmStepRules
import Vane.Proofs.Elf.LlmExecBridgeDesc
import Vane.Proofs.Elf.LlmSurfaceBridge
import Vane.Proofs.Elf.StepRules
import all Vane.Proofs.Elf.Layout
import Vane.Proofs.Elf.LlmInv
public import Vane.Proofs.Elf.LlmHostPackHelpers
public import Vane.Proofs.Elf.LlmLoader
import all Vane.Proofs.Elf.LlmLoader
public import Vane.Proofs.Elf.LlmPlanRodata
public import Vane.Proofs.Elf.LlmTopKProps
import all Vane.Proofs.Elf.LlmTopKProps
import Vane.Proofs.Elf.LlmSurfaceBridgeBase
import Vane.Proofs.Elf.LlmSurfaceBridgeKv
import Vane.Proofs.Elf.LlmTopKLoop

public section

/-!
# Decode Core Helpers (`Vane.Proofs.Elf.LlmDecodeCoreHelpers`)

Shared `.cfg` / chunk-descriptor readouts, `.bss` range helpers, `exactTopKStepList` invariants,
`llmSlotMatchesMem_after_writeKVDecode`, and pure decode-chunk input-frame lemmas. Submodule of
`Vane.Proofs.Elf.LlmDecodeCore`.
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
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmTopKProps
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmTopKLoop
open Vane.Proofs.Elf.LlmInv
open Vane.Proofs.Elf.LlmExecBridge
open Vane.Proofs.Elf.LlmSurfaceBridge

-- ============================================================================
-- 1. Shared `.cfg`, Chunk Descriptor, `.bss` & Top-K Helpers
-- ============================================================================

theorem specValid_vocabLt {spec : LlmModelSpec} (h : spec.Valid) :
    spec.vocabSize < TOKEN_INVALID.toNat := by
  rcases h with ⟨_, _, _, _, _, _, h1, _⟩; exact h1

theorem specValid_ctxLt {spec : LlmModelSpec} (h : spec.Valid) :
    spec.ctxLen < POS_POISONED.toNat := by
  rcases h with ⟨_, _, _, _, _, _, _, _, h1, _⟩; exact h1

theorem specValid_maxSlotsLt {spec : LlmModelSpec} (h : spec.Valid) :
    spec.maxSlots < TOKEN_INVALID.toNat := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, h1, _⟩; exact h1

theorem specValid_maxPrefillPos {spec : LlmModelSpec} (h : spec.Valid) :
    1 ≤ spec.maxPrefillTokens := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩; exact h1

theorem specValid_maxPrefillLe {spec : LlmModelSpec} (h : spec.Valid) :
    spec.maxPrefillTokens ≤ spec.ctxLen := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, h1, _⟩; exact h1

theorem writeKVDecodeSlot_canonicalize (cache newKV : Machine.Surface UInt16)
    (pos numKVHeads cacheSlots headDim : Nat) :
    writeKVDecodeSlot cache (canonicalizeNegZeroSurface newKV) pos numKVHeads cacheSlots headDim =
      writeKVDecodeSlot cache newKV pos numKVHeads cacheSlots headDim := by
  unfold writeKVDecodeSlot
  split
  · rfl
  · dsimp only
    congr 1
    funext h r col
    split
    · unfold elem canonicalizeNegZeroSurface
      simp only [Array.getD_eq_getD_getElem?, Array.getElem?_map]
      cases newKV[surfOffset { c := numKVHeads, h := 1, w := headDim } h.val 0 col.val / 2]? with
      | none => rfl
      | some o =>
        cases o with
        | none => rfl
        | some u =>
          dsimp only [Option.map_some, Option.getD_some, canonicalizeNegZeroU16]
          split <;> rfl
    · rfl

theorem llmCfg_at {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    (k : Nat) (hk : k < LLM_CFG_U64_COUNT) {v : Nat}
    (hv : L.cfg_fields[k]? = some v) :
    FrozenRead64 m
      (BitVec.ofNat 64 LLM_CFG_VADDR + BitVec.ofNat 64 (8 * k))
      (BitVec.ofNat 64 v) := by
  have h := llmCfg_frozenRead64 hmem k hk
  have hv' : L.cfg_fields[k]'(L.cfg_fields_len ▸ hk) = v := by
    rw [List.getElem?_eq_getElem (L.cfg_fields_len ▸ hk), Option.some.injEq] at hv; exact hv
  rwa [hv'] at h

theorem llmCfg_bss_at {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    (k : Nat) (hk : k < LLM_CFG_U64_COUNT) {off : Nat}
    (hv : L.cfg_fields[k]? = some (L.seg1Vaddr + off)) :
    FrozenRead64 m
      (BitVec.ofNat 64 LLM_CFG_VADDR + BitVec.ofNat 64 (8 * k))
      (llmBssAddr L off) :=
  llmCfg_at hmem k hk hv

theorem llmCfg_rodata_at {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    (k : Nat) (hk : k < LLM_CFG_U64_COUNT) {off : Nat}
    (hv : L.cfg_fields[k]? = some (SEG0_VADDR + off)) :
    FrozenRead64 m
      (BitVec.ofNat 64 LLM_CFG_VADDR + BitVec.ofNat 64 (8 * k))
      (llmRodataAddr off) :=
  llmCfg_at hmem k hk hv

theorem llmChunkDesc_tail_read64s {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {off : Nat} {ch : LlmChunkRodataInfo}
    (h : BytesAt srv.elfBytes off (llmChunkDescBytes L.seg1Vaddr ch)) :
    FrozenRead64 m (llmRodataAddr off + 32#64) (llmBssAddr L ch.xOutBssOff) ∧
    FrozenRead64 m (llmRodataAddr off + 40#64) (BitVec.ofNat 64 ch.startIdx) ∧
    FrozenRead64 m (llmRodataAddr off + 48#64) (BitVec.ofNat 64 ch.count) := by
  have hf := fun k v (hsub : BytesAt (llmChunkDescBytes L.seg1Vaddr ch) (8 * k) (u64BytesLE v)) => by
    have h1 := llmRodata_frozenRead64 hmem (h.trans hsub)
    rwa [← llmRodataAddr_add] at h1
  have hlen : ∀ x, (u64BytesLE x).length = 8 := fun _ => rfl
  let w0 := u64BytesLE (SEG0_VADDR + ch.stepTableOff)
  let w1 := u64BytesLE ch.numSteps
  let w2 := u64BytesLE (if ch.outCopyCount == 0 then 0 else SEG0_VADDR + ch.outCopyTableOff)
  let w3 := u64BytesLE ch.outCopyCount
  let w4 := u64BytesLE (L.seg1Vaddr + ch.xOutBssOff)
  let w5 := u64BytesLE ch.startIdx
  let w6 := u64BytesLE ch.count
  let w7 := u64BytesLE 0
  have hEq : llmChunkDescBytes L.seg1Vaddr ch = w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6 ++ w7 := by
    unfold llmChunkDescBytes; simp only [w0, w1, w2, w3, w4, w5, w6, w7, List.append_assoc]
  have hPre4 : (w0 ++ w1 ++ w2 ++ w3).length = 32 := by simp [w0, w1, w2, w3, hlen]
  have hPre5 : (w0 ++ w1 ++ w2 ++ w3 ++ w4).length = 40 := by simp [w0, w1, w2, w3, w4, hlen]
  have hPre6 : (w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5).length = 48 := by simp [w0, w1, w2, w3, w4, w5, hlen]
  refine ⟨hf 4 (L.seg1Vaddr + ch.xOutBssOff) ?_, hf 5 ch.startIdx ?_, hf 6 ch.count ?_⟩
  · rw [hEq, show w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6 ++ w7 = (w0 ++ w1 ++ w2 ++ w3) ++ w4 ++ (w5 ++ w6 ++ w7) by
      simp [List.append_assoc]]
    have hm := bytesAt_mid (w0 ++ w1 ++ w2 ++ w3) w4 (w5 ++ w6 ++ w7)
    rwa [hPre4] at hm
  · rw [hEq, show w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6 ++ w7 = (w0 ++ w1 ++ w2 ++ w3 ++ w4) ++ w5 ++ (w6 ++ w7) by
      simp [List.append_assoc]]
    have hm := bytesAt_mid (w0 ++ w1 ++ w2 ++ w3 ++ w4) w5 (w6 ++ w7)
    rwa [hPre5] at hm
  · rw [hEq, show w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5 ++ w6 ++ w7 = (w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5) ++ w6 ++ w7 by
      simp [List.append_assoc]]
    have hm := bytesAt_mid (w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5) w6 w7
    rwa [hPre6] at hm

theorem llmBss_seg1MemSz_lt64 {spec buf srv} (L : CompiledLlmLayout spec buf srv) :
    L.seg1MemSz < 2 ^ 64 := by
  have h := L.userEnd_le; have hV : MAX_USER_END = 2 ^ 37 := rfl; omega

theorem llmBss_canRead {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {off len : Nat} (hfit : off + len ≤ L.seg1MemSz) :
    m.canRead (llmBssAddr L off) len = true := by
  induction len generalizing off with
  | zero => rfl
  | succ k ih =>
    unfold Mem.canRead Mem.allPerm Mem.allMetaReadable
    simp only [Bool.and_eq_true]
    have hrec := ih (off := off + 1) (by omega)
    unfold Mem.canRead at hrec; simp only [Bool.and_eq_true] at hrec
    have hadd : llmBssAddr L off + 1#64 = llmBssAddr L (off + 1) := llmBssAddr_add L off 1
    rw [hadd]
    exact ⟨⟨by rw [hmem.bssPerm off (by omega)]; rfl, hrec.1⟩,
           ⟨hmem.bssMeta off (by omega), hrec.2⟩⟩

theorem llmBss_canWrite {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {off len : Nat} (hfit : off + len ≤ L.seg1MemSz) :
    m.canWrite (llmBssAddr L off) len = true := by
  induction len generalizing off with
  | zero => rfl
  | succ k ih =>
    unfold Mem.canWrite Mem.allPerm
    simp only [Bool.and_eq_true]
    have hadd : llmBssAddr L off + 1#64 = llmBssAddr L (off + 1) := llmBssAddr_add L off 1
    rw [hadd]
    exact ⟨by rw [hmem.bssPerm off (by omega)]; decide, ih (off := off + 1) (by omega)⟩

theorem llmBss_addr_ne_of_lt {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    {off1 off2 : Nat} (h1 : off1 < L.seg1MemSz) (h2 : off2 < L.seg1MemSz) (hne : off1 ≠ off2) :
    llmBssAddr L off1 ≠ llmBssAddr L off2 := by
  intro heq
  have hMax := L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have ht := congrArg BitVec.toNat heq
  unfold llmBssAddr at ht
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
  omega

theorem llmBss_addr_ne_of_ne {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    {off1 off2 : Nat} (h1 : off1 < L.seg1MemSz) (h2 : off2 < L.seg1MemSz) (hne : off1 ≠ off2) :
    llmBssAddr L off1 ≠ llmBssAddr L off2 :=
  llmBss_addr_ne_of_lt L h1 h2 hne

theorem exactTopKStepList_preserves (acc : List (UInt16 × TopKEntry)) (xs : List (UInt32 × UInt16))
    {acc' : List (UInt16 × TopKEntry)}
    (hs : TopKSorted acc) (hv : ∀ p ∈ acc, TopKEntryValid p)
    (h : exactTopKStepList acc xs = .ok acc') :
    acc'.length = acc.length ∧ TopKSorted acc' ∧ (∀ p ∈ acc', TopKEntryValid p) := by
  induction xs generalizing acc with
  | nil =>
    simp only [exactTopKStepList, Except.ok.injEq] at h; subst h; exact ⟨rfl, hs, hv⟩
  | cons p rest ih =>
    rcases p with ⟨tokId, u⟩
    unfold exactTopKStepList at h
    cases hnan : isF16NaN u
    · simp only [hnan, Bool.false_eq_true, ↓reduceIte] at h
      have hVNew : TopKEntryValid (fp16OrderKey (canonicalizeNegZeroU16 u),
          { tokenId := tokId, logitFp16 := canonicalizeNegZeroU16 u }) := by
        refine Or.inr ⟨rfl, canonicalizeNegZeroU16_nonNaN hnan, ?_⟩
        dsimp only [canonicalizeNegZeroU16]
        split
        · rfl
        · rfl
      obtain ⟨hl, hs', hv'⟩ := ih _ (insertTopKList_sorted _ _ _ hs)
        (insertTopKList_valid _ _ _ hVNew hv) h
      exact ⟨hl.trans (insertTopKList_length _ _ _), hs', hv'⟩
    · simp only [hnan, ↓reduceIte, reduceCtorEq] at h

theorem bv64_mul_nat {a b : Nat} (h : a * b < 2 ^ 64) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  by_cases hb : b = 0
  · subst hb; simp
  · by_cases ha : a = 0
    · subst ha; simp
    · apply BitVec.eq_of_toNat_eq
      have h1 : a < 2 ^ 64 := by
        have : a ≤ a * b := Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero hb); omega
      have h2 : b < 2 ^ 64 := by
        have : b ≤ a * b := Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero ha); omega
      rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h]

theorem llmBss_chain_order {spec buf srv} (L : CompiledLlmLayout spec buf srv) :
    L.bundle.bss.slotFdsOff = 0 ∧
    L.bundle.bss.slotFdsOff + L.bundle.numProgs * 8 ≤ L.bundle.bss.loadArgsOff ∧
    L.bundle.bss.loadArgsOff + 448 ≤ L.bundle.bss.reqBufOff ∧
    L.bundle.bss.reqBufOff + L.bssBounds.reqBufBytes ≤ L.bundle.bss.respBufOff ∧
    L.bundle.bss.respBufOff + L.bssBounds.respBufBytes ≤ L.bundle.bss.seenSlotsOff ∧
    L.bundle.bss.seenSlotsOff + L.bssBounds.seenSlotsBytes ≤ L.bundle.bss.slotPosOff ∧
    L.bundle.bss.slotPosOff + L.bssBounds.slotPosBytes ≤ L.bundle.bss.topKBufOff ∧
    L.bundle.bss.topKBufOff + L.bssBounds.topKBufBytes ≤ L.bundle.bss.xBufAOff ∧
    L.bundle.bss.xBufAOff + L.bssBounds.xBufBytes ≤ L.bundle.bss.xBufBOff ∧
    L.bundle.bss.xBufBOff + L.bssBounds.xBufBytes ≤ L.bundle.bss.cosScratchOff ∧
    L.bundle.bss.cosScratchOff + L.bssBounds.ropeBufBytes ≤ L.bundle.bss.sinScratchOff ∧
    L.bundle.bss.sinScratchOff + L.bssBounds.ropeBufBytes ≤ L.bundle.bss.maskScratchOff ∧
    L.bundle.bss.maskScratchOff + L.bssBounds.maskBufBytes ≤ L.bundle.bss.kvNewScratchOff ∧
    L.bundle.bss.kvNewScratchOff + L.bssBounds.kvNewScratchBytes ≤ L.bundle.bss.prefillKvScratchOff ∧
    L.bundle.bss.prefillKvScratchOff + L.bssBounds.prefillKvScratchBytes ≤ L.bundle.bss.lmOutScratchOff ∧
    L.bundle.bss.lmOutScratchOff + L.bssBounds.lmOutScratchBytes ≤ L.bundle.bss.stageScratchOff ∧
    L.bundle.bss.stageScratchOff + L.bssBounds.stageScratchBytes ≤ L.bundle.bss.kvBaseOff ∧
    L.bundle.bss.kvBaseOff + spec.maxSlots * L.bundle.bss.kvSlotStride ≤ L.seg1MemSz := by
  let b := L.bssBounds
  have hTot := llmBss_total_le_seg1MemSz L
  exact ⟨b.slotFdsOff_eq, by rw [b.slotFdsOff_eq]; simpa using b.slotFds_le_loadArgs,
    b.loadArgs_le_reqBuf, b.reqBuf_le_respBuf, b.respBuf_le_seenSlots,
    b.seenSlots_le_slotPos, b.slotPos_le_topKBuf, b.topKBuf_le_xBufA,
    b.xBufA_le_xBufB, b.xBufB_le_cosScratch, b.cosScratch_le_sinScratch,
    b.sinScratch_le_maskScratch, b.maskScratch_le_kvNewScratch,
    b.kvNewScratch_le_prefillKv, b.prefillKv_le_lmOut, b.lmOut_le_stageScratch,
    b.stageScratch_le_kvBase, by rw [← b.totalBssUsed_eq]; exact hTot⟩

theorem llmBss_kvSlot_fit {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    {slotIdx : Nat} (hs : slotIdx < spec.maxSlots) :
    L.bundle.bss.kvBaseOff + slotIdx * L.bundle.bss.kvSlotStride + L.bundle.bss.kvSlotStride ≤ L.seg1MemSz := by
  have h1 : (slotIdx + 1) * L.bundle.bss.kvSlotStride ≤ spec.maxSlots * L.bundle.bss.kvSlotStride :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h1
  have hTot := llmBss_total_le_seg1MemSz L
  rw [L.bssBounds.totalBssUsed_eq] at hTot
  omega

theorem llmBss_kvSlot_ne_other {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    {s1 s2 o1 o2 : Nat} (hs1 : s1 < spec.maxSlots) (hs2 : s2 < spec.maxSlots) (hne : s1 ≠ s2)
    (ho1 : o1 < L.bundle.bss.kvSlotStride) (ho2 : o2 < L.bundle.bss.kvSlotStride) :
    llmBssAddr L (L.bundle.bss.kvBaseOff + s1 * L.bundle.bss.kvSlotStride + o1) ≠
    llmBssAddr L (L.bundle.bss.kvBaseOff + s2 * L.bundle.bss.kvSlotStride + o2) := by
  have hf1 := llmBss_kvSlot_fit L hs1; have hf2 := llmBss_kvSlot_fit L hs2
  apply llmBss_addr_ne_of_lt L (by omega) (by omega)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h : (s1 + 1) * L.bundle.bss.kvSlotStride ≤ s2 * L.bundle.bss.kvSlotStride :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h; omega
  · have h : (s2 + 1) * L.bundle.bss.kvSlotStride ≤ s1 * L.bundle.bss.kvSlotStride :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h; omega

set_option maxHeartbeats 500000 in
theorem llmSlotMatchesMem_after_writeKVDecode {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {m0 m1 : Arm64.Memory} {slotIdx pos layerStart layerCount : Nat}
    {kCache vCache outs : Array (Machine.Surface UInt16)}
    (hs : slotIdx < spec.maxSlots)
    (hPosLt : pos < spec.ctxLen)
    (hLayerBnd : layerStart + layerCount ≤ spec.numLayers)
    (hkSz : kCache.size = spec.numLayers) (hvSz : vCache.size = spec.numLayers)
    (hkDims : ∀ l (hl : l < spec.numLayers),
      SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (kCache[l]'(hkSz.symm ▸ hl)))
    (hvDims : ∀ l (hl : l < spec.numLayers),
      SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (vCache[l]'(hvSz.symm ▸ hl)))
    (hkClean : ∀ l (hl : l < spec.numLayers), SurfaceClean (kCache[l]'(hkSz.symm ▸ hl)))
    (hvClean : ∀ l (hl : l < spec.numLayers), SurfaceClean (vCache[l]'(hvSz.symm ▸ hl)))
    (hkMem0 : ∀ l (hl : l < spec.numLayers),
      m0.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
        surfaceToBytes (kCache[l]'(hkSz.symm ▸ hl)))
    (hvMem0 : ∀ l (hl : l < spec.numLayers),
      m0.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
        surfaceToBytes (vCache[l]'(hvSz.symm ▸ hl)))
    (hOutsSz : outs.size = 1 + 2 * layerCount)
    (hOutsDims : ∀ si (hsi : si < 2 * layerCount),
      SurfaceHasDims { c := spec.numKVHeads, h := 1, w := spec.headDim } (outs[1 + si]'(by omega)))
    (hOutsNN : ∀ si (hsi : si < 2 * layerCount), firstNaNInSurface (outs[1 + si]'(by omega)) = none)
    (hKvNewMem : ∀ si (hsi : si < 2 * layerCount),
      m0.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewDecBytes))
        P.L.bundle.bss.kvNewDecBytes =
        surfaceToBytes (canonicalizeNegZeroSurface (outs[1 + si]'(by omega))))
    (hWrite :
      let kvSlotBase := llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride)
      let persistPlaneBytes := (spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes
      if pos < spec.ctxLen - 1 then
        (∀ si < 2 * layerCount, ∀ h < spec.numKVHeads, ∀ b < P.L.bundle.bss.kvRowBytes,
          m1.read8 (kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * P.L.bundle.bss.kvPersistBytes) +
            BitVec.ofNat 64 (si * P.L.bundle.bss.kvPersistBytes + pos * P.L.bundle.bss.kvRowBytes + h * persistPlaneBytes + b)) =
          m0.read8 (llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff +
            BitVec.ofNat 64 (si * P.L.bundle.bss.kvNewDecBytes + h * P.L.bundle.bss.kvRowBytes + b))) ∧
        (∀ a, (∀ si < 2 * layerCount, ∀ h < spec.numKVHeads, ∀ b < P.L.bundle.bss.kvRowBytes,
          a ≠ kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * P.L.bundle.bss.kvPersistBytes) +
            BitVec.ofNat 64 (si * P.L.bundle.bss.kvPersistBytes + pos * P.L.bundle.bss.kvRowBytes + h * persistPlaneBytes + b)) →
          m1.read8 a = m0.read8 a)
      else m1 = m0) :
    let res := applyDecodeKVUpdatesAux spec outs pos layerStart 0 layerCount kCache vCache
    res.1.size = spec.numLayers ∧ res.2.size = spec.numLayers ∧
    (∀ l (hl : l < spec.numLayers),
      SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim }
        (res.1[l]'(by rw [(applyDecodeKVUpdatesAux_size spec outs pos layerStart 0 layerCount kCache vCache hkSz hvSz).1]; exact hl)) ∧
      SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim }
        (res.2[l]'(by rw [(applyDecodeKVUpdatesAux_size spec outs pos layerStart 0 layerCount kCache vCache hkSz hvSz).2]; exact hl)) ∧
      SurfaceClean
        (res.1[l]'(by rw [(applyDecodeKVUpdatesAux_size spec outs pos layerStart 0 layerCount kCache vCache hkSz hvSz).1]; exact hl)) ∧
      SurfaceClean
        (res.2[l]'(by rw [(applyDecodeKVUpdatesAux_size spec outs pos layerStart 0 layerCount kCache vCache hkSz hvSz).2]; exact hl)) ∧
      m1.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
        surfaceToBytes (res.1[l]'(by rw [(applyDecodeKVUpdatesAux_size spec outs pos layerStart 0 layerCount kCache vCache hkSz hvSz).1]; exact hl)) ∧
      m1.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
        surfaceToBytes (res.2[l]'(by rw [(applyDecodeKVUpdatesAux_size spec outs pos layerStart 0 layerCount kCache vCache hkSz hvSz).2]; exact hl))) := by
  have hSz := applyDecodeKVUpdatesAux_size spec outs pos layerStart 0 layerCount kCache vCache hkSz hvSz
  have hProps := applyDecodeKVUpdatesAux_props spec outs pos layerStart 0 layerCount kCache vCache hkSz hvSz
  have hRowEq : P.L.bundle.bss.kvRowBytes = llmSurfRow spec.headDim := P.hBssFields.1
  have hPersEq : P.L.bundle.bss.kvPersistBytes = llmSurfSpan spec.numKVHeads (spec.ctxLen - 1) spec.headDim := P.hBssFields.2.1
  have hNewEq : P.L.bundle.bss.kvNewDecBytes = llmSurfSpan spec.numKVHeads 1 spec.headDim := P.hBssFields.2.2.2.1
  have hSlotFit := llmBss_kvSlot_fit P.L hs
  have hPersPlaneEq : (spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes = llmSurfPlane (spec.ctxLen - 1) spec.headDim := by
    rw [hRowEq]; rfl
  have hOneSurf : ∀ (l : Nat) (hl : l < spec.numLayers) (isV : Bool) (oldSf : Machine.Surface UInt16),
      SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } oldSf →
      SurfaceClean oldSf →
      m0.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l + if isV then 1 else 0) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
        surfaceToBytes oldSf →
      let newSf := if layerStart ≤ l ∧ l < layerStart + layerCount then
          writeKVDecodeSlot oldSf (outs.getD (1 + (2 * (l - layerStart) + if isV then 1 else 0)) #[]) pos
            spec.numKVHeads (spec.ctxLen - 1) spec.headDim
        else oldSf
      SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } newSf ∧
      SurfaceClean newSf ∧
      m1.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l + if isV then 1 else 0) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
        surfaceToBytes newSf := by
    intro l hl isV oldSf hOldD hOldC hOldM
    dsimp only
    let idx := 2 * l + if isV then 1 else 0
    have hInSlot := P.L.bssBounds.kvLayerSurface_in_slot slotIdx l hl isV
    dsimp only at hInSlot
    by_cases hIn : layerStart ≤ l ∧ l < layerStart + layerCount
    · simp only [hIn]
      let si := 2 * (l - layerStart) + if isV then 1 else 0
      have hsi : si < 2 * layerCount := by cases isV <;> simp [si] <;> omega
      have hGetD : outs.getD (1 + si) #[] = outs[1 + si]'(by omega) := by
        simp [Array.getD, show 1 + si < outs.size by omega]
      rw [hGetD]
      have hDNew : SurfaceHasDims { c := spec.numKVHeads, h := 1, w := spec.headDim } (outs[1 + si]'(by omega)) :=
        hOutsDims si hsi
      have hNNNew : firstNaNInSurface (outs[1 + si]'(by omega)) = none := hOutsNN si hsi
      have hDRes : SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim }
          (writeKVDecodeSlot oldSf (outs[1 + si]'(by omega)) pos spec.numKVHeads (spec.ctxLen - 1) spec.headDim) := by
        unfold writeKVDecodeSlot; split
        · exact hOldD
        · exact ⟨_, rfl⟩
      have hCRes := surfaceClean_writeKVDecodeSlot hOldC hNNNew pos spec.numKVHeads (spec.ctxLen - 1) spec.headDim
      refine ⟨hDRes, hCRes, ?_⟩
      by_cases hPLt : pos < spec.ctxLen - 1
      · simp only [hPLt, ↓reduceIte] at hWrite
        rcases hWrite with ⟨hWrEq, hWrOut⟩
        have hIdxEq : 2 * layerStart + si = idx := by cases isV <;> simp [si, idx] <;> omega
        have hKvNewS := hKvNewMem si hsi
        have hOldM' : m0.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
            idx * P.L.bundle.bss.kvPersistBytes)) (llmSurfSpan spec.numKVHeads (spec.ctxLen - 1) spec.headDim) =
            surfaceToBytes oldSf := by rw [← hPersEq]; exact hOldM
        have hKvNewS' : m0.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewDecBytes))
            (llmSurfSpan spec.numKVHeads 1 spec.headDim) =
            surfaceToBytes (canonicalizeNegZeroSurface (outs[1 + si]'(by omega))) := by rw [← hNewEq]; exact hKvNewS
        have hPersAddr : ∀ (h b : Nat),
            llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
              idx * P.L.bundle.bss.kvPersistBytes) +
              BitVec.ofNat 64 (pos * llmSurfRow spec.headDim + h * llmSurfPlane (spec.ctxLen - 1) spec.headDim + b) =
            llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride) +
              BitVec.ofNat 64 (2 * layerStart * P.L.bundle.bss.kvPersistBytes) +
              BitVec.ofNat 64 (si * P.L.bundle.bss.kvPersistBytes + pos * P.L.bundle.bss.kvRowBytes +
                h * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) + b) := fun h b => by
          rw [llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]
          congr 1
          rw [hPersPlaneEq, hRowEq, ← hIdxEq, Nat.add_mul]; omega
        have hNewAddr : ∀ (h b : Nat),
            llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewDecBytes) +
              BitVec.ofNat 64 (h * llmSurfRow spec.headDim + b) =
            llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff +
              BitVec.ofNat 64 (si * P.L.bundle.bss.kvNewDecBytes + h * P.L.bundle.bss.kvRowBytes + b) := fun h b => by
          rw [llmBssAddr_add, llmBssAddr_add]; congr 1; rw [hRowEq]; omega
        conv => lhs; arg 3; rw [hPersEq]
        rw [← writeKVDecodeSlot_canonicalize]
        refine writeKVDecodeSlot_mem_eq (specValid_numKVHeadsPos P.specValid)
          (by have := specValid_ctxGe2 P.specValid; omega) (specValid_headDimPos P.specValid)
          hPLt hOldD (surfaceHasDims_canonicalize hDNew) (surfaceClean_canonicalizeNegZeroSurface hNNNew)
          hOldM' hKvNewS' (fun h hh b hb => ?_) (fun h hh r hr hne b hb => ?_)
        · rw [hPersAddr h b, hNewAddr h b]
          exact hWrEq si hsi h hh b (by rw [hRowEq]; exact hb)
        · rw [llmBssAddr_add]
          refine hWrOut _ fun si' hsi' h' hh' b' hb' heq => ?_
          rw [llmBssAddr_add, llmBssAddr_add] at heq
          have hIdx'In := P.L.bssBounds.kvLayerSurface_in_slot slotIdx (layerStart + si' / 2) (by omega) (si' % 2 == 1)
          have hSi'Eq : 2 * (layerStart + si' / 2) + (if (si' % 2 == 1) = true then 1 else 0) = 2 * layerStart + si' := by
            by_cases hodd : si' % 2 = 1
            · simp [hodd]; omega
            · have hev : si' % 2 = 0 := by omega
              simp [hev]; omega
          dsimp only at hIdx'In; rw [hSi'Eq] at hIdx'In
          have hOffL : h * llmSurfPlane (spec.ctxLen - 1) spec.headDim + r * llmSurfRow spec.headDim + b <
              P.L.bundle.bss.kvPersistBytes := by
            rw [hPersEq]; unfold llmSurfSpan llmSurfPlane
            have h1 : (r + 1) * llmSurfRow spec.headDim ≤ (spec.ctxLen - 1) * llmSurfRow spec.headDim :=
              Nat.mul_le_mul_right _ (by omega)
            have h2 : (h + 1) * ((spec.ctxLen - 1) * llmSurfRow spec.headDim) ≤
                spec.numKVHeads * ((spec.ctxLen - 1) * llmSurfRow spec.headDim) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1 h2; omega
          have hOffR : pos * P.L.bundle.bss.kvRowBytes + h' * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) + b' <
              P.L.bundle.bss.kvPersistBytes := by
            rw [hPersEq, hRowEq]; unfold llmSurfSpan llmSurfPlane
            have h1 : (pos + 1) * llmSurfRow spec.headDim ≤ (spec.ctxLen - 1) * llmSurfRow spec.headDim :=
              Nat.mul_le_mul_right _ (by omega)
            have h2 : (h' + 1) * ((spec.ctxLen - 1) * llmSurfRow spec.headDim) ≤
                spec.numKVHeads * ((spec.ctxLen - 1) * llmSurfRow spec.headDim) :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1 h2; omega
          have hOffNe : P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
              idx * P.L.bundle.bss.kvPersistBytes +
              (h * llmSurfPlane (spec.ctxLen - 1) spec.headDim + r * llmSurfRow spec.headDim + b) ≠
              P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
              2 * layerStart * P.L.bundle.bss.kvPersistBytes +
              (si' * P.L.bundle.bss.kvPersistBytes + pos * P.L.bundle.bss.kvRowBytes +
                h' * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) + b') := by
            intro hNat
            have hNat' : idx * P.L.bundle.bss.kvPersistBytes +
                (h * llmSurfPlane (spec.ctxLen - 1) spec.headDim + r * llmSurfRow spec.headDim + b) =
                (2 * layerStart + si') * P.L.bundle.bss.kvPersistBytes +
                (h' * llmSurfPlane (spec.ctxLen - 1) spec.headDim + pos * llmSurfRow spec.headDim + b') := by
              rw [hPersPlaneEq, hRowEq] at hNat
              rw [Nat.add_mul (2 * layerStart) si']; omega
            have hSurfEq : idx = 2 * layerStart + si' := by
              by_cases hS : idx = 2 * layerStart + si'
              · exact hS
              · rcases Nat.lt_or_gt_of_ne hS with hlt | hgt
                · have hM : (idx + 1) * P.L.bundle.bss.kvPersistBytes ≤ (2 * layerStart + si') * P.L.bundle.bss.kvPersistBytes :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at hM; omega
                · have hM : (2 * layerStart + si' + 1) * P.L.bundle.bss.kvPersistBytes ≤ idx * P.L.bundle.bss.kvPersistBytes :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at hM; rw [hPersPlaneEq, hRowEq] at hOffR; omega
            rw [hSurfEq] at hNat'
            have hInS : h * llmSurfPlane (spec.ctxLen - 1) spec.headDim + r * llmSurfRow spec.headDim + b =
                h' * llmSurfPlane (spec.ctxLen - 1) spec.headDim + pos * llmSurfRow spec.headDim + b' := by omega
            have hPlEq : h = h' := by
              have hRowL : r * llmSurfRow spec.headDim + b < llmSurfPlane (spec.ctxLen - 1) spec.headDim := by
                unfold llmSurfPlane
                have h1 : (r + 1) * llmSurfRow spec.headDim ≤ (spec.ctxLen - 1) * llmSurfRow spec.headDim :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, Nat.one_mul] at h1; omega
              have hRowR : pos * llmSurfRow spec.headDim + b' < llmSurfPlane (spec.ctxLen - 1) spec.headDim := by
                unfold llmSurfPlane
                have h1 : (pos + 1) * llmSurfRow spec.headDim ≤ (spec.ctxLen - 1) * llmSurfRow spec.headDim :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, Nat.one_mul] at h1; omega
              by_cases hH : h = h'
              · exact hH
              · rcases Nat.lt_or_gt_of_ne hH with hlt | hgt
                · have hM : (h + 1) * llmSurfPlane (spec.ctxLen - 1) spec.headDim ≤ h' * llmSurfPlane (spec.ctxLen - 1) spec.headDim :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at hM; omega
                · have hM : (h' + 1) * llmSurfPlane (spec.ctxLen - 1) spec.headDim ≤ h * llmSurfPlane (spec.ctxLen - 1) spec.headDim :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at hM; omega
            rw [hPlEq] at hInS
            have hREq : r = pos := by
              rw [hRowEq] at hb'
              rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
              · have hM : (r + 1) * llmSurfRow spec.headDim ≤ pos * llmSurfRow spec.headDim :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, Nat.one_mul] at hM; omega
              · have hM : (pos + 1) * llmSurfRow spec.headDim ≤ r * llmSurfRow spec.headDim :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, Nat.one_mul] at hM; omega
            exact hne hREq
          exact llmBss_addr_ne_of_ne P.L (by dsimp only [idx]; omega) (by rw [Nat.add_mul] at hIdx'In; omega) hOffNe heq
      · simp only [hPLt, ↓reduceIte] at hWrite
        rw [hWrite]; unfold writeKVDecodeSlot
        simp only [show pos ≥ spec.ctxLen - 1 by omega, ↓reduceIte]
        exact hOldM
    · simp only [hIn, ↓reduceIte]
      refine ⟨hOldD, hOldC, ?_⟩
      by_cases hPLt : pos < spec.ctxLen - 1
      · simp only [hPLt, ↓reduceIte] at hWrite
        rcases hWrite with ⟨_, hWrOut⟩
        rw [← hOldM]
        apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
        intro k hk1 _
        have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
        rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
        refine hWrOut _ fun si' hsi' h' hh' b' hb' heq => ?_
        rw [llmBssAddr_add, llmBssAddr_add] at heq
        have hIdx'In := P.L.bssBounds.kvLayerSurface_in_slot slotIdx (layerStart + si' / 2) (by omega) (si' % 2 == 1)
        have hSi'Eq : 2 * (layerStart + si' / 2) + (if (si' % 2 == 1) = true then 1 else 0) = 2 * layerStart + si' := by
          by_cases hodd : si' % 2 = 1
          · simp only [hodd, beq_self_eq_true, ↓reduceIte]; omega
          · have h0 : si' % 2 = 0 := by omega
            simp only [h0, show (0 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]; omega
        dsimp only at hIdx'In; rw [hSi'Eq] at hIdx'In
        have hOffR : pos * P.L.bundle.bss.kvRowBytes + h' * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) + b' <
            P.L.bundle.bss.kvPersistBytes := by
          rw [hPersEq, hRowEq]; unfold llmSurfSpan llmSurfPlane
          have h1 : (pos + 1) * llmSurfRow spec.headDim ≤ (spec.ctxLen - 1) * llmSurfRow spec.headDim :=
            Nat.mul_le_mul_right _ (by omega)
          have h2 : (h' + 1) * ((spec.ctxLen - 1) * llmSurfRow spec.headDim) ≤
              spec.numKVHeads * ((spec.ctxLen - 1) * llmSurfRow spec.headDim) :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1 h2; omega
        have hSurfNe : idx ≠ 2 * layerStart + si' := by cases isV <;> simp [idx] <;> omega
        have hOffNe : P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
            idx * P.L.bundle.bss.kvPersistBytes + k ≠
            P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
            2 * layerStart * P.L.bundle.bss.kvPersistBytes +
            (si' * P.L.bundle.bss.kvPersistBytes + pos * P.L.bundle.bss.kvRowBytes +
              h' * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) + b') := by
          intro hNat
          have hNat' : idx * P.L.bundle.bss.kvPersistBytes + k =
              (2 * layerStart + si') * P.L.bundle.bss.kvPersistBytes +
              (pos * P.L.bundle.bss.kvRowBytes + h' * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) + b') := by
            rw [Nat.add_mul (2 * layerStart) si']; omega
          rcases Nat.lt_or_gt_of_ne hSurfNe with hlt | hgt
          · have hM : (idx + 1) * P.L.bundle.bss.kvPersistBytes ≤ (2 * layerStart + si') * P.L.bundle.bss.kvPersistBytes :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hM; omega
          · have hM : (2 * layerStart + si' + 1) * P.L.bundle.bss.kvPersistBytes ≤ idx * P.L.bundle.bss.kvPersistBytes :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at hM; omega
        exact llmBss_addr_ne_of_ne P.L (by dsimp only [idx]; omega) (by rw [Nat.add_mul] at hIdx'In; omega) hOffNe heq
      · simp only [hPLt, ↓reduceIte] at hWrite; rw [hWrite]; exact hOldM
  refine ⟨hSz.1, hSz.2, fun l hl => ?_⟩
  obtain ⟨hpK, hpV⟩ := hProps l hl
  simp only [Nat.add_zero] at hpK hpV
  have hK := hOneSurf l hl false (kCache[l]'(hkSz.symm ▸ hl)) (hkDims l hl) (hkClean l hl) (by simpa using hkMem0 l hl)
  have hV := hOneSurf l hl true (vCache[l]'(hvSz.symm ▸ hl)) (hvDims l hl) (hvClean l hl) (by simpa using hvMem0 l hl)
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hK
  simp only [↓reduceIte, show ∀ n, 1 + (2 * n + 1) = 2 + 2 * n by intro n; omega] at hV
  rw [hpK, hpV]
  exact ⟨hK.1, hV.1, hK.2.1, hV.2.1, hK.2.2, hV.2.2⟩

-- ============================================================================
-- 2. `dec_core_chunk_loop` (`pcAt 1066..1102`) & `fn_decode_one_core` (`pcAt 1056..1102`)
-- ============================================================================


/-- Size bound used by the decode chunk loop: the chunk descriptor table fits in the ELF. -/
theorem decodeChunks_size_lt_pow32 {spec buf srv} (P : CompiledLlmPlan spec buf srv) :
    spec.decodeChunks.size < 2 ^ 32 := by
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hL := P.decChunksLen
  have hPos : 0 < spec.decodeChunks.size := by
    have hne := specValid_decodeNonEmpty P.specValid
    cases hz : spec.decodeChunks.size with
    | zero => simp [Array.eq_empty_of_size_eq_zero hz] at hne
    | succ _ => exact Nat.succ_pos _
  have hAt := (P.L.decChunkTable_at (spec.decodeChunks.size - 1) (by omega)).1
  rw [P.L.elfBytes_eq, baBytes_length, P.L.buf_size, llmChunkDescBytes_length] at hAt
  have hS1 : SEG0_VADDR + P.L.seg0Len ≤ P.L.seg1Vaddr := by rw [P.L.seg1Vaddr_eq]; exact alignUp_ge _ _
  omega

/-- The input frame built for one decode chunk has the expected input dimensions. -/
theorem decodeChunkFrame_dims {spec : LlmModelSpec} {xCur cos sin mask : Machine.Surface UInt16}
    {kCache vCache : Array (Machine.Surface UInt16)} {layerStart layerCount : Nat}
    (hkSz : kCache.size = spec.numLayers) (hvSz : vCache.size = spec.numLayers)
    (hXD : SurfaceHasDims { c := spec.hiddenSize, h := 1, w := 1 } xCur)
    (hCosD : SurfaceHasDims { c := 1, h := spec.headDim / 2, w := 1 } cos)
    (hSinD : SurfaceHasDims { c := 1, h := spec.headDim / 2, w := 1 } sin)
    (hMaskD : SurfaceHasDims { c := 1, h := 1, w := spec.ctxLen } mask)
    (hkD : ∀ l (hl : l < spec.numLayers),
      SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (kCache[l]'(hkSz.symm ▸ hl)))
    (hvD : ∀ l (hl : l < spec.numLayers),
      SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (vCache[l]'(hvSz.symm ▸ hl)))
    (hRange : layerStart + layerCount ≤ spec.numLayers) :
    SurfacesHaveDims (llmLayerChunkInDims spec 1 layerCount)
      (buildDecodeChunkInputsAux kCache vCache layerStart 0 layerCount #[xCur, cos, sin, mask]) := by
  let frame := buildDecodeChunkInputsAux kCache vCache layerStart 0 layerCount #[xCur, cos, sin, mask]
  change SurfacesHaveDims (llmLayerChunkInDims spec 1 layerCount) frame
  have hFrameSz : frame.size = 4 + 2 * layerCount := by
    dsimp only [frame]; rw [buildDecodeChunkInputsAux_size]; rfl
  have hLen : (llmLayerChunkInDims spec 1 layerCount).length = 4 + 2 * layerCount := by
    simp [llmLayerChunkInDims]; omega
  refine ⟨by rw [hFrameSz, hLen], fun ⟨i, hi⟩ => ?_⟩
  dsimp only
  by_cases hi4 : i < 4
  · have hEqF : frame[i]'(by rw [hFrameSz]; omega) = (#[xCur, cos, sin, mask] : Array (Machine.Surface UInt16))[i]'hi4 :=
      buildDecodeChunkInputsAux_getElem_lt kCache vCache layerStart 0 layerCount #[xCur, cos, sin, mask] i hi4
    rw [hEqF]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · simpa [llmLayerChunkInDims] using hXD
    · simpa [llmLayerChunkInDims] using hCosD
    · simpa [llmLayerChunkInDims] using hSinD
    · simpa [llmLayerChunkInDims] using hMaskD
  · have hEqF := buildDecodeChunkInputsAux_getElem_kv kCache vCache layerStart 0 layerCount
      #[xCur, cos, sin, mask] (i - 4) (by omega)
    have hEqF' : frame[i]'(by rw [hFrameSz]; omega) =
        if (i - 4) % 2 = 0 then kCache.getD (layerStart + (i - 4) / 2) #[]
        else vCache.getD (layerStart + (i - 4) / 2) #[] := by
      have h1 : frame[4 + (i - 4)]'(by rw [hFrameSz]; omega) =
          if (i - 4) % 2 = 0 then kCache.getD (layerStart + (i - 4) / 2) #[]
          else vCache.getD (layerStart + (i - 4) / 2) #[] := by
        simpa [Nat.add_zero] using hEqF
      exact (by congr 1; omega : frame[i]'(by rw [hFrameSz]; omega) = frame[4 + (i - 4)]'(by rw [hFrameSz]; omega)).trans h1
    have hDimEq : (llmLayerChunkInDims spec 1 layerCount)[i]'hi =
        { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } := by
      have hIdx : i < (([{ c := spec.hiddenSize, h := 1, w := 1 }, { c := 1, h := spec.headDim / 2, w := 1 },
          { c := 1, h := spec.headDim / 2, w := 1 }, { c := 1, h := 1, w := spec.ctxLen }] : List Vane.Pe.TensorDims) ++
          (List.replicate layerCount
            ([{ c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim },
              { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim }] : List Vane.Pe.TensorDims)).flatten).length := by
        simp; omega
      have hEq0 : (llmLayerChunkInDims spec 1 layerCount)[i]'hi =
          (([{ c := spec.hiddenSize, h := 1, w := 1 }, { c := 1, h := spec.headDim / 2, w := 1 },
            { c := 1, h := spec.headDim / 2, w := 1 }, { c := 1, h := 1, w := spec.ctxLen }] : List Vane.Pe.TensorDims) ++
            (List.replicate layerCount
              ([{ c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim },
                { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim }] : List Vane.Pe.TensorDims)).flatten)[i]'hIdx := rfl
      rw [hEq0, List.getElem_append_right (by simp; omega)]
      simp only [List.length_cons, List.length_nil]
      have hSub : i - 4 < (List.replicate layerCount
          ([{ c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim },
            { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim }] : List Vane.Pe.TensorDims)).flatten.length := by
        simp; omega
      have hMem := List.getElem_mem hSub
      simp only [List.mem_flatten, List.mem_replicate] at hMem
      rcases hMem with ⟨_, ⟨_, rfl⟩, hm2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
      rcases hm2 with heq | heq <;> exact heq
    change SurfaceHasDims ((llmLayerChunkInDims spec 1 layerCount)[i]'hi) (frame[i]'(by rw [hFrameSz]; omega))
    rw [hEqF', hDimEq]
    have hRangeC : layerStart + layerCount ≤ spec.numLayers := hRange
    have hlLt : layerStart + (i - 4) / 2 < spec.numLayers := by omega
    split
    · simp only [Array.getD, show layerStart + (i - 4) / 2 < kCache.size by omega, ↓reduceDIte]
      exact hkD _ hlLt
    · simp only [Array.getD, show layerStart + (i - 4) / 2 < vCache.size by omega, ↓reduceDIte]
      exact hvD _ hlLt

/-- Every surface in the input frame built for one decode chunk is clean. -/
theorem decodeChunkFrame_clean {spec : LlmModelSpec} {xCur cos sin mask : Machine.Surface UInt16}
    {kCache vCache : Array (Machine.Surface UInt16)} {layerStart layerCount : Nat}
    (hkSz : kCache.size = spec.numLayers) (hvSz : vCache.size = spec.numLayers)
    (hXC : SurfaceClean xCur) (hCosC : SurfaceClean cos) (hSinC : SurfaceClean sin)
    (hMaskC : SurfaceClean mask)
    (hkC : ∀ l (hl : l < spec.numLayers), SurfaceClean (kCache[l]'(hkSz.symm ▸ hl)))
    (hvC : ∀ l (hl : l < spec.numLayers), SurfaceClean (vCache[l]'(hvSz.symm ▸ hl)))
    (hRange : layerStart + layerCount ≤ spec.numLayers) :
    ∀ i (hi : i < (buildDecodeChunkInputsAux kCache vCache layerStart 0 layerCount #[xCur, cos, sin, mask]).size),
      SurfaceClean ((buildDecodeChunkInputsAux kCache vCache layerStart 0 layerCount #[xCur, cos, sin, mask])[i]'hi) := by
  let frame := buildDecodeChunkInputsAux kCache vCache layerStart 0 layerCount #[xCur, cos, sin, mask]
  change ∀ i (hi : i < frame.size), SurfaceClean (frame[i]'hi)
  have hFrameSz : frame.size = 4 + 2 * layerCount := by
    dsimp only [frame]; rw [buildDecodeChunkInputsAux_size]; rfl
  intro i hi
  have hiLt4 : i < 4 + 2 * layerCount := by rw [← hFrameSz]; exact hi
  by_cases hi4 : i < 4
  · have hEqF : frame[i]'hi = (#[xCur, cos, sin, mask] : Array (Machine.Surface UInt16))[i]'hi4 :=
      buildDecodeChunkInputsAux_getElem_lt kCache vCache layerStart 0 layerCount #[xCur, cos, sin, mask] i hi4
    rw [hEqF]
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by omega) with rfl | rfl | rfl | rfl
    · exact hXC
    · exact hCosC
    · exact hSinC
    · exact hMaskC
  · have hEqF := buildDecodeChunkInputsAux_getElem_kv kCache vCache layerStart 0 layerCount
      #[xCur, cos, sin, mask] (i - 4) (by omega)
    have hEqF' : frame[i]'hi =
        if (i - 4) % 2 = 0 then kCache.getD (layerStart + (i - 4) / 2) #[]
        else vCache.getD (layerStart + (i - 4) / 2) #[] := by
      have h1 : frame[4 + (i - 4)]'(by rw [hFrameSz]; omega) =
          if (i - 4) % 2 = 0 then kCache.getD (layerStart + (i - 4) / 2) #[]
          else vCache.getD (layerStart + (i - 4) / 2) #[] := by
        simpa [Nat.add_zero] using hEqF
      exact (by congr 1; omega : frame[i]'hi = frame[4 + (i - 4)]'(by rw [hFrameSz]; omega)).trans h1
    rw [hEqF']
    have hlLt : layerStart + (i - 4) / 2 < spec.numLayers := by omega
    split
    · simp only [Array.getD, show layerStart + (i - 4) / 2 < kCache.size by omega, ↓reduceDIte]
      exact hkC _ hlLt
    · simp only [Array.getD, show layerStart + (i - 4) / 2 < vCache.size by omega, ↓reduceDIte]
      exact hvC _ hlLt

end Vane.Proofs.Elf.LlmDecodeCore
