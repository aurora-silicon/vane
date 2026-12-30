module

public import Vane.Proofs.Elf.Llm.Loader
import all Vane.Proofs.Elf.Llm.Loader
import all Vane.Proofs.Elf.Core.Layout
import all Vane.Elf.LlmBundle
import Vane.Proofs.Elf.Llm.Inv
public import Vane.Proofs.Elf.Llm.HostPackHelpers


public section

/-! Sub-module of `Vane.Proofs.Elf.LlmExecBridge` (`LlmExecBridgeDesc`). -/

namespace Vane.Proofs.Elf.LlmExecBridge

open AsmCore
open AsmCore.Process
open Arm64
open Vane.Pe
open Vane.Sections
open Vane.Hwx
open Vane.Ane
open Vane.Verify
open Vane.VerifiedHwx
open Vane.Backend.Partition
open Vane.VerifyChain
open Vane.UnifiedChain
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmInv

-- ============================================================================
-- 3. `.rodata` Descriptor Readout Lemmas (`LlmChunkDesc`, `LlmStepDesc`, `LlmBufDesc`, `LlmCopyOp`)
-- ============================================================================

theorem bytesAt_prefix (a b : List (BitVec 8)) : BytesAt (a ++ b) 0 a :=
  ⟨by simp, fun k hk => by simp [List.getElem_append_left hk]⟩

theorem bytesAt_mid (a b c : List (BitVec 8)) : BytesAt (a ++ b ++ c) a.length b := by
  have h := (bytesAt_prefix b c).append_right (a := a)
  simpa [List.append_assoc] using h

theorem llmChunkDesc_read64s {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {off : Nat} {ch : LlmChunkRodataInfo}
    (h : BytesAt srv.elfBytes off (llmChunkDescBytes L.seg1Vaddr ch)) :
    FrozenRead64 m (llmRodataAddr off) (llmRodataAddr ch.stepTableOff) ∧
    FrozenRead64 m (llmRodataAddr off + 8#64) (BitVec.ofNat 64 ch.numSteps) ∧
    FrozenRead64 m (llmRodataAddr off + 16#64) (if ch.outCopyCount == 0 then 0#64 else llmRodataAddr ch.outCopyTableOff) ∧
    FrozenRead64 m (llmRodataAddr off + 24#64) (BitVec.ofNat 64 ch.outCopyCount) := by
  have hf := fun k v (hsub : BytesAt (llmChunkDescBytes L.seg1Vaddr ch) (8 * k) (u64BytesLE v)) => by
    have h1 := llmRodata_frozenRead64 hmem (h.trans hsub)
    rwa [← llmRodataAddr_add] at h1
  have hlen : ∀ x, (u64BytesLE x).length = 8 := fun _ => rfl
  let w0 := u64BytesLE (SEG0_VADDR + ch.stepTableOff)
  let w1 := u64BytesLE ch.numSteps
  let w2 := u64BytesLE (if ch.outCopyCount == 0 then 0 else SEG0_VADDR + ch.outCopyTableOff)
  let w3 := u64BytesLE ch.outCopyCount
  let tail := u64BytesLE (L.seg1Vaddr + ch.xOutBssOff) ++ u64BytesLE ch.startIdx ++ u64BytesLE ch.count ++ u64BytesLE 0
  have hEq : llmChunkDescBytes L.seg1Vaddr ch = w0 ++ w1 ++ w2 ++ w3 ++ tail := by
    unfold llmChunkDescBytes; simp only [w0, w1, w2, w3, tail, List.append_assoc]
  have h0 : BytesAt (llmChunkDescBytes L.seg1Vaddr ch) 0 w0 := by
    rw [hEq]; simp only [List.append_assoc]; exact bytesAt_prefix _ _
  have h1 : BytesAt (llmChunkDescBytes L.seg1Vaddr ch) 8 w1 := by
    rw [hEq]; simpa [w0, hlen, List.append_assoc] using bytesAt_mid w0 w1 (w2 ++ w3 ++ tail)
  have h2 : BytesAt (llmChunkDescBytes L.seg1Vaddr ch) 16 w2 := by
    rw [hEq]; simpa [w0, w1, hlen, List.append_assoc] using bytesAt_mid (w0 ++ w1) w2 (w3 ++ tail)
  have h3 : BytesAt (llmChunkDescBytes L.seg1Vaddr ch) 24 w3 := by
    rw [hEq]; simpa [w0, w1, w2, hlen, List.append_assoc] using bytesAt_mid (w0 ++ w1 ++ w2) w3 tail
  refine ⟨by simpa [llmRodataAddr] using hf 0 _ h0, by simpa using hf 1 _ h1, ?_, by simpa using hf 3 _ h3⟩
  have h2f := hf 2 _ h2
  by_cases hz : (ch.outCopyCount == 0) = true
  · simpa [hz] using h2f
  · simpa [hz, llmRodataAddr] using h2f

theorem llmStepDesc_read64s {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {off : Nat} {st : LlmStepRodataInfo}
    (h : BytesAt srv.elfBytes off (llmStepDescBytes st)) :
    FrozenRead64 m (llmRodataAddr off) (BitVec.ofNat 64 st.progIdx) ∧
    FrozenRead64 m (llmRodataAddr off + 8#64) (llmRodataAddr st.bufTableOff) ∧
    FrozenRead64 m (llmRodataAddr off + 16#64) (BitVec.ofNat 64 st.bufCount) ∧
    FrozenRead64 m (llmRodataAddr off + 24#64) (if st.copyCount == 0 then 0#64 else llmRodataAddr st.copyTableOff) ∧
    FrozenRead64 m (llmRodataAddr off + 32#64) (BitVec.ofNat 64 st.copyCount) := by
  have hf := fun k v (hsub : BytesAt (llmStepDescBytes st) (8 * k) (u64BytesLE v)) => by
    have h1 := llmRodata_frozenRead64 hmem (h.trans hsub)
    rwa [← llmRodataAddr_add] at h1
  have hlen : ∀ x, (u64BytesLE x).length = 8 := fun _ => rfl
  let w0 := u64BytesLE st.progIdx
  let w1 := u64BytesLE (SEG0_VADDR + st.bufTableOff)
  let w2 := u64BytesLE st.bufCount
  let w3 := u64BytesLE (if st.copyCount == 0 then 0 else SEG0_VADDR + st.copyTableOff)
  let w4 := u64BytesLE st.copyCount
  let w5 := u64BytesLE 0
  have hEq : llmStepDescBytes st = w0 ++ w1 ++ w2 ++ w3 ++ w4 ++ w5 := by
    unfold llmStepDescBytes; simp only [w0, w1, w2, w3, w4, w5, List.append_assoc]
  have h0 : BytesAt (llmStepDescBytes st) 0 w0 := by
    rw [hEq]; simp only [List.append_assoc]; exact bytesAt_prefix _ _
  have h1 : BytesAt (llmStepDescBytes st) 8 w1 := by
    rw [hEq]; simpa [w0, hlen, List.append_assoc] using bytesAt_mid w0 w1 (w2 ++ w3 ++ w4 ++ w5)
  have h2 : BytesAt (llmStepDescBytes st) 16 w2 := by
    rw [hEq]; simpa [w0, w1, hlen, List.append_assoc] using bytesAt_mid (w0 ++ w1) w2 (w3 ++ w4 ++ w5)
  have h3 : BytesAt (llmStepDescBytes st) 24 w3 := by
    rw [hEq]; simpa [w0, w1, w2, hlen, List.append_assoc] using bytesAt_mid (w0 ++ w1 ++ w2) w3 (w4 ++ w5)
  have h4 : BytesAt (llmStepDescBytes st) 32 w4 := by
    rw [hEq]; simpa [w0, w1, w2, w3, hlen, List.append_assoc] using bytesAt_mid (w0 ++ w1 ++ w2 ++ w3) w4 w5
  refine ⟨by simpa using hf 0 _ h0, by simpa [llmRodataAddr] using hf 1 _ h1, by simpa using hf 2 _ h2, ?_, by simpa using hf 4 _ h4⟩
  have h3f := hf 3 _ h3
  by_cases hz : (st.copyCount == 0) = true
  · simpa [hz] using h3f
  · simpa [hz, llmRodataAddr] using h3f

theorem llmBufDesc_read64s {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {off : Nat} {b : LlmBufDesc}
    (h : BytesAt srv.elfBytes off (llmBufDescBytes L.seg1Vaddr b)) :
    FrozenRead64 m (llmRodataAddr off) (BitVec.ofNat 64 b.baseKind) ∧
    FrozenRead64 m (llmRodataAddr off + 8#64)
      (BitVec.ofNat 64 (if b.baseKind == LLM_BASE_BSS then L.seg1Vaddr + b.offset else b.offset)) ∧
    FrozenRead64 m (llmRodataAddr off + 16#64) (BitVec.ofNat 64 b.size) := by
  have hf := fun k v (hsub : BytesAt (llmBufDescBytes L.seg1Vaddr b) (8 * k) (u64BytesLE v)) => by
    have h1 := llmRodata_frozenRead64 hmem (h.trans hsub)
    rwa [← llmRodataAddr_add] at h1
  have hlen : ∀ x, (u64BytesLE x).length = 8 := fun _ => rfl
  let w0 := u64BytesLE b.baseKind
  let w1 := u64BytesLE (if b.baseKind == LLM_BASE_BSS then L.seg1Vaddr + b.offset else b.offset)
  let w2 := u64BytesLE b.size
  have hEq : llmBufDescBytes L.seg1Vaddr b = w0 ++ w1 ++ w2 := by
    unfold llmBufDescBytes; simp only [w0, w1, w2, List.append_assoc]
  have h0 : BytesAt (llmBufDescBytes L.seg1Vaddr b) 0 w0 := by
    rw [hEq]; simp only [List.append_assoc]; exact bytesAt_prefix _ _
  have h1 : BytesAt (llmBufDescBytes L.seg1Vaddr b) 8 w1 := by
    rw [hEq]; simpa [w0, hlen, List.append_assoc] using bytesAt_mid w0 w1 w2
  have h2 : BytesAt (llmBufDescBytes L.seg1Vaddr b) 16 w2 := by
    rw [hEq]; simpa [w0, w1, hlen, List.append_assoc] using bytesAt_mid (w0 ++ w1) w2 []
  exact ⟨by simpa using hf 0 _ h0, by simpa using hf 1 _ h1, by simpa using hf 2 _ h2⟩

theorem llmCopyOp_read64s {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {ctx : LlmLoadedCtx L} {m : Arm64.Memory} (hmem : LlmMemOk L ctx m)
    {off : Nat} {cp : LlmCopyOp}
    (h : BytesAt srv.elfBytes off (llmCopyOpBytes L.seg1Vaddr cp)) :
    FrozenRead64 m (llmRodataAddr off) (llmBssAddr L cp.dstBssOff) ∧
    FrozenRead64 m (llmRodataAddr off + 8#64) (BitVec.ofNat 64 cp.srcBaseKind) ∧
    FrozenRead64 m (llmRodataAddr off + 16#64)
      (BitVec.ofNat 64 (if cp.srcBaseKind == LLM_BASE_BSS then L.seg1Vaddr + cp.srcOffset else cp.srcOffset)) ∧
    FrozenRead64 m (llmRodataAddr off + 24#64) (BitVec.ofNat 64 cp.byteLen) := by
  have hf := fun k v (hsub : BytesAt (llmCopyOpBytes L.seg1Vaddr cp) (8 * k) (u64BytesLE v)) => by
    have h1 := llmRodata_frozenRead64 hmem (h.trans hsub)
    rwa [← llmRodataAddr_add] at h1
  have hlen : ∀ x, (u64BytesLE x).length = 8 := fun _ => rfl
  let w0 := u64BytesLE (L.seg1Vaddr + cp.dstBssOff)
  let w1 := u64BytesLE cp.srcBaseKind
  let w2 := u64BytesLE (if cp.srcBaseKind == LLM_BASE_BSS then L.seg1Vaddr + cp.srcOffset else cp.srcOffset)
  let w3 := u64BytesLE cp.byteLen
  have hEq : llmCopyOpBytes L.seg1Vaddr cp = w0 ++ w1 ++ w2 ++ w3 := by
    unfold llmCopyOpBytes; simp only [w0, w1, w2, w3, List.append_assoc]
  have h0 : BytesAt (llmCopyOpBytes L.seg1Vaddr cp) 0 w0 := by
    rw [hEq]; simp only [List.append_assoc]; exact bytesAt_prefix _ _
  have h1 : BytesAt (llmCopyOpBytes L.seg1Vaddr cp) 8 w1 := by
    rw [hEq]; simpa [w0, hlen, List.append_assoc] using bytesAt_mid w0 w1 (w2 ++ w3)
  have h2 : BytesAt (llmCopyOpBytes L.seg1Vaddr cp) 16 w2 := by
    rw [hEq]; simpa [w0, w1, hlen, List.append_assoc] using bytesAt_mid (w0 ++ w1) w2 w3
  have h3 : BytesAt (llmCopyOpBytes L.seg1Vaddr cp) 24 w3 := by
    rw [hEq]; simpa [w0, w1, w2, hlen, List.append_assoc] using bytesAt_mid (w0 ++ w1 ++ w2) w3 []
  exact ⟨by simpa [llmBssAddr] using hf 0 _ h0, by simpa using hf 1 _ h1, by simpa using hf 2 _ h2, by simpa using hf 3 _ h3⟩

end Vane.Proofs.Elf.LlmExecBridge
