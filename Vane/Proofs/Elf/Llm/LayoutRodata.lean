module

public import Vane.Elf.LlmBundle
import all Vane.Elf.LlmServerEmit
public import Vane.Proofs.Elf.Core.Layout
import all Vane.Proofs.Elf.Core.Layout
public section

/-!
# LLM Server ELF `.rodata` Descriptor Mirrors (`Vane.Proofs.Elf.LlmLayoutRodata`)

Byte-encoding lemmas for `progTable`, `bufDesc`, `copyOp`, `stepDesc` and
`chunkDesc` descriptors, plus payload predicates. Submodule of
`Vane.Proofs.Elf.LlmLayout`.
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
-- ============================================================================
-- 1. Public `.rodata` Descriptor Mirrors & Byte-Encoding Lemmas
-- ============================================================================

structure LlmStepRodataInfo where
  progIdx      : Nat
  bufTableOff  : Nat
  bufCount     : Nat
  copyTableOff : Nat
  copyCount    : Nat
  bufs         : List LlmBufDesc
  copies       : List LlmCopyOp

structure LlmChunkRodataInfo where
  stepTableOff    : Nat
  numSteps        : Nat
  outCopyTableOff : Nat
  outCopyCount    : Nat
  xOutBssOff      : Nat
  startIdx        : Nat
  count           : Nat
  steps           : List LlmStepRodataInfo
  outCopies       : List LlmCopyOp


@[expose] def llmProgEntryBytes (p : LlmProgBundleLayout) : List (BitVec 8) :=
  u64BytesLE p.hwxRelOff ++ u64BytesLE p.hwxSize ++
  u64BytesLE p.genRelOff ++ u64BytesLE p.genSize ++
  u64BytesLE p.opRelOff ++ u64BytesLE p.opSize ++
  u64BytesLE p.procRelOff ++ u64BytesLE p.procSize ++
  u64BytesLE p.tpropRelOff ++ u64BytesLE p.tpropSize

@[expose] def llmBufDescBytes (seg1Vaddr : Nat) (b : LlmBufDesc) : List (BitVec 8) :=
  let off := if b.baseKind == LLM_BASE_BSS then seg1Vaddr + b.offset else b.offset
  u64BytesLE b.baseKind ++ u64BytesLE off ++ u64BytesLE b.size

@[expose] def llmCopyOpBytes (seg1Vaddr : Nat) (cp : LlmCopyOp) : List (BitVec 8) :=
  let srcOff := if cp.srcBaseKind == LLM_BASE_BSS then seg1Vaddr + cp.srcOffset else cp.srcOffset
  u64BytesLE (seg1Vaddr + cp.dstBssOff) ++ u64BytesLE cp.srcBaseKind ++
  u64BytesLE srcOff ++ u64BytesLE cp.byteLen

@[expose] def llmStepDescBytes (st : LlmStepRodataInfo) : List (BitVec 8) :=
  u64BytesLE st.progIdx ++ u64BytesLE (SEG0_VADDR + st.bufTableOff) ++
  u64BytesLE st.bufCount ++ u64BytesLE (if st.copyCount == 0 then 0 else SEG0_VADDR + st.copyTableOff) ++
  u64BytesLE st.copyCount ++ u64BytesLE 0

@[expose] def llmChunkDescBytes (seg1Vaddr : Nat) (ch : LlmChunkRodataInfo) : List (BitVec 8) :=
  u64BytesLE (SEG0_VADDR + ch.stepTableOff) ++ u64BytesLE ch.numSteps ++
  u64BytesLE (if ch.outCopyCount == 0 then 0 else SEG0_VADDR + ch.outCopyTableOff) ++
  u64BytesLE ch.outCopyCount ++ u64BytesLE (seg1Vaddr + ch.xOutBssOff) ++
  u64BytesLE ch.startIdx ++ u64BytesLE ch.count ++ u64BytesLE 0

theorem llmProgEntryBytes_length (p : LlmProgBundleLayout) : (llmProgEntryBytes p).length = 80 := by
  simp [llmProgEntryBytes, u64BytesLE]
theorem llmBufDescBytes_length (seg1Vaddr : Nat) (b : LlmBufDesc) : (llmBufDescBytes seg1Vaddr b).length = 24 := by
  simp [llmBufDescBytes, u64BytesLE]
theorem llmCopyOpBytes_length (seg1Vaddr : Nat) (cp : LlmCopyOp) : (llmCopyOpBytes seg1Vaddr cp).length = 32 := by
  simp [llmCopyOpBytes, u64BytesLE]
theorem llmStepDescBytes_length (st : LlmStepRodataInfo) : (llmStepDescBytes st).length = 48 := by
  simp [llmStepDescBytes, u64BytesLE]
theorem llmChunkDescBytes_length (seg1Vaddr : Nat) (ch : LlmChunkRodataInfo) : (llmChunkDescBytes seg1Vaddr ch).length = 64 := by
  simp [llmChunkDescBytes, u64BytesLE]


@[expose] def LlmStepPayloadsAt (bs : List (BitVec 8)) (seg1Vaddr : Nat) (st : LlmStepRodataInfo) : Prop :=
  st.bufCount = st.bufs.length ∧
  st.copyCount = st.copies.length ∧
  (∀ j (hj : j < st.bufs.length),
    BytesAt bs (st.bufTableOff + 24 * j) (llmBufDescBytes seg1Vaddr (st.bufs[j]'hj))) ∧
  (∀ j (hj : j < st.copies.length),
    BytesAt bs (st.copyTableOff + 32 * j) (llmCopyOpBytes seg1Vaddr (st.copies[j]'hj)))

/-- Prefix-preserving predicate for an emitted chunk payload inside Segment 0 bytes. -/
@[expose] def LlmChunkPayloadsAt (bs : List (BitVec 8)) (seg1Vaddr : Nat) (ch : LlmChunkRodataInfo) : Prop :=
  ch.numSteps = ch.steps.length ∧
  ch.outCopyCount = ch.outCopies.length ∧
  (∀ i (hi : i < ch.steps.length), LlmStepPayloadsAt bs seg1Vaddr (ch.steps[i]'hi)) ∧
  (∀ i (hi : i < ch.steps.length),
    BytesAt bs (ch.stepTableOff + 48 * i) (llmStepDescBytes (ch.steps[i]'hi))) ∧
  (∀ j (hj : j < ch.outCopies.length),
    BytesAt bs (ch.outCopyTableOff + 32 * j) (llmCopyOpBytes seg1Vaddr (ch.outCopies[j]'hj)))

theorem LlmStepPayloadsAt.mono {bs suf : List (BitVec 8)} {seg1Vaddr : Nat} {st : LlmStepRodataInfo}
    (h : LlmStepPayloadsAt bs seg1Vaddr st) : LlmStepPayloadsAt (bs ++ suf) seg1Vaddr st :=
  ⟨h.1, h.2.1, fun j hj => (h.2.2.1 j hj).append_left, fun j hj => (h.2.2.2 j hj).append_left⟩

theorem LlmChunkPayloadsAt.mono {bs suf : List (BitVec 8)} {seg1Vaddr : Nat} {ch : LlmChunkRodataInfo}
    (h : LlmChunkPayloadsAt bs seg1Vaddr ch) : LlmChunkPayloadsAt (bs ++ suf) seg1Vaddr ch :=
  ⟨h.1, h.2.1, fun i hi => (h.2.2.1 i hi).mono,
   fun i hi => (h.2.2.2.1 i hi).append_left, fun j hj => (h.2.2.2.2 j hj).append_left⟩


end Vane.Proofs.Elf.LlmLayout
