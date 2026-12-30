module


import all Vane.Proofs.Elf.Llm.StepRules
import all Vane.Proofs.Elf.Llm.Loader
import Vane.Proofs.Elf.Server.Inv
import all Vane.Elf.LlmBundle
import Vane.Proofs.Elf.Llm.Inv
import Vane.Proofs.Elf.Core.StepRules

import Vane.Proofs.Elf.Llm.ExecBridgeDesc
public import Vane.Proofs.Elf.Llm.HostPackHelpers
public import Vane.Proofs.Elf.Llm.ExecBridgeStage.Packed

public section

/-! Sub-module of `Vane.Proofs.Elf.LlmExecBridge` (`LlmExecBridgePrecopy`). -/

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
open Vane.Proofs.Elf.Padding
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmInv

-- ============================================================================
-- 4. Concrete AArch64 Loop Proofs (`pcAt 673..747`)
-- ============================================================================

theorem readH16Buffer_write_pair {m : Arm64.Memory} {addr ptr sz : BitVec 64} :
    readH16Buffer ((m.write64 addr ptr).write64 (addr + 8#64) sz) addr = { ptr := ptr, size := sz } := by
  have hDisj : ∀ k < 8, addr + BitVec.ofNat 64 k ≠ addr + 8#64 + BitVec.ofNat 64 0 ∧
      ∀ b < 8, addr + BitVec.ofNat 64 k ≠ addr + 8#64 + BitVec.ofNat 64 b := fun k hk => by
    refine ⟨?_, fun b hb => ?_⟩
    · intro h; have hs := congrArg (fun x => x - addr) h
      simp only [BitVec.add_assoc, BitVec.add_comm addr, BitVec.add_sub_cancel] at hs
      have hn := congrArg BitVec.toNat hs; simp [Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)] at hn; omega
    · intro h
      have h8b : (8#64 : BitVec 64) + BitVec.ofNat 64 b = BitVec.ofNat 64 (8 + b) := by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat]
      rw [BitVec.add_assoc, h8b] at h
      have hs := congrArg (fun x => x - addr) h
      simp only [BitVec.add_comm addr, BitVec.add_sub_cancel] at hs
      have hn := congrArg BitVec.toNat hs
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
        Nat.mod_eq_of_lt (show 8 + b < 2 ^ 64 by omega)] at hn; omega
  unfold readH16Buffer
  have h1 : ((m.write64 addr ptr).write64 (addr + 8#64) sz).read64 addr = ptr := by
    rw [read64_eq_of_read8 (m2 := m.write64 addr ptr) fun k hk =>
      read8_write64_ne _ _ fun b hb => (hDisj k hk).2 b hb]
    exact read64_write64_self _ _ _
  have h2 : ((m.write64 addr ptr).write64 (addr + 8#64) sz).read64 (addr + 8#64) = sz :=
    read64_write64_self _ _ _
  simp [h1, h2]

theorem readH16Buffers_eq_of_read8 {m1 m2 : Arm64.Memory} {base : BitVec 64} {n : Nat}
    (h : ∀ k < 16 * n, m1.read8 (base + BitVec.ofNat 64 k) = m2.read8 (base + BitVec.ofNat 64 k)) :
    readH16Buffers m1 base n = readH16Buffers m2 base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    unfold readH16Buffers
    have h0 : readH16Buffer m1 base = readH16Buffer m2 base := by
      unfold readH16Buffer
      have hr0 : m1.read64 base = m2.read64 base := read64_eq_of_read8 fun j hj => h j (by omega)
      have hr1 : m1.read64 (base + 8#64) = m2.read64 (base + 8#64) :=
        read64_eq_of_read8 fun j hj => by
          rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 j = BitVec.ofNat 64 (8 + j) by
            rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat]]
          exact h (8 + j) (by omega)
      rw [hr0, hr1]
    have hrest : readH16Buffers m1 (base + 16#64) k = readH16Buffers m2 (base + 16#64) k :=
      ih fun j hj => by
        rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_add_ofNat]
        exact h (16 + j) (by omega)
    rw [h0, hrest]

/-- Single iteration of `chunk_precopy_loop` (`pcAt 680 → 680` when `copyRem > 0`). -/
private theorem chunk_precopy_step {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    {tableOff idx rem : Nat} {cp : LlmCopyOp} {wBase : BitVec 64} {kvSlotOff : Nat}
    (hremLt : rem + 1 < 2 ^ 64)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 680)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hCpAt : BytesAt srv.elfBytes (tableOff + 32 * idx) (llmCopyOpBytes P.L.seg1Vaddr cp))
    (hDstFit : cp.dstBssOff + cp.byteLen ≤ P.L.seg1MemSz)
    (hMod8 : cp.byteLen % 8 = 0)
    (hSrcOk : cp.srcBaseKind = LLM_BASE_ZERO ∨
      ((cp.srcBaseKind = LLM_BASE_BSS ∨ cp.srcBaseKind = LLM_BASE_KVSLOT) ∧
       llmLeafBssOff kvSlotOff cp.srcBaseKind cp.srcOffset + cp.byteLen ≤ P.L.seg1MemSz ∧
       BssRangesDisjoint cp.dstBssOff cp.byteLen (llmLeafBssOff kvSlotOff cp.srcBaseKind cp.srcOffset) cp.byteLen))
    (hx3 : s.cpu.readReg64 .x3 = llmRodataAddr (tableOff + 32 * idx))
    (hx4 : s.cpu.readReg64 .x4 = BitVec.ofNat 64 (rem + 1))
    (_hx22 : s.cpu.readReg64 (.gpr 22#5) = wBase)
    (hx26 : s.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L kvSlotOff)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = pcAt 680 →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      (if cp.srcBaseKind == LLM_BASE_ZERO then
        ∀ j < cp.byteLen, s'.cpu.mem.read8 (llmBssAddr P.L (cp.dstBssOff + j)) = 0#8
      else
        s'.cpu.mem.readBytes (llmBssAddr P.L cp.dstBssOff) cp.byteLen =
          s.cpu.mem.readBytes (llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) cp.srcBaseKind cp.srcOffset) cp.byteLen) →
      (∀ a, (∀ j < cp.byteLen, a ≠ llmBssAddr P.L (cp.dstBssOff + j)) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      s'.cpu.readReg64 .x3 = llmRodataAddr (tableOff + 32 * (idx + 1)) →
      s'.cpu.readReg64 .x4 = BitVec.ofNat 64 rem →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 4#5 → r ≠ 5#5 → r ≠ 9#5 → r ≠ 30#5 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s' tr) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hcode := hmem.codeLoaded
  have hneRem : BitVec.ofNat 64 (rem + 1) ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hremLt] at this; simp at this
  have hRd := llmCopyOp_read64s hmem hCpAt
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hLenLt64 : cp.byteLen < 2 ^ 64 := by omega
  have hLen8 : 8 * (cp.byteLen / 8) = cp.byteLen := by omega
  -- Finish continuation from `pcAt 697` (`chunk_precopy_next`) back to `pcAt 680`.
  have hFinish : ∀ s1 : VaneState,
      s1.cpu.status = .Running →
      s1.cpu.pc = pcAt 697 →
      MemFramePreserved s.cpu.mem s1.cpu.mem →
      (if cp.srcBaseKind == LLM_BASE_ZERO then
        ∀ j < cp.byteLen, s1.cpu.mem.read8 (llmBssAddr P.L (cp.dstBssOff + j)) = 0#8
      else
        s1.cpu.mem.readBytes (llmBssAddr P.L cp.dstBssOff) cp.byteLen =
          s.cpu.mem.readBytes (llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) cp.srcBaseKind cp.srcOffset) cp.byteLen) →
      (∀ a, (∀ j < cp.byteLen, a ≠ llmBssAddr P.L (cp.dstBssOff + j)) → s1.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s1.cpu.os = s.cpu.os →
      s1.dev = s.dev →
      s1.cpu.readReg64 .x3 = llmRodataAddr (tableOff + 32 * idx) →
      s1.cpu.readReg64 .x4 = BitVec.ofNat 64 (rem + 1) →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 4#5 → r ≠ 5#5 → r ≠ 9#5 → r ≠ 30#5 →
        s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s1 tr := by
    intro s1 h1r h1pc hf1 hApp1 hOut1 hos1 hdev1 h1x3 h1x4 h1reg
    have h1code := hf1.codeLoaded hcode
    refine ls_addImm 697 .x3 .x3 32#12 false (llmRodataAddr (tableOff + 32 * (idx + 1))) h1r h1pc h1code
      (by simp only [h1x3, Bool.false_eq_true, ↓reduceIte, show BitVec.zeroExtend 64 32#12 = BitVec.ofNat 64 32 from rfl]
          rw [llmRodataAddr_add, show tableOff + 32 * idx + 32 = tableOff + 32 * (idx + 1) by omega]) ?_
    refine ls_subImm 698 .x4 .x4 1#12 false (BitVec.ofNat 64 rem) (by simp [h1r]) rfl h1code
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (4#5 == 31#5) = false by decide,
            show (4#5 == 3#5) = false by decide, Bool.false_eq_true, ↓reduceIte, h1x4,
            show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
          rw [bv64_sub_ofNat (by omega) hremLt]; simp) ?_
    refine ls_b 699 680 0xffffffffffffffb4#64 (by simp [h1r]) rfl h1code ?_
    exact hcont _ (by simp [h1r]) rfl hf1 hApp1 hOut1 hos1 hdev1
      (by simp [readReg64_writeReg64_gpr])
      (by simp [readReg64_writeReg64_gpr])
      (fun r hr0 hr1 hr2 hr3 hr4 hr5 hr9 hr30 => by
        by_cases h31 : r = 31#5
        · subst h31; exact h1reg 31#5 hr0 hr1 hr2 hr3 hr4 hr5 hr9 hr30
        · simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
            beq_false_of_ne hr4, beq_false_of_ne hr3, Bool.false_eq_true, ↓reduceIte]
          exact h1reg r hr0 hr1 hr2 hr3 hr4 hr5 hr9 hr30)
  refine ls_cbz_false 680 .x4 0x50#64 hrun hpc hcode (by rw [hx4]; exact hneRem) ?_
  refine ls_ldr64 681 .x0 .x3 0#64 (llmRodataAddr (tableOff + 32 * idx)) (llmBssAddr P.L cp.dstBssOff)
    (by simp [hrun]) rfl hcode (by simp [hx3]) hRd.1.1 hRd.1.2.1 ?_
  refine ls_ldr64 682 .x5 .x3 8#64 (llmRodataAddr (tableOff + 32 * idx) + 8#64) (BitVec.ofNat 64 cp.srcBaseKind)
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx3]) hRd.2.1.1 hRd.2.1.2.1 ?_
  refine ls_ldr64 683 .x1 .x3 16#64 (llmRodataAddr (tableOff + 32 * idx) + 16#64)
    (BitVec.ofNat 64 (if cp.srcBaseKind == LLM_BASE_BSS then P.L.seg1Vaddr + cp.srcOffset else cp.srcOffset))
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx3]) hRd.2.2.1.1 hRd.2.2.1.2.1 ?_
  refine ls_ldr64 684 .x2 .x3 24#64 (llmRodataAddr (tableOff + 32 * idx) + 24#64) (BitVec.ofNat 64 cp.byteLen)
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx3]) hRd.2.2.2.1 hRd.2.2.2.2.1 ?_
  refine ls_cmpImm 685 .x5 3#12 false (by simp [hrun]) rfl hcode ?_
  rcases hSrcOk with hZero | ⟨hBk, hSrcFit, hDisj⟩
  · -- Case `LLM_BASE_ZERO` (`cp.srcBaseKind = 3`) → `fn_memzero8`
    have hBk3 : BitVec.ofNat 64 cp.srcBaseKind = 3#64 := by rw [hZero]; rfl
    refine ls_bCond_false 686 .NE 0x10#64 (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hBk3]; decide) ?_
    refine ls_movReg 687 .x1 .x2 (BitVec.ofNat 64 cp.byteLen) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr]) ?_
    refine ls_bl 688 527 0xfffffffffffffd7c#64 (by simp [hrun]) rfl hcode ?_
    refine fn_memzero8_spec (cp.byteLen / 8) (dst := llmBssAddr P.L cp.dstBssOff) (retPc := pcAt 689)
      (by omega) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr])
      (by simp [readReg64_writeReg64_gpr, hLen8])
      (by simp [readReg64_writeReg64_gpr])
      (by rw [hLen8]; exact hmem.canWrite_bss hDstFit) ?_
    intro sZ hZr hZpc hfZ hZeroZ hOutZ hosZ hdevZ hregZ
    have hZcode := hfZ.codeLoaded hcode
    refine ls_b 689 697 0x20#64 hZr hZpc hZcode ?_
    refine hFinish _ (by simp [hZr]) rfl hfZ ?_
      (fun a ha => hOutZ a fun j hj => by rw [llmBssAddr_add]; exact ha j (by omega))
      hosZ hdevZ
      (by simp only [setPC_readReg64, hregZ 3#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hx3])
      (by simp only [setPC_readReg64, hregZ 4#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hx4])
      (fun r hr0 hr1 hr2 hr3 hr4 hr5 hr9 hr30 => by
        simp only [setPC_readReg64, hregZ r hr0 hr1]
        by_cases h31 : r = 31#5
        · subst h31; rfl
        · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne hr0, beq_false_of_ne hr1,
            beq_false_of_ne hr2, beq_false_of_ne hr5, beq_false_of_ne hr30])
    simp only [hZero, beq_self_eq_true, ↓reduceIte]
    intro j hj; rw [← llmBssAddr_add]; exact hZeroZ j (by omega)
  · -- Case `LLM_BASE_BSS` (`0`) or `LLM_BASE_KVSLOT` (`2`) → `fn_memcpy8`
    have hCallMemcpy : ∀ sP : VaneState,
        sP.cpu.status = .Running → sP.cpu.pc = pcAt 696 →
        sP.cpu.mem = s.cpu.mem → sP.cpu.os = s.cpu.os → sP.dev = s.dev →
        sP.cpu.readReg64 .x0 = llmBssAddr P.L cp.dstBssOff →
        sP.cpu.readReg64 .x1 = llmBssAddr P.L (llmLeafBssOff kvSlotOff cp.srcBaseKind cp.srcOffset) →
        sP.cpu.readReg64 .x2 = BitVec.ofNat 64 cp.byteLen →
        sP.cpu.readReg64 .x3 = llmRodataAddr (tableOff + 32 * idx) →
        sP.cpu.readReg64 .x4 = BitVec.ofNat 64 (rem + 1) →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 4#5 → r ≠ 5#5 → r ≠ 9#5 → r ≠ 30#5 →
          sP.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace .h17 done sP tr := by
      intro sP hPr hPpc hPmem hPos hPdev hPx0 hPx1 hPx2 hPx3 hPx4 hPreg
      have hBaseEq : llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) cp.srcBaseKind cp.srcOffset =
          llmBssAddr P.L (llmLeafBssOff kvSlotOff cp.srcBaseKind cp.srcOffset) := by
        rcases hBk with h0 | h2
        · rw [h0]; simp [llmBaseAddr_bss, llmLeafBssOff]
        · rw [h2, llmBaseAddr_kv]; simp [llmLeafBssOff, LLM_BASE_KVSLOT, LLM_BASE_BSS]
      have hNeZ : (cp.srcBaseKind == LLM_BASE_ZERO) = false := by
        rcases hBk with h0 | h2
        · rw [h0]; rfl
        · rw [h2]; rfl
      refine ls_bl 696 533 0xfffffffffffffd74#64 hPr hPpc (hPmem ▸ hcode) ?_
      refine fn_memcpy8_spec (cp.byteLen / 8)
        (dst := llmBssAddr P.L cp.dstBssOff)
        (src := llmBssAddr P.L (llmLeafBssOff kvSlotOff cp.srcBaseKind cp.srcOffset))
        (retPc := pcAt 697) (by omega)
        (fun i hi j hj => by
          rw [llmBssAddr_add, llmBssAddr_add]
          exact llmBss_addr_ne_of_disj P.L hDstFit hSrcFit hDisj (by omega) (by omega))
        (by simp [hPr]) rfl (hPmem ▸ hcode)
        (by simp [readReg64_writeReg64_gpr, hPx0])
        (by simp [readReg64_writeReg64_gpr, hPx1])
        (by simp [readReg64_writeReg64_gpr, hPx2, hLen8])
        (by simp [readReg64_writeReg64_gpr])
        (by simp only [setPC_mem, writeReg64_mem]; rw [hPmem, hLen8]; exact hmem.canWrite_bss hDstFit)
        (by simp only [setPC_mem, writeReg64_mem]; rw [hPmem, hLen8]; exact hmem.canRead_bss hSrcFit) ?_
      intro sC hCr hCpc hfC hCopyC hOutC hosC hdevC hregC
      refine hFinish sC hCr hCpc (hPmem ▸ hfC) ?_
        (fun a ha => (hOutC a fun j hj => by rw [llmBssAddr_add]; exact ha j (by omega)).trans (by simp only [setPC_mem, writeReg64_mem]; rw [hPmem]))
        (hosC.trans hPos) (hdevC.trans hPdev)
        (by rw [hregC 3#5 (by decide) (by decide) (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hPx3])
        (by rw [hregC 4#5 (by decide) (by decide) (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hPx4])
        (fun r hr0 hr1 hr2 hr3 hr4 hr5 hr9 hr30 => by
          rw [hregC r hr0 hr1 hr2 hr9]
          by_cases h31 : r = 31#5
          · subst h31; exact hPreg 31#5 hr0 hr1 hr2 hr3 hr4 hr5 hr9 hr30
          · simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
              beq_false_of_ne hr30, Bool.false_eq_true, ↓reduceIte]
            exact hPreg r hr0 hr1 hr2 hr3 hr4 hr5 hr9 hr30)
      simp only [hNeZ, Bool.false_eq_true, ↓reduceIte, hBaseEq]
      apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
      intro j hj1 _
      have hj : j < cp.byteLen := by rw [readBytes_len] at hj1; exact hj1
      rw [readBytes_getElem _ _ _ j hj, readBytes_getElem _ _ _ j hj]
      exact (hCopyC j (by omega)).trans (by simp only [setPC_mem, writeReg64_mem]; rw [hPmem])
    rcases hBk with h0 | h2
    · have hBk0 : BitVec.ofNat 64 cp.srcBaseKind = 0#64 := by rw [h0]; rfl
      refine ls_bCond_true 686 690 .NE 0x10#64 (by simp [hrun]) rfl hcode
        (by simp [readReg64_writeReg64_gpr, hBk0]; decide) ?_
      refine ls_cbz_true 690 696 .x5 0x18#64 (by simp [hrun]) rfl hcode
        (by simp [readReg64_writeReg64_gpr, hBk0]) ?_
      exact hCallMemcpy _ (by simp [hrun]) rfl rfl rfl rfl
        (by simp [readReg64_writeReg64_gpr])
        (by simp [readReg64_writeReg64_gpr, h0, llmLeafBssOff, llmBssAddr])
        (by simp [readReg64_writeReg64_gpr])
        (by simp [readReg64_writeReg64_gpr, hx3])
        (by simp [readReg64_writeReg64_gpr, hx4])
        (fun r hr0 hr1 hr2 hr3 hr4 hr5 hr9 hr30 => by
          by_cases h31 : r = 31#5
          · subst h31; rfl
          · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne hr0, beq_false_of_ne hr1,
              beq_false_of_ne hr2, beq_false_of_ne hr5])
    · have hBk2 : BitVec.ofNat 64 cp.srcBaseKind = 2#64 := by rw [h2]; rfl
      refine ls_bCond_true 686 690 .NE 0x10#64 (by simp [hrun]) rfl hcode
        (by simp [readReg64_writeReg64_gpr, hBk2]; decide) ?_
      refine ls_cbz_false 690 .x5 0x18#64 (by simp [hrun]) rfl hcode
        (by simp [readReg64_writeReg64_gpr, hBk2]) ?_
      refine ls_cmpImm 691 .x5 1#12 false (by simp [hrun]) rfl hcode ?_
      refine ls_bCond_true 692 695 .NE 0xc#64 (by simp [hrun]) rfl hcode
        (by simp [readReg64_writeReg64_gpr, hBk2]; decide) ?_
      refine ls_addRegLsl 695 .x1 .x1 (.gpr 26#5) 0
        (llmBssAddr P.L (kvSlotOff + cp.srcOffset)) (by simp [hrun]) rfl hcode
        (by simp only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr,
              show (1#5 == 31#5) = false by decide, show (1#5 == 2#5) = false by decide,
              show (26#5 == 31#5) = false by decide, show (26#5 == 2#5) = false by decide,
              show (26#5 == 1#5) = false by decide, show (26#5 == 5#5) = false by decide,
              show (26#5 == 0#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
              hx26, h2, show (LLM_BASE_KVSLOT == LLM_BASE_BSS) = false from rfl]
            rw [BitVec.shiftLeft_zero, BitVec.add_comm, llmBssAddr_add]) ?_
      exact hCallMemcpy _ (by simp [hrun]) rfl rfl rfl rfl
        (by simp [readReg64_writeReg64_gpr])
        (by simp [readReg64_writeReg64_gpr, h2, llmLeafBssOff, LLM_BASE_KVSLOT, LLM_BASE_BSS])
        (by simp [readReg64_writeReg64_gpr])
        (by simp [readReg64_writeReg64_gpr, hx3])
        (by simp [readReg64_writeReg64_gpr, hx4])
        (fun r hr0 hr1 hr2 hr3 hr4 hr5 hr9 hr30 => by
          by_cases h31 : r = 31#5
          · subst h31; rfl
          · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne hr0, beq_false_of_ne hr1,
              beq_false_of_ne hr2, beq_false_of_ne hr5])

/-- Full `chunk_precopy_loop` (`pcAt 680 → 700`) over a suffix of copy ops with pairwise-disjoint
    destinations disjoint from every source. -/
theorem chunk_precopy_loop_run {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {tableOff : Nat} {allCps : List LlmCopyOp} {wBase : BitVec 64} {kvSlotOff : Nat}
    (hCpsAt : ∀ j (hj : j < allCps.length), BytesAt srv.elfBytes (tableOff + 32 * j) (llmCopyOpBytes P.L.seg1Vaddr (allCps[j]'hj)))
    (hCpsLenLt : allCps.length < 2 ^ 64)
    (hCpsDstFit : ∀ cp ∈ allCps, cp.dstBssOff + cp.byteLen ≤ P.L.seg1MemSz ∧ cp.byteLen % 8 = 0)
    (hCpsSrcOk : ∀ cp ∈ allCps, cp.srcBaseKind = LLM_BASE_ZERO ∨
      ((cp.srcBaseKind = LLM_BASE_BSS ∨ cp.srcBaseKind = LLM_BASE_KVSLOT) ∧
       llmLeafBssOff kvSlotOff cp.srcBaseKind cp.srcOffset + cp.byteLen ≤ P.L.seg1MemSz ∧
       ∀ cp2 ∈ allCps, BssRangesDisjoint cp2.dstBssOff cp2.byteLen (llmLeafBssOff kvSlotOff cp.srcBaseKind cp.srcOffset) cp.byteLen))
    (hCpsPw : allCps.Pairwise (fun a b => BssRangesDisjoint a.dstBssOff a.byteLen b.dstBssOff b.byteLen)) :
    ∀ (rem idx : Nat) (s : VaneState) (tr : List VaneEffect),
      idx + rem = allCps.length →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 680 →
      LlmMemOk P.L ctx s.cpu.mem →
      (rem > 0 → s.cpu.readReg64 .x3 = llmRodataAddr (tableOff + 32 * idx)) →
      s.cpu.readReg64 .x4 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 (.gpr 22#5) = wBase →
      s.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L kvSlotOff →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = pcAt 700 →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        LlmCopiesApplied P.L wBase (llmBssAddr P.L kvSlotOff) s.cpu.mem s'.cpu.mem (allCps.drop idx) →
        (∀ a, (∀ cp ∈ allCps.drop idx, ∀ j < cp.byteLen, a ≠ llmBssAddr P.L (cp.dstBssOff + j)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 4#5 → r ≠ 5#5 → r ≠ 9#5 → r ≠ 30#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace .h17 done s' tr) →
      VaneServerStepReachesTrace .h17 done s tr := by
  intro rem
  induction rem with
  | zero =>
    intro idx s tr hSum hrun hpc hmem _ hx4 _ _ hcont
    refine ls_cbz_true 680 700 .x4 0x50#64 hrun hpc hmem.codeLoaded (by simpa using hx4) ?_
    have hNil : allCps.drop idx = [] := by simp [List.drop_eq_nil_iff]; omega
    exact hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (by rw [hNil]; intro _ h; cases h) (fun _ _ => rfl) rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl)
  | succ rem' ih =>
    intro idx s tr hSum hrun hpc hmem hx3 hx4 hx22 hx26 hcont
    have hidx : idx < allCps.length := by omega
    let cp0 := allCps[idx]'hidx
    have hDrop : allCps.drop idx = cp0 :: allCps.drop (idx + 1) := List.drop_eq_getElem_cons hidx
    have hCp0Mem : cp0 ∈ allCps := List.getElem_mem hidx
    have hFit0 := hCpsDstFit cp0 hCp0Mem
    have hSrc0 : cp0.srcBaseKind = LLM_BASE_ZERO ∨
        ((cp0.srcBaseKind = LLM_BASE_BSS ∨ cp0.srcBaseKind = LLM_BASE_KVSLOT) ∧
         llmLeafBssOff kvSlotOff cp0.srcBaseKind cp0.srcOffset + cp0.byteLen ≤ P.L.seg1MemSz ∧
         BssRangesDisjoint cp0.dstBssOff cp0.byteLen (llmLeafBssOff kvSlotOff cp0.srcBaseKind cp0.srcOffset) cp0.byteLen) := by
      rcases hCpsSrcOk cp0 hCp0Mem with h | ⟨h1, h2, h3⟩
      · exact Or.inl h
      · exact Or.inr ⟨h1, h2, h3 cp0 hCp0Mem⟩
    refine chunk_precopy_step (P := P) (ctx := ctx) (cp := cp0) (by omega) hrun hpc hmem
      (hCpsAt idx hidx) hFit0.1 hFit0.2 hSrc0 (hx3 (by omega)) hx4 hx22 hx26 ?_
    intro s1 h1r h1pc hf1 hApp1 hOut1 hos1 hdev1 h1x3 h1x4 h1reg
    refine ih (idx + 1) s1 tr (by omega) h1r h1pc (llmMemOk_of_frame hmem hf1)
      (fun _ => h1x3) h1x4
      (by rw [h1reg 22#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx22])
      (by rw [h1reg 26#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx26]) ?_
    intro s2 h2r h2pc hf2 hApp2 hOut2 hos2 hdev2 h2reg
    have hDisjTail : ∀ c ∈ allCps.drop (idx + 1), BssRangesDisjoint cp0.dstBssOff cp0.byteLen c.dstBssOff c.byteLen := by
      have hPwD : (allCps.drop idx).Pairwise (fun a b => BssRangesDisjoint a.dstBssOff a.byteLen b.dstBssOff b.byteLen) :=
        List.Pairwise.drop hCpsPw
      rw [hDrop, List.pairwise_cons] at hPwD
      exact hPwD.1
    refine hcont s2 h2r h2pc (hf1.trans hf2) ?_ ?_ (hos2.trans hos1) (hdev2.trans hdev1)
      (fun r hr0 hr1 hr2 hr3 hr4 hr5 hr9 hr30 =>
        (h2reg r hr0 hr1 hr2 hr3 hr4 hr5 hr9 hr30).trans (h1reg r hr0 hr1 hr2 hr3 hr4 hr5 hr9 hr30))
    · intro c hc
      rw [hDrop] at hc
      rcases List.mem_cons.mp hc with rfl | hcRest
      · have hPres0 : ∀ j < cp0.byteLen, s2.cpu.mem.read8 (llmBssAddr P.L (cp0.dstBssOff + j)) =
            s1.cpu.mem.read8 (llmBssAddr P.L (cp0.dstBssOff + j)) := fun j hj =>
          hOut2 _ fun c' hc' k hk => by
            have hc'Fit := (hCpsDstFit c' (List.mem_of_mem_drop hc')).1
            exact llmBss_addr_ne_of_disj P.L hFit0.1 hc'Fit (hDisjTail c' hc') hj hk
        by_cases hz : (cp0.srcBaseKind == LLM_BASE_ZERO) = true
        · simp only [hz, ↓reduceIte] at hApp1 ⊢
          intro j hj; rw [hPres0 j hj]; exact hApp1 j hj
        · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hApp1 ⊢
          rw [← hApp1]
          exact readBytes_eq_of_read8_gen fun j hj => by rw [llmBssAddr_add]; exact hPres0 j hj
      · have hAppC := hApp2 c hcRest
        by_cases hz : (c.srcBaseKind == LLM_BASE_ZERO) = true
        · simpa [hz] using hAppC
        · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hAppC ⊢
          rw [hAppC]
          rcases hCpsSrcOk c (List.mem_of_mem_drop hcRest) with hZ | ⟨hBkC, hSrcFitC, hDisjSrcC⟩
          · simp [hZ] at hz
          · have hAddrC : llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) c.srcBaseKind c.srcOffset =
                llmBssAddr P.L (llmLeafBssOff kvSlotOff c.srcBaseKind c.srcOffset) := by
              rcases hBkC with h0 | h2
              · rw [h0]; simp [llmBaseAddr_bss, llmLeafBssOff]
              · rw [h2, llmBaseAddr_kv]; simp [llmLeafBssOff, LLM_BASE_KVSLOT, LLM_BASE_BSS]
            rw [hAddrC]
            exact readBytes_eq_of_read8_gen fun j hj => by
              rw [llmBssAddr_add]
              exact hOut1 _ fun k hk =>
                (llmBss_addr_ne_of_disj P.L hFit0.1 hSrcFitC (hDisjSrcC cp0 hCp0Mem) hk hj).symm
    · intro a ha
      rw [hOut2 a (fun c hc j hj => ha c (by rw [hDrop]; exact List.mem_cons_of_mem _ hc) j hj)]
      exact hOut1 a (fun j hj => ha cp0 (by rw [hDrop]; exact List.mem_cons_self) j hj)

/-- Single iteration of `chunk_buf_loop` (`pcAt 703 → 703` when `bufRem > 0`). -/
private theorem chunk_buf_step {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    {bufTableOff idx rem : Nat} {b : LlmBufDesc} {wBase : BitVec 64} {kvSlotOff : Nat}
    (hremLt : rem + 1 < 2 ^ 64) (hIdx4 : idx < 4)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt 703)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hBufAt : BytesAt srv.elfBytes (bufTableOff + 24 * idx) (llmBufDescBytes P.L.seg1Vaddr b))
    (hBk : b.baseKind = LLM_BASE_BSS ∨ b.baseKind = LLM_BASE_WEIGHTS ∨ b.baseKind = LLM_BASE_KVSLOT)
    (hx10 : s.cpu.readReg64 (.gpr 10#5) = llmRodataAddr (bufTableOff + 24 * idx))
    (hx11 : s.cpu.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (rem + 1))
    (hx12 : s.cpu.readReg64 (.gpr 12#5) = llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx))
    (hx22 : s.cpu.readReg64 (.gpr 22#5) = wBase)
    (hx26 : s.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L kvSlotOff)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = pcAt 703 →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      readH16Buffer s'.cpu.mem (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx)) =
        llmBufDescToH16Buffer P.L wBase (llmBssAddr P.L kvSlotOff) b →
      (∀ a, (∀ k < 16, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx + k)) →
        s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      s'.cpu.readReg64 (.gpr 10#5) = llmRodataAddr (bufTableOff + 24 * (idx + 1)) →
      s'.cpu.readReg64 (.gpr 11#5) = BitVec.ofNat 64 rem →
      s'.cpu.readReg64 (.gpr 12#5) = llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * (idx + 1)) →
      (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s' tr) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hcode := hmem.codeLoaded
  have hneRem : BitVec.ofNat 64 (rem + 1) ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hremLt] at this; simp at this
  have hRd := llmBufDesc_read64s hmem hBufAt
  have hTotLe := llmBss_total_le_seg1MemSz P.L
  have hLALe := P.L.bssBounds.region_le_total .loadArgsBlock
  simp only [LlmBssBounds.regionRange] at hLALe
  have hDst := llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx)
  have hFinish : ∀ sP : VaneState,
      sP.cpu.status = .Running → sP.cpu.pc = pcAt 712 →
      sP.cpu.mem = s.cpu.mem → sP.cpu.os = s.cpu.os → sP.dev = s.dev →
      sP.cpu.readReg64 (.gpr 10#5) = llmRodataAddr (bufTableOff + 24 * idx) →
      sP.cpu.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (rem + 1) →
      sP.cpu.readReg64 (.gpr 12#5) = llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx) →
      sP.cpu.readReg64 (.gpr 14#5) = llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) b.baseKind b.offset →
      (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        sP.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done sP tr := by
    intro sP hPr hPpc hPmem hPos hPdev hPx10 hPx11 hPx12 hPx14 hPreg
    have hcw0 : sP.cpu.mem.canWrite (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx)) 8 = true := by
      rw [hPmem]; exact hmem.canWrite_bss (by omega)
    let ptrVal := llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) b.baseKind b.offset
    refine ls_str64 712 (.gpr 14#5) (.gpr 12#5) 0#64
      (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx))
      ptrVal
      hPr hPpc (hPmem ▸ hcode) (by simp [hPx12]) hPx14 hcw0 ?_
    have hf1 := memFramePreserved_write64 (m := sP.cpu.mem) (addr := llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx))
      ptrVal hcw0
    have hcode1 := hf1.codeLoaded (hPmem ▸ hcode)
    have hRdSz : FrozenRead64 (sP.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx)) ptrVal)
        (llmRodataAddr (bufTableOff + 24 * idx) + 16#64) (BitVec.ofNat 64 b.size) :=
      (hPmem ▸ hRd.2.2).of_frame hf1
    refine ls_ldr64 713 (.gpr 14#5) (.gpr 10#5) 16#64 (llmRodataAddr (bufTableOff + 24 * idx) + 16#64) (BitVec.ofNat 64 b.size)
      (by simp [hPr]) rfl hcode1 (by simp [hPx10]) hRdSz.1 hRdSz.2.1 ?_
    have hcw1 : (sP.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx)) ptrVal).canWrite
        (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx) + 8#64) 8 = true := by
      apply hf1.canWrite; rw [hPmem, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, llmBssAddr_add]
      exact hmem.canWrite_bss (by omega)
    refine ls_str64 714 (.gpr 14#5) (.gpr 12#5) 8#64
      (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx) + 8#64) (BitVec.ofNat 64 b.size)
      (by simp [hPr]) rfl hcode1 (by simp [readReg64_writeReg64_gpr, hPx12])
      (by simp [readReg64_writeReg64_gpr]) hcw1 ?_
    have hf2 := memFramePreserved_write64
      (m := sP.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx)) ptrVal)
      (addr := llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx) + 8#64) (BitVec.ofNat 64 b.size) hcw1
    have hcode2 := hf2.codeLoaded hcode1
    refine ls_addImm 715 (.gpr 10#5) (.gpr 10#5) 24#12 false (llmRodataAddr (bufTableOff + 24 * (idx + 1)))
      (by simp [hPr]) rfl hcode2
      (by simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr,
            show (10#5 == 31#5) = false by decide, show (10#5 == 14#5) = false by decide,
            Bool.false_eq_true, ↓reduceIte, hPx10, show BitVec.zeroExtend 64 24#12 = BitVec.ofNat 64 24 from rfl]
          rw [llmRodataAddr_add, show bufTableOff + 24 * idx + 24 = bufTableOff + 24 * (idx + 1) by omega]) ?_
    refine ls_addImm 716 (.gpr 12#5) (.gpr 12#5) 16#12 false
      (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * (idx + 1))) (by simp [hPr]) rfl hcode2
      (by simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr,
            show (12#5 == 31#5) = false by decide, show (12#5 == 10#5) = false by decide,
            show (12#5 == 14#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hPx12,
            show BitVec.zeroExtend 64 16#12 = BitVec.ofNat 64 16 from rfl]
          rw [llmBssAddr_add, show P.L.bundle.bss.loadArgsOff + 336 + 16 * idx + 16 =
            P.L.bundle.bss.loadArgsOff + 336 + 16 * (idx + 1) by omega]) ?_
    refine ls_subImm 717 (.gpr 11#5) (.gpr 11#5) 1#12 false (BitVec.ofNat 64 rem) (by simp [hPr]) rfl hcode2
      (by simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr,
            show (11#5 == 31#5) = false by decide, show (11#5 == 12#5) = false by decide,
            show (11#5 == 10#5) = false by decide, show (11#5 == 14#5) = false by decide,
            Bool.false_eq_true, ↓reduceIte, hPx11, show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
          rw [bv64_sub_ofNat (by omega) hremLt]; simp) ?_
    refine ls_b 718 703 0xffffffffffffffc4#64 (by simp [hPr]) rfl hcode2 ?_
    exact hcont _ (by simp [hPr]) rfl (hPmem ▸ (hf1.trans hf2))
      readH16Buffer_write_pair
      (fun a ha => by
        simp only [setPC_mem, writeReg64_mem, setMem_mem]
        rw [read8_write64_ne _ _ fun k hk => by
              rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 k = BitVec.ofNat 64 (8 + k) by
                rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat], llmBssAddr_add]
              exact ha (8 + k) (by omega),
            read8_write64_ne _ _ fun k hk => by rw [llmBssAddr_add]; exact ha k (by omega), hPmem])
      hPos hPdev
      (by simp [readReg64_writeReg64_gpr])
      (by simp [readReg64_writeReg64_gpr])
      (by simp [readReg64_writeReg64_gpr])
      (fun r h10 h11 h12 h13 h14 => by
        by_cases h31 : r = 31#5
        · subst h31; exact hPreg 31#5 h10 h11 h12 h13 h14
        · simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
            beq_false_of_ne h11, beq_false_of_ne h12, beq_false_of_ne h10, beq_false_of_ne h14,
            Bool.false_eq_true, ↓reduceIte]
          exact hPreg r h10 h11 h12 h13 h14)
  refine ls_cbz_false 703 (.gpr 11#5) 0x40#64 hrun hpc hcode (by rw [hx11]; exact hneRem) ?_
  refine ls_ldr64 704 (.gpr 13#5) (.gpr 10#5) 0#64 (llmRodataAddr (bufTableOff + 24 * idx)) (BitVec.ofNat 64 b.baseKind)
    (by simp [hrun]) rfl hcode (by simp [hx10]) hRd.1.1 hRd.1.2.1 ?_
  refine ls_ldr64 705 (.gpr 14#5) (.gpr 10#5) 8#64 (llmRodataAddr (bufTableOff + 24 * idx) + 8#64)
    (BitVec.ofNat 64 (if b.baseKind == LLM_BASE_BSS then P.L.seg1Vaddr + b.offset else b.offset))
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx10]) hRd.2.1.1 hRd.2.1.2.1 ?_
  rcases hBk with h0 | h1 | h2
  · have hBk0 : BitVec.ofNat 64 b.baseKind = 0#64 := by rw [h0]; rfl
    refine ls_cbz_true 706 712 (.gpr 13#5) 0x18#64 (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hBk0]) ?_
    exact hFinish _ (by simp [hrun]) rfl rfl rfl rfl
      (by simp [readReg64_writeReg64_gpr, hx10]) (by simp [readReg64_writeReg64_gpr, hx11])
      (by simp [readReg64_writeReg64_gpr, hx12])
      (by simp [readReg64_writeReg64_gpr, h0, llmBaseAddr_bss, llmBssAddr])
      (fun r _ _ _ h13 h14 => by
        by_cases h31 : r = 31#5
        · subst h31; rfl
        · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h13, beq_false_of_ne h14])
  · have hBk1 : BitVec.ofNat 64 b.baseKind = 1#64 := by rw [h1]; rfl
    refine ls_cbz_false 706 (.gpr 13#5) 0x18#64 (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hBk1]) ?_
    refine ls_cmpImm 707 (.gpr 13#5) 1#12 false (by simp [hrun]) rfl hcode ?_
    refine ls_bCond_false 708 .NE 0xc#64 (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hBk1]; decide) ?_
    refine ls_addRegLsl 709 (.gpr 14#5) (.gpr 14#5) (.gpr 22#5) 0 (wBase + BitVec.ofNat 64 b.offset)
      (by simp [hrun]) rfl hcode
      (by simp only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr,
            show (14#5 == 31#5) = false by decide, show (22#5 == 31#5) = false by decide,
            show (22#5 == 14#5) = false by decide, show (22#5 == 13#5) = false by decide,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx22, h1,
            show (LLM_BASE_WEIGHTS == LLM_BASE_BSS) = false from rfl]
          rw [BitVec.shiftLeft_zero, BitVec.add_comm]) ?_
    refine ls_b 710 712 0x8#64 (by simp [hrun]) rfl hcode ?_
    exact hFinish _ (by simp [hrun]) rfl rfl rfl rfl
      (by simp [readReg64_writeReg64_gpr, hx10]) (by simp [readReg64_writeReg64_gpr, hx11])
      (by simp [readReg64_writeReg64_gpr, hx12])
      (by simp [readReg64_writeReg64_gpr, h1, llmBaseAddr_weights])
      (fun r _ _ _ h13 h14 => by
        by_cases h31 : r = 31#5
        · subst h31; rfl
        · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h13, beq_false_of_ne h14])
  · have hBk2 : BitVec.ofNat 64 b.baseKind = 2#64 := by rw [h2]; rfl
    refine ls_cbz_false 706 (.gpr 13#5) 0x18#64 (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hBk2]) ?_
    refine ls_cmpImm 707 (.gpr 13#5) 1#12 false (by simp [hrun]) rfl hcode ?_
    refine ls_bCond_true 708 711 .NE 0xc#64 (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hBk2]; decide) ?_
    refine ls_addRegLsl 711 (.gpr 14#5) (.gpr 14#5) (.gpr 26#5) 0 (llmBssAddr P.L (kvSlotOff + b.offset))
      (by simp [hrun]) rfl hcode
      (by simp only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr,
            show (14#5 == 31#5) = false by decide, show (26#5 == 31#5) = false by decide,
            show (26#5 == 14#5) = false by decide, show (26#5 == 13#5) = false by decide,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx26, h2,
            show (LLM_BASE_KVSLOT == LLM_BASE_BSS) = false from rfl]
          rw [BitVec.shiftLeft_zero, BitVec.add_comm, llmBssAddr_add]) ?_
    exact hFinish _ (by simp [hrun]) rfl rfl rfl rfl
      (by simp [readReg64_writeReg64_gpr, hx10]) (by simp [readReg64_writeReg64_gpr, hx11])
      (by simp [readReg64_writeReg64_gpr, hx12])
      (by simp [readReg64_writeReg64_gpr, h2, llmBaseAddr_kv])
      (fun r _ _ _ h13 h14 => by
        by_cases h31 : r = 31#5
        · subst h31; rfl
        · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h13, beq_false_of_ne h14])

/-- Full `chunk_buf_loop` (`pcAt 703 → 719`) writing `H16Buffer[bufs.length]` into `loadArgs + 336`. -/
theorem chunk_buf_loop_run {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {bufTableOff : Nat} {bufs : List LlmBufDesc} {wBase : BitVec 64} {kvSlotOff : Nat}
    (hBufsLe4 : bufs.length ≤ 4)
    (hBufsAt : ∀ j (hj : j < bufs.length), BytesAt srv.elfBytes (bufTableOff + 24 * j) (llmBufDescBytes P.L.seg1Vaddr (bufs[j]'hj)))
    (hBufsBk : ∀ b ∈ bufs, b.baseKind = LLM_BASE_BSS ∨ b.baseKind = LLM_BASE_WEIGHTS ∨ b.baseKind = LLM_BASE_KVSLOT) :
    ∀ (rem idx : Nat) (s : VaneState) (tr : List VaneEffect),
      idx + rem = bufs.length →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 703 →
      LlmMemOk P.L ctx s.cpu.mem →
      s.cpu.readReg64 (.gpr 10#5) = llmRodataAddr (bufTableOff + 24 * idx) →
      s.cpu.readReg64 (.gpr 11#5) = BitVec.ofNat 64 rem →
      s.cpu.readReg64 (.gpr 12#5) = llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx) →
      s.cpu.readReg64 (.gpr 22#5) = wBase →
      s.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L kvSlotOff →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = pcAt 719 →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        readH16Buffers s'.cpu.mem (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx)) rem =
          (bufs.drop idx).map (llmBufDescToH16Buffer P.L wBase (llmBssAddr P.L kvSlotOff)) →
        (∀ a, (∀ k < 16 * rem, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx + k)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace .h17 done s' tr) →
      VaneServerStepReachesTrace .h17 done s tr := by
  intro rem
  induction rem with
  | zero =>
    intro idx s tr hSum hrun hpc hmem _ hx11 _ _ _ hcont
    refine ls_cbz_true 703 719 (.gpr 11#5) 0x40#64 hrun hpc hmem.codeLoaded (by simpa using hx11) ?_
    have hNil : bufs.drop idx = [] := by simp [List.drop_eq_nil_iff]; omega
    exact hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (by rw [hNil]; rfl) (fun _ _ => rfl) rfl rfl (fun _ _ _ _ _ _ => rfl)
  | succ rem' ih =>
    intro idx s tr hSum hrun hpc hmem hx10 hx11 hx12 hx22 hx26 hcont
    have hidx : idx < bufs.length := by omega
    let b0 := bufs[idx]'hidx
    refine chunk_buf_step (P := P) (ctx := ctx) (b := b0) (by omega) (by omega) hrun hpc hmem
      (hBufsAt idx hidx) (hBufsBk b0 (List.getElem_mem hidx)) hx10 hx11 hx12 hx22 hx26 ?_
    intro s1 h1r h1pc hf1 hRd0 hOut1 hos1 hdev1 h1x10 h1x11 h1x12 h1reg
    refine ih (idx + 1) s1 tr (by omega) h1r h1pc (llmMemOk_of_frame hmem hf1)
      h1x10 h1x11 h1x12
      (by rw [h1reg 22#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx22])
      (by rw [h1reg 26#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx26]) ?_
    intro s2 h2r h2pc hf2 hRdRest hOut2 hos2 hdev2 h2reg
    have hTotLe := llmBss_total_le_seg1MemSz P.L
    have hLALe := P.L.bssBounds.region_le_total .loadArgsBlock
    simp only [LlmBssBounds.regionRange] at hLALe
    refine hcont s2 h2r h2pc (hf1.trans hf2) ?_ ?_ (hos2.trans hos1) (hdev2.trans hdev1)
      (fun r h10 h11 h12 h13 h14 => (h2reg r h10 h11 h12 h13 h14).trans (h1reg r h10 h11 h12 h13 h14))
    · rw [List.drop_eq_getElem_cons hidx, List.map_cons]
      unfold readH16Buffers
      have hHead : readH16Buffer s2.cpu.mem (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx)) =
          llmBufDescToH16Buffer P.L wBase (llmBssAddr P.L kvSlotOff) b0 := by
        rw [← hRd0]
        unfold readH16Buffer
        have ha : ∀ k < 16, s2.cpu.mem.read8 (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx + k)) =
            s1.cpu.mem.read8 (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx + k)) := fun k hk =>
          hOut2 _ fun j hj => llmBss_addr_ne_of_disj P.L (a := P.L.bundle.bss.loadArgsOff + 336 + 16 * idx) (alen := 16)
            (b := P.L.bundle.bss.loadArgsOff + 336 + 16 * (idx + 1)) (blen := 16 * rem')
            (by omega) (by omega) (Or.inl (by omega)) hk hj
        have h0 := read64_eq_of_read8 (m1 := s2.cpu.mem) (m2 := s1.cpu.mem)
          (addr := llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx)) fun k hk => by
            rw [llmBssAddr_add]; exact ha k (by omega)
        have h1 := read64_eq_of_read8 (m1 := s2.cpu.mem) (m2 := s1.cpu.mem)
          (addr := llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx) + 8#64) fun k hk => by
            rw [BitVec.add_assoc, show (8#64 : BitVec 64) + BitVec.ofNat 64 k = BitVec.ofNat 64 (8 + k) by
              rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat], llmBssAddr_add]
            exact ha (8 + k) (by omega)
        rw [h0, h1]
      have hTailAddr : llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * idx) + 16#64 =
          llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336 + 16 * (idx + 1)) := by
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, llmBssAddr_add]
        congr 1
      rw [hHead, hTailAddr, hRdRest]
    · intro a ha
      rw [hOut2 a (fun k hk => by
        rw [show P.L.bundle.bss.loadArgsOff + 336 + 16 * (idx + 1) + k =
          P.L.bundle.bss.loadArgsOff + 336 + 16 * idx + (16 + k) by omega]
        exact ha (16 + k) (by omega))]
      exact hOut1 a (fun k hk => ha k (by omega))

private theorem read64_split_u32 (m' : Arm64.Memory) (a : BitVec 64) (v : Nat) (hv : v < 2 ^ 32)
    (h64 : m'.read64 a = BitVec.ofNat 64 v) :
    m'.read32 a = BitVec.ofNat 32 v ∧ m'.read32 (a + 4#64) = 0#32 := by
  have hlo : m'.read32 a = (m'.read64 a).truncate 32 := by
    unfold Mem.read32 Mem.read64 BitVec.truncate
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    rw [show a + 0#64 = a by simp]
    by_cases h8 : i < 8
    · simp [h8]
    · by_cases h16 : i < 16
      · simp [h8, show i - 8 < 8 by omega]
      · by_cases h24 : i < 24
        · simp [h8, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega]
        · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega, show i - 8 - 8 - 8 < 8 by omega]
  have hhi : m'.read32 (a + 4#64) = ((m'.read64 a) >>> 32).truncate 32 := by
    unfold Mem.read32 Mem.read64 BitVec.truncate
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
    have ha0 : a + 4#64 + 0#64 = a + 4#64 := by simp
    have ha1 : a + 4#64 + 1#64 = a + 5#64 := by rw [BitVec.add_assoc]; rfl
    have ha2 : a + 4#64 + 2#64 = a + 6#64 := by rw [BitVec.add_assoc]; rfl
    have ha3 : a + 4#64 + 3#64 = a + 7#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha0, ha1, ha2, ha3]
    by_cases h8 : i < 8
    · simp [h8, show ¬(32 + i < 8) by omega, show ¬(32 + i - 8 < 8) by omega,
        show ¬(32 + i - 8 - 8 < 8) by omega, show ¬(32 + i - 8 - 8 - 8 < 8) by omega,
        show 32 + i - 8 - 8 - 8 - 8 = i by omega]
    · by_cases h16 : i < 16
      · simp [h8, show i - 8 < 8 by omega, show ¬(32 + i < 8) by omega, show ¬(32 + i - 8 < 8) by omega,
          show ¬(32 + i - 8 - 8 < 8) by omega, show ¬(32 + i - 8 - 8 - 8 < 8) by omega,
          show ¬(32 + i - 8 - 8 - 8 - 8 < 8) by omega, show 32 + i - 8 - 8 - 8 - 8 - 8 = i - 8 by omega]
      · by_cases h24 : i < 24
        · simp [h8, show ¬(i - 8 < 8) by omega, show i - 8 - 8 < 8 by omega,
            show ¬(32 + i < 8) by omega, show ¬(32 + i - 8 < 8) by omega,
            show ¬(32 + i - 8 - 8 < 8) by omega, show ¬(32 + i - 8 - 8 - 8 < 8) by omega,
            show ¬(32 + i - 8 - 8 - 8 - 8 < 8) by omega, show ¬(32 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
            show 32 + i - 8 - 8 - 8 - 8 - 8 - 8 = i - 8 - 8 by omega]
        · simp [h8, show ¬(i - 8 < 8) by omega, show ¬(i - 8 - 8 < 8) by omega,
            show i - 8 - 8 - 8 < 8 by omega,
            show ¬(32 + i < 8) by omega, show ¬(32 + i - 8 < 8) by omega,
            show ¬(32 + i - 8 - 8 < 8) by omega, show ¬(32 + i - 8 - 8 - 8 < 8) by omega,
            show ¬(32 + i - 8 - 8 - 8 - 8 < 8) by omega, show ¬(32 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
            show ¬(32 + i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega,
            show 32 + i - 8 - 8 - 8 - 8 - 8 - 8 - 8 = i - 8 - 8 - 8 by omega]
  rw [hlo, hhi, h64]
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, Nat.mod_eq_of_lt hv]
  · apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (show v < 2 ^ 64 by omega), Nat.div_eq_of_lt hv]

/-- Phase 1 of `chunk_prep_exec_args`: write `H16ExecArgs` (`buffersPtr`, `count`, `flags = 0`)
    at `loadArgs + 320` (`pcAt 719 → 723`). -/
private theorem chunk_prep_exec_mem {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    {stepAddr : BitVec 64} {bufCount : Nat}
    (hBufLe4 : bufCount ≤ 4)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt 719)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hRdCnt : FrozenRead64 s.cpu.mem (stepAddr + 16#64) (BitVec.ofNat 64 bufCount))
    (hx7 : s.cpu.readReg64 .x7 = stepAddr)
    (hx23 : s.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff)
    (hcont : ∀ s1,
      s1.cpu.status = .Running →
      s1.cpu.pc = pcAt 723 →
      MemFramePreserved s.cpu.mem s1.cpu.mem →
      (readH16ExecArgs s1.cpu.mem (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320))).buffersPtr =
        llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336) →
      (readH16ExecArgs s1.cpu.mem (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320))).count = BitVec.ofNat 32 bufCount →
      (readH16ExecArgs s1.cpu.mem (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320))).flags = 0#32 →
      (∀ a, (∀ k < 16, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        s1.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s1.cpu.os = s.cpu.os →
      s1.dev = s.dev →
      (∀ r : BitVec 5, r ≠ 11#5 → r ≠ 12#5 →
        s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s1 tr) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hcode := hmem.codeLoaded
  have hTotLe := llmBss_total_le_seg1MemSz P.L
  have hLALe := P.L.bssBounds.region_le_total .loadArgsBlock
  simp only [LlmBssBounds.regionRange] at hLALe
  have hcw0 : s.cpu.mem.canWrite (llmBssAddr P.L P.L.bundle.bss.loadArgsOff + 320#64) 8 = true := by
    rw [show (320#64 : BitVec 64) = BitVec.ofNat 64 320 from rfl, llmBssAddr_add]; exact hmem.canWrite_bss (by omega)
  refine ls_addImm 719 (.gpr 12#5) (.gpr 23#5) 336#12 false (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336)) hrun hpc hcode
    (by simp only [hx23, Bool.false_eq_true, ↓reduceIte, show BitVec.zeroExtend 64 336#12 = BitVec.ofNat 64 336 from rfl, llmBssAddr_add]) ?_
  refine ls_str64 720 (.gpr 12#5) (.gpr 23#5) 320#64 (llmBssAddr P.L P.L.bundle.bss.loadArgsOff + 320#64)
    (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336)) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hx23]) (by simp [readReg64_writeReg64_gpr]) hcw0 ?_
  have hf1 := memFramePreserved_write64 (m := s.cpu.mem) (addr := llmBssAddr P.L P.L.bundle.bss.loadArgsOff + 320#64)
    (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336)) hcw0
  have hcode1 := hf1.codeLoaded hcode
  have hRdCnt1 := hRdCnt.of_frame hf1
  refine ls_ldr64 721 (.gpr 11#5) .x7 16#64 (stepAddr + 16#64) (BitVec.ofNat 64 bufCount) (by simp [hrun]) rfl
    (by simp only [setPC_mem, writeReg64_mem, setMem_mem]; exact hcode1)
    (by simp [readReg64_writeReg64_gpr, hx7])
    (by simp only [setPC_mem, writeReg64_mem, setMem_mem]; exact hRdCnt1.1)
    (by simp only [setPC_mem, writeReg64_mem, setMem_mem]; exact hRdCnt1.2.1) ?_
  have hcw1 : (s.cpu.mem.write64 (llmBssAddr P.L P.L.bundle.bss.loadArgsOff + 320#64)
      (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336))).canWrite
      (llmBssAddr P.L P.L.bundle.bss.loadArgsOff + 328#64) 8 = true := by
    apply hf1.canWrite; rw [show (328#64 : BitVec 64) = BitVec.ofNat 64 328 from rfl, llmBssAddr_add]
    exact hmem.canWrite_bss (by omega)
  refine ls_str64 722 (.gpr 11#5) (.gpr 23#5) 328#64 (llmBssAddr P.L P.L.bundle.bss.loadArgsOff + 328#64)
    (BitVec.ofNat 64 bufCount) (by simp [hrun]) rfl
    (by simp only [setPC_mem, writeReg64_mem, setMem_mem]; exact hcode1)
    (by simp [readReg64_writeReg64_gpr, hx23]) (by simp [readReg64_writeReg64_gpr])
    (by simp only [setPC_mem, writeReg64_mem, setMem_mem]; exact hcw1) ?_
  have hf2 := memFramePreserved_write64
    (m := s.cpu.mem.write64 (llmBssAddr P.L P.L.bundle.bss.loadArgsOff + 320#64)
      (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336)))
    (addr := llmBssAddr P.L P.L.bundle.bss.loadArgsOff + 328#64) (BitVec.ofNat 64 bufCount) hcw1
  let m2 := (s.cpu.mem.write64 (llmBssAddr P.L P.L.bundle.bss.loadArgsOff + 320#64)
      (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336))).write64
    (llmBssAddr P.L P.L.bundle.bss.loadArgsOff + 328#64) (BitVec.ofNat 64 bufCount)
  have hOut12 : ∀ a, (∀ k < 16, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      m2.read8 a = s.cpu.mem.read8 a := fun a ha => by
    dsimp only [m2]
    rw [read8_write64_ne _ _ fun k hk => by
          rw [show (328#64 : BitVec 64) = BitVec.ofNat 64 328 from rfl, llmBssAddr_add, llmBssAddr_add,
              show P.L.bundle.bss.loadArgsOff + 328 + k = P.L.bundle.bss.loadArgsOff + 320 + (8 + k) by omega]
          exact ha (8 + k) (by omega),
        read8_write64_ne _ _ fun k hk => by
          rw [show (320#64 : BitVec 64) = BitVec.ofNat 64 320 from rfl, llmBssAddr_add, llmBssAddr_add]
          exact ha k (by omega)]
  have hEA := readH16Buffer_write_pair (m := s.cpu.mem)
    (addr := llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320))
    (ptr := llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336)) (sz := BitVec.ofNat 64 bufCount)
  have hAddr320 : llmBssAddr P.L P.L.bundle.bss.loadArgsOff + 320#64 = llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320) := by
    rw [show (320#64 : BitVec 64) = BitVec.ofNat 64 320 from rfl, llmBssAddr_add]
  have hAddr328 : llmBssAddr P.L P.L.bundle.bss.loadArgsOff + 328#64 = llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320) + 8#64 := by
    rw [show (328#64 : BitVec 64) = BitVec.ofNat 64 328 from rfl, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        llmBssAddr_add, llmBssAddr_add]
  have hR64_0 : m2.read64 (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320)) =
      llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336) := by
    dsimp only [m2]; rw [hAddr320, hAddr328]; exact congrArg H16Buffer.ptr hEA
  have hR64_8 : m2.read64 (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320) + 8#64) =
      BitVec.ofNat 64 bufCount := by
    dsimp only [m2]; rw [hAddr320, hAddr328]; exact congrArg H16Buffer.size hEA
  have hS32 := read64_split_u32 m2 (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320) + 8#64) bufCount (by omega) hR64_8
  have h12eq : llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320) + 12#64 =
      llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320) + 8#64 + 4#64 := by rw [BitVec.add_assoc]; rfl
  exact hcont _ (by simp [hrun]) rfl
    (by simp only [setPC_mem, writeReg64_mem, setMem_mem]; exact hf1.trans hf2)
    (by simp only [setPC_mem, writeReg64_mem, setMem_mem]; unfold readH16ExecArgs; exact hR64_0)
    (by simp only [setPC_mem, writeReg64_mem, setMem_mem]; unfold readH16ExecArgs; exact hS32.1)
    (by simp only [setPC_mem, writeReg64_mem, setMem_mem]; unfold readH16ExecArgs; rw [h12eq]; exact hS32.2)
    (fun a ha => by simp only [setPC_mem, writeReg64_mem, setMem_mem]; exact hOut12 a ha) rfl rfl
    (fun r h11 h12 => by
      by_cases h31 : r = 31#5
      · subst h31; rfl
      · simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr,
          beq_false_of_ne h31, beq_false_of_ne h11, beq_false_of_ne h12,
          Bool.false_eq_true, ↓reduceIte])

/-- Phase 2 of `chunk_prep_exec_args`: load `slotFd` and ioctl arguments into `x0, x1, x2, x8`
    without modifying memory (`pcAt 723 → 730`). -/
private theorem chunk_prep_exec_regs {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    {stepAddr : BitVec 64} {progIdx : Nat}
    (hProgLt : progIdx < P.L.bundle.numProgs)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt 723)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hRdProg : FrozenRead64 s.cpu.mem stepAddr (BitVec.ofNat 64 progIdx))
    (hSlotFd : s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * progIdx)) = BitVec.ofNat 64 (5 + progIdx))
    (hx7 : s.cpu.readReg64 .x7 = stepAddr)
    (hx20 : s.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff)
    (hx23 : s.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = pcAt 730 →
      s'.cpu.mem = s.cpu.mem →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      s'.cpu.readReg64 .x0 = BitVec.ofNat 64 (5 + progIdx) →
      (s'.cpu.readReg64 .x1).truncate 32 = IOCTL_ANE_H16_EXEC →
      s'.cpu.readReg64 .x2 = llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320) →
      s'.cpu.readReg64 .x8 = SYS_IOCTL →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 10#5 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s' tr) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hcode := hmem.codeLoaded
  have hTotLe := llmBss_total_le_seg1MemSz P.L
  have hLALe := P.L.bssBounds.region_le_total .loadArgsBlock
  simp only [LlmBssBounds.regionRange] at hLALe
  have hSfLe := llmBss_slotFds_le_loadArgs P.L.bssBounds
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hNPLe := P.L.numProgs_le; have hNPEq := P.L.numProgs_eq; have hMaxP : LLM_MAX_PROGRAM_SLOTS = 1019 := rfl
  refine ls_ldr64 723 (.gpr 10#5) .x7 0#64 stepAddr (BitVec.ofNat 64 progIdx) hrun hpc hcode
    (by simp [hx7]) hRdProg.1 hRdProg.2.1 ?_
  refine ls_addRegLsl 724 (.gpr 10#5) (.gpr 20#5) (.gpr 10#5) 3
    (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * progIdx)) (by simp [hrun]) rfl hcode
    (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          show (20#5 == 31#5) = false by decide, show (20#5 == 10#5) = false by decide,
          show (10#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx20]
        have hsh : (BitVec.ofNat 64 progIdx) <<< 3 = BitVec.ofNat 64 (8 * progIdx) := by
          apply BitVec.eq_of_toNat_eq; simp [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (show progIdx < 2 ^ 64 by omega), Nat.mul_comm]
        rw [hsh, llmBssAddr_add]) ?_
  refine ls_ldr64 725 .x0 (.gpr 10#5) 0#64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * progIdx))
    (BitVec.ofNat 64 (5 + progIdx)) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr])
    (hmem.canRead_bss (by omega)) hSlotFd ?_
  refine ls_movz 726 .x1 0x6448#16 0 0x6448#64 (by simp [hrun]) rfl hcode ?_
  refine ls_movk 727 .x1 0x4010#16 16 (BitVec.ofNat 64 0x40106448) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr]) ?_
  refine ls_addImm 728 .x2 (.gpr 23#5) 320#12 false (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320))
    (by simp [hrun]) rfl hcode
    (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          show (23#5 == 31#5) = false by decide, show (23#5 == 1#5) = false by decide,
          show (23#5 == 0#5) = false by decide, show (23#5 == 10#5) = false by decide,
          Bool.false_eq_true, ↓reduceIte, hx23, show BitVec.zeroExtend 64 320#12 = BitVec.ofNat 64 320 from rfl, llmBssAddr_add]) ?_
  refine ls_movz 729 .x8 29#16 0 SYS_IOCTL (by simp [hrun]) rfl hcode ?_
  exact hcont _ (by simp [hrun]) rfl rfl rfl rfl
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr]; decide)
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr])
    (fun r h0 h1 h2 h8 h10 => by
      by_cases h31 : r = 31#5
      · subst h31; rfl
      · simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
          beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h8,
          beq_false_of_ne h10, Bool.false_eq_true, ↓reduceIte])

/-- Prepare `H16ExecArgs` at `loadArgs + 320` and registers for `IOCTL_ANE_H16_EXEC` (`pcAt 719 → 730`). -/
theorem chunk_prep_exec_args {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    {stepAddr : BitVec 64} {progIdx bufCount : Nat}
    (hProgLt : progIdx < P.L.bundle.numProgs) (hBufLe4 : bufCount ≤ 4)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt 719)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hRdProg : FrozenRead64 s.cpu.mem stepAddr (BitVec.ofNat 64 progIdx))
    (hRdCnt : FrozenRead64 s.cpu.mem (stepAddr + 16#64) (BitVec.ofNat 64 bufCount))
    (hSlotFd : s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * progIdx)) = BitVec.ofNat 64 (5 + progIdx))
    (hx7 : s.cpu.readReg64 .x7 = stepAddr)
    (hx20 : s.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff)
    (hx23 : s.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = pcAt 730 →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      (readH16ExecArgs s'.cpu.mem (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320))).buffersPtr =
        llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336) →
      (readH16ExecArgs s'.cpu.mem (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320))).count = BitVec.ofNat 32 bufCount →
      (readH16ExecArgs s'.cpu.mem (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320))).flags = 0#32 →
      (∀ a, (∀ k < 16, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      s'.cpu.readReg64 .x0 = BitVec.ofNat 64 (5 + progIdx) →
      (s'.cpu.readReg64 .x1).truncate 32 = IOCTL_ANE_H16_EXEC →
      s'.cpu.readReg64 .x2 = llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320) →
      s'.cpu.readReg64 .x8 = SYS_IOCTL →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s' tr) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hTotLe := llmBss_total_le_seg1MemSz P.L
  have hLALe := P.L.bssBounds.region_le_total .loadArgsBlock
  simp only [LlmBssBounds.regionRange] at hLALe
  have hSfLe := llmBss_slotFds_le_loadArgs P.L.bssBounds
  refine chunk_prep_exec_mem (P := P) (ctx := ctx) hBufLe4 hrun hpc hmem hRdCnt hx7 hx23 ?_
  intro s1 h1r h1pc hf1 hPtr1 hCnt1 hFlg1 hOut1 h1os h1dev h1reg
  have hSlotFd1 : s1.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * progIdx)) = BitVec.ofNat 64 (5 + progIdx) := by
    rw [read64_eq_of_read8 (m2 := s.cpu.mem) fun k hk => by
      rw [llmBssAddr_add]
      exact hOut1 _ fun j hj =>
        llmBss_addr_ne_of_disj P.L (a := P.L.bundle.bss.slotFdsOff + 8 * progIdx) (alen := 8)
          (b := P.L.bundle.bss.loadArgsOff + 320) (blen := 16) (by omega) (by omega) (Or.inl (by omega)) hk hj]
    exact hSlotFd
  refine chunk_prep_exec_regs (P := P) (ctx := ctx) hProgLt h1r h1pc
    (llmMemOk_of_frame hmem hf1) (hRdProg.of_frame hf1) hSlotFd1
    (by rw [h1reg 7#5 (by decide) (by decide), hx7])
    (by rw [h1reg 20#5 (by decide) (by decide), hx20])
    (by rw [h1reg 23#5 (by decide) (by decide), hx23]) ?_
  intro s' h'r h'pc h'mem h'os h'dev hx0' hx1' hx2' hx8' h'reg
  exact hcont s' h'r h'pc (h'mem ▸ hf1) (h'mem ▸ hPtr1) (h'mem ▸ hCnt1) (h'mem ▸ hFlg1)
    (fun a ha => by rw [h'mem]; exact hOut1 a ha) (h'os.trans h1os) (h'dev.trans h1dev)
    hx0' hx1' hx2' hx8'
    (fun r h0 h1 h2 h8 h10 h11 h12 => (h'reg r h0 h1 h2 h8 h10).trans (h1reg r h11 h12))

end Vane.Proofs.Elf.LlmExecBridge
