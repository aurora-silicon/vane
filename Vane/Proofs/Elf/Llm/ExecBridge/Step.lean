module


import all Vane.Proofs.Elf.Llm.StepRules
import all Vane.Elf.LlmBundle
import Vane.Proofs.Elf.Server.ExecBridge
import Vane.Proofs.Elf.Server.Syscalls
import Vane.Proofs.Elf.Llm.Inv
import Vane.Proofs.Elf.Server.Inv
import Vane.Proofs.ConcurrentSync.Core
import Vane.Proofs.Elf.ServerStepComb

import Vane.Proofs.Elf.Llm.ExecBridge.Desc
import Vane.Proofs.Elf.Llm.ExecBridge.Precopy
public import Vane.Proofs.Elf.Llm.LeafLoops.Mem
public import Vane.Proofs.Elf.Llm.ExecBridge.Stage.Packed
import Vane.Proofs.Elf.Llm.ExecBridge.Stage

public section

/-! Sub-module of `Vane.Proofs.Elf.LlmExecBridge` (`LlmExecBridgeStep`). -/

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
open Vane.Proofs.Elf.ServerSyscalls
open Vane.Proofs.Elf.ServerExecBridge
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmInv

private theorem stage_bufs_baseKind {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {rawOnnx : ByteArray} {expIn expOut graphInLocs : Array (Nat × Nat × Nat)}
    {dstOffs : List (Nat × Nat)} {xOutBssOff startIdx count : Nat} {rd : LlmChunkRodataInfo}
    {B : LlmChunkBound P.L P.progsLen P.progVh rawOnnx expIn expOut graphInLocs dstOffs xOutBssOff startIdx count rd}
    {kvSlotOff stepIdx : Nat}
    (hs : stepIdx < B.plan.stages.size)
    (hInLocs : LlmGraphInLocsValid P.L kvSlotOff graphInLocs)
    (surfs : List (Bool × Nat)) (ii oc : Nat) (bfs : List LlmBufDesc) (cps : List LlmCopyOp)
    (hm : LlmStageSurfacesMatched B.constRelOff B.plan.constantsBlob.size graphInLocs B.plan.stages
      B.stageOutLocs (B.stagePackLocs.getD stepIdx #[]) P.L.bundle.bss.stageScratchOff stepIdx
      (P.L.bundle.bss.stageScratchOff + (B.stageOutLocs.getD stepIdx (0, 0)).1)
      (B.stageOutLocs.getD stepIdx (0, 0)).2 (B.plan.stages[stepIdx]'hs).inputRefs surfs ii oc bfs cps) :
    ∀ b ∈ bfs, b.baseKind = LLM_BASE_BSS ∨ b.baseKind = LLM_BASE_WEIGHTS ∨ b.baseKind = LLM_BASE_KVSLOT := by
  induction surfs generalizing ii oc bfs cps with
  | nil => rcases hm with ⟨_, _, rfl, _⟩; intro _ hb; cases hb
  | cons sf rest ihs =>
    rcases sf with ⟨isOut, span⟩
    rcases hm with ⟨_, _, hdir⟩
    cases isOut with
    | true =>
      simp only [↓reduceIte] at hdir; rcases hdir with ⟨_, _, rb, rfl, hr⟩
      intro b hb; rcases List.mem_cons.mp hb with rfl | hb'
      · exact Or.inl rfl
      · exact ihs _ _ _ _ hr b hb'
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hdir; rcases hdir with ⟨hIn, hrf⟩
      cases hg : (B.plan.stages[stepIdx]'hs).inputRefs[ii]'hIn with
      | graphInput gi =>
        rw [hg] at hrf; rcases hrf with ⟨bk, off, rb, hLeaf, rfl, hr⟩
        intro b hb; rcases List.mem_cons.mp hb with rfl | hb'
        · rcases (llmLeaf_bounds_and_disj_pack hs hInLocs hLeaf).1 with h0 | h2
          · exact Or.inl h0
          · exact Or.inr (Or.inr h2)
        · exact ihs _ _ _ _ hr b hb'
      | stageOutput ss so =>
        rw [hg] at hrf; rcases hrf with ⟨bk, off, rb, hLeaf, rfl, hr⟩
        intro b hb; rcases List.mem_cons.mp hb with rfl | hb'
        · rcases (llmLeaf_bounds_and_disj_pack hs hInLocs hLeaf).1 with h0 | h2
          · exact Or.inl h0
          · exact Or.inr (Or.inr h2)
        · exact ihs _ _ _ _ hr b hb'
      | staticConst _ _ =>
        rw [hg] at hrf; rcases hrf with ⟨_, _, _, rb, rfl, hr⟩
        intro b hb; rcases List.mem_cons.mp hb with rfl | hb'
        · exact Or.inr (Or.inl rfl)
        · exact ihs _ _ _ _ hr b hb'
      | packed _ _ =>
        rw [hg] at hrf; rcases hrf with ⟨_, _, _, rb, _, _, rfl, _, hr⟩
        intro b hb; rcases List.mem_cons.mp hb with rfl | hb'
        · exact Or.inl rfl
        · exact ihs _ _ _ _ hr b hb'

private theorem chunk_step_precopy_phase {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {rawOnnx : ByteArray} {expIn expOut graphInLocs : Array (Nat × Nat × Nat)}
    {dstOffs : List (Nat × Nat)} {xOutBssOff startIdx count : Nat} {rd : LlmChunkRodataInfo}
    (B : LlmChunkBound P.L P.progsLen P.progVh rawOnnx expIn expOut graphInLocs dstOffs xOutBssOff startIdx count rd)
    {wBase : BitVec 64} {kvSlotOff stepIdx rem' : Nat} {s : VaneState} {tr : List VaneEffect}
    (hs : stepIdx < B.plan.stages.size)
    (hInLocs : LlmGraphInLocsValid P.L kvSlotOff graphInLocs)
    (hStepIdxRd : stepIdx < rd.steps.length)
    (hRemLt64 : rem' + 1 < 2 ^ 64)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 677)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hx7 : s.cpu.readReg64 .x7 = llmRodataAddr (rd.stepTableOff + 48 * stepIdx))
    (hx15 : s.cpu.readReg64 (.gpr 15#5) = BitVec.ofNat 64 (rem' + 1))
    (hx22 : s.cpu.readReg64 (.gpr 22#5) = wBase)
    (hx26 : s.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L kvSlotOff)
    (hcont : ∀ sP,
      sP.cpu.status = .Running →
      sP.cpu.pc = pcAt 700 →
      MemFramePreserved s.cpu.mem sP.cpu.mem →
      LlmCopiesApplied P.L wBase (llmBssAddr P.L kvSlotOff) s.cpu.mem sP.cpu.mem (rd.steps[stepIdx]'hStepIdxRd).copies →
      (∀ a, (∀ c ∈ (rd.steps[stepIdx]'hStepIdxRd).copies, ∀ j < c.byteLen, a ≠ llmBssAddr P.L (c.dstBssOff + j)) →
        sP.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      sP.cpu.os = s.cpu.os →
      sP.dev = s.dev →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 4#5 → r ≠ 5#5 → r ≠ 9#5 → r ≠ 30#5 →
        sP.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done sP tr) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hcode := hmem.codeLoaded
  have hTotLe := llmBss_total_le_seg1MemSz P.L
  have hScrLe := B.hScratchLe
  have hScrKv := llmBss_stageScratch_le_kvBase P.L.bssBounds
  have hKvTot : P.L.bundle.bss.kvBaseOff ≤ P.L.bundle.bss.totalBssUsed := by
    rw [P.L.bssBounds.totalBssUsed_eq]; omega
  have hneRem : BitVec.ofNat 64 (rem' + 1) ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt64] at this; simp at this
  rcases B.hRodata with ⟨_, _, _, _, _, _, _, hRdStepsAt⟩
  let stRd := rd.steps[stepIdx]'hStepIdxRd
  have hStepMatchRd := hRdStepsAt stepIdx (B.hStepsLen.symm ▸ hs)
  have hStepAt := B.hRodataAt.2.2.2.1 stepIdx hStepIdxRd
  have hStepPay := B.hRodataAt.2.2.1 stepIdx hStepIdxRd
  have hStRd64 := llmStepDesc_read64s hmem hStepAt
  have hStRdCps : stRd.copies = (B.execPlan.steps[stepIdx]'(B.hStepsLen.symm ▸ hs)).copies := hStepMatchRd.2.2.2.2
  obtain ⟨hCpProps, hCpPw⟩ := llmStage_copies_props hs hInLocs
  have hCpLenLt64 : stRd.copies.length < 2 ^ 64 := by
    have hcc := hStepPay.2.1
    dsimp only [stRd] at hcc ⊢
    by_cases hne : (rd.steps[stepIdx]'hStepIdxRd).copies.length = 0
    · omega
    · have h0 := (hStepPay.2.2.2 ((rd.steps[stepIdx]'hStepIdxRd).copies.length - 1) (by omega)).1
      have h32 : (llmCopyOpBytes P.L.seg1Vaddr ((rd.steps[stepIdx]'hStepIdxRd).copies[(rd.steps[stepIdx]'hStepIdxRd).copies.length - 1]'(by omega))).length = 32 := rfl
      rw [P.L.elfBytes_eq, baBytes_length, P.L.buf_size, h32] at h0
      have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
      have hSeg1 : P.L.seg1Vaddr ≥ SEG0_VADDR + P.L.seg0Len := by rw [P.L.seg1Vaddr_eq]; exact alignUp_ge _ _
      omega
  refine ls_cbz_false 677 (.gpr 15#5) 0xec#64 hrun hpc hcode (by rw [hx15]; exact hneRem) ?_
  refine ls_ldr64 678 .x3 .x7 24#64 (llmRodataAddr (rd.stepTableOff + 48 * stepIdx) + 24#64)
    (if stRd.copyCount == 0 then 0#64 else llmRodataAddr stRd.copyTableOff)
    (by simp [hrun]) rfl hcode (by simp [hx7]) hStRd64.2.2.2.1.1 hStRd64.2.2.2.1.2.1 ?_
  refine ls_ldr64 679 .x4 .x7 32#64 (llmRodataAddr (rd.stepTableOff + 48 * stepIdx) + 32#64)
    (BitVec.ofNat 64 stRd.copyCount)
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx7]) hStRd64.2.2.2.2.1 hStRd64.2.2.2.2.2.1 ?_
  refine chunk_precopy_loop_run (P := P) (ctx := ctx) (tableOff := stRd.copyTableOff) (allCps := stRd.copies)
    (wBase := wBase) (kvSlotOff := kvSlotOff)
    hStepPay.2.2.2 hCpLenLt64
    (fun cp hcp => by rw [hStRdCps] at hcp; have h := hCpProps cp hcp; exact ⟨by omega, h.2.2.1⟩)
    (fun cp hcp => by
      rw [hStRdCps] at hcp
      rcases (hCpProps cp hcp).2.2.2.2 with hZ | ⟨leaf, hLeaf⟩
      · exact Or.inl hZ
      · have hLb := llmLeaf_bounds_and_disj_pack hs hInLocs hLeaf
        refine Or.inr ⟨hLb.1, hLb.2.1, fun cp2 hcp2 => ?_⟩
        rw [hStRdCps] at hcp2
        have h2 := hCpProps cp2 hcp2
        cases leaf with
        | graphInput gi =>
          rcases hLeaf with ⟨hgi, hEq⟩
          have hv := hInLocs gi hgi; rw [hEq] at hv
          rcases hv with ⟨hBkEq, _, hHi⟩ | ⟨hBkEq, hLo, _⟩
          · exact Or.inr (by unfold llmLeafBssOff; rw [hBkEq]; simp; omega)
          · exact Or.inl (by unfold llmLeafBssOff; rw [hBkEq]; simp [LLM_BASE_KVSLOT, LLM_BASE_BSS]; omega)
        | stageOutput ss so =>
          rcases hLeaf with ⟨_, hss, hsl, hso, hFit, hBkEq, hOffEq, hSzEq⟩
          have hD := h2.2.2.2.1 ss hss
          simp only [List.get_eq_getElem, Array.getElem_toList] at hFit hOffEq hSzEq
          unfold llmLeafBssOff; rw [hBkEq, hOffEq, hSzEq]; simp only [beq_self_eq_true, ↓reduceIte]
          rcases hD with h1 | h2'
          · exact Or.inl (by omega)
          · exact Or.inr (by omega))
    (hStRdCps ▸ hCpPw)
    stRd.copies.length 0 _ tr (by omega)
    (by simp [hrun]) rfl hmem
    (fun hpos => by
      simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (3#5 == 31#5) = false by decide,
        show (3#5 == 4#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      have hnz : (stRd.copyCount == 0) = false := by
        dsimp only [stRd] at hpos ⊢
        rw [hStepPay.2.1]; exact beq_false_of_ne (by omega)
      simp [hnz])
    (by simp [readReg64_writeReg64_gpr, show stRd.copyCount = stRd.copies.length from hStepPay.2.1])
    (by simp [readReg64_writeReg64_gpr, hx22])
    (by simp [readReg64_writeReg64_gpr, hx26]) ?_
  intro sP hPr hPpc hfP hAppP hOutP hosP hdevP hPreg
  refine hcont sP hPr hPpc hfP (by simpa [List.drop_zero] using hAppP)
    (fun a ha => hOutP a (by simpa [List.drop_zero] using ha)) hosP hdevP ?_
  intro r h0 h1 h2 h3 h4 h5 h9 h30
  rw [hPreg r h0 h1 h2 h3 h4 h5 h9 h30]
  by_cases h31 : r = 31#5
  · subst h31; simp [CpuState.readReg64]
  · simp only [setPC_readReg64, readReg64_writeReg64_gpr,
      beq_false_of_ne h31, beq_false_of_ne h4, beq_false_of_ne h3, Bool.false_eq_true, ↓reduceIte]

private theorem chunk_step_bufs_prep_phase {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {rawOnnx : ByteArray} {expIn expOut graphInLocs : Array (Nat × Nat × Nat)}
    {dstOffs : List (Nat × Nat)} {xOutBssOff startIdx count : Nat} {rd : LlmChunkRodataInfo}
    (B : LlmChunkBound P.L P.progsLen P.progVh rawOnnx expIn expOut graphInLocs dstOffs xOutBssOff startIdx count rd)
    {wBase : BitVec 64} {kvSlotOff stepIdx : Nat} {sP : VaneState} {tr : List VaneEffect}
    (hs : stepIdx < B.plan.stages.size)
    (hInLocs : LlmGraphInLocsValid P.L kvSlotOff graphInLocs)
    (hStepIdxRd : stepIdx < rd.steps.length)
    (hPr : sP.cpu.status = .Running)
    (hPpc : sP.cpu.pc = pcAt 700)
    (hPmem : LlmMemOk P.L ctx sP.cpu.mem)
    (hP_slotFd : sP.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * (B.execPlan.steps[stepIdx]'(B.hStepsLen.symm ▸ hs)).progIdx)) =
      BitVec.ofNat 64 (5 + (B.execPlan.steps[stepIdx]'(B.hStepsLen.symm ▸ hs)).progIdx))
    (hP_x7 : sP.cpu.readReg64 .x7 = llmRodataAddr (rd.stepTableOff + 48 * stepIdx))
    (hP_x20 : sP.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff)
    (hP_x22 : sP.cpu.readReg64 (.gpr 22#5) = wBase)
    (hP_x23 : sP.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff)
    (hP_x26 : sP.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L kvSlotOff)
    (hcont : ∀ sE,
      sE.cpu.status = .Running →
      sE.cpu.pc = pcAt 730 →
      MemFramePreserved sP.cpu.mem sE.cpu.mem →
      (readH16ExecArgs sE.cpu.mem (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320))).buffersPtr =
        llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336) →
      (readH16ExecArgs sE.cpu.mem (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320))).count =
        BitVec.ofNat 32 (B.execPlan.steps[stepIdx]'(B.hStepsLen.symm ▸ hs)).bufs.length →
      (readH16ExecArgs sE.cpu.mem (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320))).flags = 0#32 →
      readH16Buffers sE.cpu.mem (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336)) (B.execPlan.steps[stepIdx]'(B.hStepsLen.symm ▸ hs)).bufs.length =
        (B.execPlan.steps[stepIdx]'(B.hStepsLen.symm ▸ hs)).bufs.map (llmBufDescToH16Buffer P.L wBase (llmBssAddr P.L kvSlotOff)) →
      (∀ a, (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        sE.cpu.mem.read8 a = sP.cpu.mem.read8 a) →
      sE.cpu.os = sP.cpu.os →
      sE.dev = sP.dev →
      sE.cpu.readReg64 .x0 = BitVec.ofNat 64 (5 + (B.execPlan.steps[stepIdx]'(B.hStepsLen.symm ▸ hs)).progIdx) →
      (sE.cpu.readReg64 .x1).truncate 32 = IOCTL_ANE_H16_EXEC →
      sE.cpu.readReg64 .x2 = llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320) →
      sE.cpu.readReg64 .x8 = 29#64 →
      (∀ r : BitVec 5, r = 6#5 ∨ r = 7#5 ∨ (15 ≤ r.toNat ∧ r.toNat ≤ 29) →
        sE.cpu.readReg64 (.gpr r) = sP.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done sE tr) :
    VaneServerStepReachesTrace .h17 done sP tr := by
  have hPcode := hPmem.codeLoaded
  have hTotLe := llmBss_total_le_seg1MemSz P.L
  have hLALe := P.L.bssBounds.region_le_total .loadArgsBlock
  simp only [LlmBssBounds.regionRange] at hLALe
  have hSfLe := llmBss_slotFds_le_loadArgs P.L.bssBounds
  have hNPLe := P.L.numProgs_le; have hNpEq := P.L.numProgs_eq; have hMaxP : LLM_MAX_PROGRAM_SLOTS = 1019 := rfl
  rcases B.hRodata with ⟨_, _, _, _, _, _, _, hRdStepsAt⟩
  let stRd := rd.steps[stepIdx]'hStepIdxRd
  let stEp := B.execPlan.steps[stepIdx]'(B.hStepsLen.symm ▸ hs)
  have hStepMatchRd := hRdStepsAt stepIdx (B.hStepsLen.symm ▸ hs)
  have hStepAt := B.hRodataAt.2.2.2.1 stepIdx hStepIdxRd
  have hStepPay := B.hRodataAt.2.2.1 stepIdx hStepIdxRd
  have hStRd64 := llmStepDesc_read64s hPmem hStepAt
  have hProgIdxEq : stEp.progIdx = B.progStartIdx + stepIdx := (B.hStepsMatch stepIdx hs).1
  have hProgLt : stEp.progIdx < P.L.bundle.numProgs := by have := B.hProgEnd; omega
  have hStRdProg : stRd.progIdx = stEp.progIdx := hStepMatchRd.1
  have hStRdBufs : stRd.bufs = stEp.bufs := hStepMatchRd.2.2.1
  have hStMatch := (B.hStepsMatch stepIdx hs).2
  have hStM := B.compiled.hStageMatch stepIdx hs
  have hBufsLen : stEp.bufs.length = (B.compiled.chain.stageHwx[stepIdx]'(B.compiled.hHwxSz.symm ▸ hs)).info.surfaces.size := by
    have h := llmStageSurfs_bufs_length hStMatch
    rw [hStM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h; simpa using h
  have hBufsLe4 : stRd.bufs.length ≤ 4 := by rw [hStRdBufs, hBufsLen]; exact hStM.2.2.1
  have hBufsBk : ∀ b ∈ stRd.bufs, b.baseKind = LLM_BASE_BSS ∨ b.baseKind = LLM_BASE_WEIGHTS ∨ b.baseKind = LLM_BASE_KVSLOT := by
    rw [hStRdBufs]; exact stage_bufs_baseKind hs hInLocs _ 0 0 _ _ hStMatch
  refine ls_ldr64 700 (.gpr 10#5) .x7 8#64 (llmRodataAddr (rd.stepTableOff + 48 * stepIdx) + 8#64)
    (llmRodataAddr stRd.bufTableOff) hPr hPpc hPcode (by simp [hP_x7]) hStRd64.2.1.1 hStRd64.2.1.2.1 ?_
  refine ls_ldr64 701 (.gpr 11#5) .x7 16#64 (llmRodataAddr (rd.stepTableOff + 48 * stepIdx) + 16#64)
    (BitVec.ofNat 64 stRd.bufCount) (by simp [hPr]) rfl hPcode
    (by simp [readReg64_writeReg64_gpr, hP_x7]) hStRd64.2.2.1.1 hStRd64.2.2.1.2.1 ?_
  refine ls_addImm 702 (.gpr 12#5) (.gpr 23#5) 336#12 false
    (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336)) (by simp [hPr]) rfl hPcode
    (by simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (23#5 == 31#5) = false by decide,
          show (23#5 == 11#5) = false by decide, show (23#5 == 10#5) = false by decide,
          Bool.false_eq_true, ↓reduceIte, hP_x23, show BitVec.zeroExtend 64 336#12 = BitVec.ofNat 64 336 from rfl, llmBssAddr_add]) ?_
  refine chunk_buf_loop_run (P := P) (ctx := ctx) (bufTableOff := stRd.bufTableOff) (bufs := stRd.bufs)
    (wBase := wBase) (kvSlotOff := kvSlotOff) hBufsLe4 hStepPay.2.2.1 hBufsBk
    stRd.bufs.length 0 _ tr (by omega)
    (by simp [hPr]) rfl hPmem
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, show stRd.bufCount = stRd.bufs.length from hStepPay.1])
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, hP_x22])
    (by simp [readReg64_writeReg64_gpr, hP_x26]) ?_
  intro sB hBr hBpc hfB hRdBufsB hOutB hosB hdevB hBreg
  have hBmem := llmMemOk_of_frame hPmem hfB
  have hB_x7 : sB.cpu.readReg64 .x7 = llmRodataAddr (rd.stepTableOff + 48 * stepIdx) := by
    rw [hBreg 7#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hP_x7]
  have hB_x20 : sB.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff := by
    rw [hBreg 20#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hP_x20]
  have hB_x23 : sB.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff := by
    rw [hBreg 23#5 (by decide) (by decide) (by decide) (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hP_x23]
  have hB_slotFd : sB.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * stEp.progIdx)) =
      BitVec.ofNat 64 (5 + stEp.progIdx) := by
    rw [read64_eq_of_read8 (m2 := sP.cpu.mem) fun k hk => by
      rw [llmBssAddr_add]
      exact hOutB _ fun j hj =>
        llmBss_addr_ne_of_disj P.L (a := P.L.bundle.bss.slotFdsOff + 8 * stEp.progIdx) (alen := 8)
          (b := P.L.bundle.bss.loadArgsOff + 336) (blen := 16 * stRd.bufs.length)
          (by omega) (by omega) (Or.inl (by omega)) hk hj]
    exact hP_slotFd
  refine chunk_prep_exec_args (P := P) (ctx := ctx) (stepAddr := llmRodataAddr (rd.stepTableOff + 48 * stepIdx))
    (progIdx := stEp.progIdx) (bufCount := stRd.bufs.length)
    hProgLt hBufsLe4 hBr hBpc hBmem
    (by rw [← hStRdProg]; exact hStRd64.1.of_frame hfB)
    (by rw [← hStepPay.1]; exact hStRd64.2.2.1.of_frame hfB)
    hB_slotFd hB_x7 hB_x20 hB_x23 ?_
  intro sE hEr hEpc hfE hE_ptr hE_cnt hE_flg hOutE hosE hdevE hE_x0 hE_x1 hE_x2 hE_x8 hEreg
  have hRdBufsE : readH16Buffers sE.cpu.mem (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336)) stEp.bufs.length =
      stEp.bufs.map (llmBufDescToH16Buffer P.L wBase (llmBssAddr P.L kvSlotOff)) := by
    have hEq := readH16Buffers_eq_of_read8 (m1 := sE.cpu.mem) (m2 := sB.cpu.mem)
      (base := llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 336)) (n := stRd.bufs.length) fun k hk => by
        rw [llmBssAddr_add]
        exact hOutE _ fun j hj =>
          llmBss_addr_ne_of_disj P.L (a := P.L.bundle.bss.loadArgsOff + 336) (alen := 16 * stRd.bufs.length)
            (b := P.L.bundle.bss.loadArgsOff + 320) (blen := 16) (by omega) (by omega) (Or.inr (by omega)) hk hj
    rw [← hStRdBufs, hEq]; simpa using hRdBufsB
  have hOutPE : ∀ a, (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      sE.cpu.mem.read8 a = sP.cpu.mem.read8 a := fun a haLA => by
    rw [hOutE a fun k hk => haLA k (by omega)]
    exact hOutB a fun k hk => by
      rw [show P.L.bundle.bss.loadArgsOff + 336 + 16 * 0 + k = P.L.bundle.bss.loadArgsOff + 320 + (16 + k) by omega]
      exact haLA (16 + k) (by omega)
  refine hcont sE hEr hEpc (hfB.trans hfE) hE_ptr (hStRdBufs ▸ hE_cnt) hE_flg hRdBufsE hOutPE
    (hosE.trans hosB) (hdevE.trans hdevB) hE_x0 hE_x1 hE_x2 hE_x8 ?_
  intro r hr
  have hne : ∀ k, (k ≤ 5 ∨ (8 ≤ k ∧ k ≤ 14) ∨ 30 ≤ k) → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
    subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr
    rcases hr with h6 | h7 | ⟨h1, h2⟩
    · have := congrArg BitVec.toNat h6; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at this; simp at this; omega
    · have := congrArg BitVec.toNat h7; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at this; simp at this; omega
    · omega
  rw [hEreg r (hne 0 (Or.inl (by omega)) (by omega)) (hne 1 (Or.inl (by omega)) (by omega))
      (hne 2 (Or.inl (by omega)) (by omega)) (hne 8 (Or.inr (Or.inl (by omega))) (by omega))
      (hne 10 (Or.inr (Or.inl (by omega))) (by omega)) (hne 11 (Or.inr (Or.inl (by omega))) (by omega))
      (hne 12 (Or.inr (Or.inl (by omega))) (by omega)),
      hBreg r (hne 10 (Or.inr (Or.inl (by omega))) (by omega)) (hne 11 (Or.inr (Or.inl (by omega))) (by omega))
      (hne 12 (Or.inr (Or.inl (by omega))) (by omega)) (hne 13 (Or.inr (Or.inl (by omega))) (by omega))
      (hne 14 (Or.inr (Or.inl (by omega))) (by omega))]
  simp only [setPC_readReg64, readReg64_writeReg64_gpr,
    beq_false_of_ne (hne 10 (Or.inr (Or.inl (by omega))) (by omega)),
    beq_false_of_ne (hne 11 (Or.inr (Or.inl (by omega))) (by omega)),
    beq_false_of_ne (hne 12 (Or.inr (Or.inl (by omega))) (by omega)),
    beq_false_of_ne (hne 31 (Or.inr (Or.inr (by omega))) (by omega)),
    Bool.false_eq_true, ↓reduceIte]

private theorem chunk_step_copies_and_leaf {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {rawOnnx : ByteArray} {expIn expOut graphInLocs : Array (Nat × Nat × Nat)}
    {dstOffs : List (Nat × Nat)} {xOutBssOff startIdx count : Nat} {rd : LlmChunkRodataInfo}
    {B : LlmChunkBound P.L P.progsLen P.progVh rawOnnx expIn expOut graphInLocs dstOffs xOutBssOff startIdx count rd}
    {wBase : BitVec 64} {kvSlotOff stepIdx : Nat} {m0 mP mE : Arm64.Memory}
    (hs : stepIdx < B.plan.stages.size)
    (hInLocs : LlmGraphInLocsValid P.L kvSlotOff graphInLocs)
    (hAppP : LlmCopiesApplied P.L wBase (llmBssAddr P.L kvSlotOff) m0 mP (B.execPlan.steps[stepIdx]'(B.hStepsLen.symm ▸ hs)).copies)
    (hOutP : ∀ a, (∀ c ∈ (B.execPlan.steps[stepIdx]'(B.hStepsLen.symm ▸ hs)).copies, ∀ j < c.byteLen, a ≠ llmBssAddr P.L (c.dstBssOff + j)) →
      mP.read8 a = m0.read8 a)
    (hOutPE : ∀ a, (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) → mE.read8 a = mP.read8 a) :
    LlmCopiesApplied P.L wBase (llmBssAddr P.L kvSlotOff) m0 mE (B.execPlan.steps[stepIdx]'(B.hStepsLen.symm ▸ hs)).copies ∧
    (∀ leaf bk off sz,
      LlmLeafResolved graphInLocs B.plan.stages B.stageOutLocs P.L.bundle.bss.stageScratchOff stepIdx leaf bk off sz →
      mE.readBytes (llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) bk off) sz =
        m0.readBytes (llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) bk off) sz) := by
  have hTotLe := llmBss_total_le_seg1MemSz P.L
  have hScrLe := B.hScratchLe
  have hScrKv := llmBss_stageScratch_le_kvBase P.L.bssBounds
  have hKvTot : P.L.bundle.bss.kvBaseOff ≤ P.L.bundle.bss.totalBssUsed := by
    rw [P.L.bssBounds.totalBssUsed_eq]; omega
  have hLALe := P.L.bssBounds.region_le_total .loadArgsBlock
  simp only [LlmBssBounds.regionRange] at hLALe
  have hLaX := llmBss_loadArgs_lt_xBufA P.L.bssBounds
  have hXScr := llmBss_xBufA_le_stageScratch P.L.bssBounds
  obtain ⟨hCpProps, _⟩ := llmStage_copies_props hs hInLocs
  have hPresOut : ∀ off len, off + len ≤ P.L.seg1MemSz →
      BssRangesDisjoint off len (P.L.bundle.bss.loadArgsOff + 320) 80 →
      ∀ k < len, mE.read8 (llmBssAddr P.L (off + k)) = mP.read8 (llmBssAddr P.L (off + k)) :=
    fun off len hfit hdisj k hk =>
      hOutPE _ fun j hj => llmBss_addr_ne_of_disj P.L hfit (by omega) hdisj hk hj
  constructor
  · intro cp hcp
    have hcP := hCpProps cp hcp
    have hApp1 := hAppP cp hcp
    have hPresCp := hPresOut cp.dstBssOff cp.byteLen (by omega) (Or.inr (by omega))
    by_cases hz : (cp.srcBaseKind == LLM_BASE_ZERO) = true
    · simp only [hz, ↓reduceIte] at hApp1 ⊢
      intro j hj; rw [hPresCp j hj]; exact hApp1 j hj
    · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hApp1 ⊢
      rw [← hApp1]
      exact readBytes_eq_of_read8_gen fun j hj => by rw [llmBssAddr_add]; exact hPresCp j hj
  · intro leaf bk off sz hLeaf
    have hLb := llmLeaf_bounds_and_disj_pack hs hInLocs hLeaf
    have hAddrEq : llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) bk off = llmBssAddr P.L (llmLeafBssOff kvSlotOff bk off) := by
      rcases hLb.1 with rfl | rfl
      · simp [llmBaseAddr_bss, llmLeafBssOff]
      · rw [llmBaseAddr_kv]; simp [llmLeafBssOff, LLM_BASE_KVSLOT, LLM_BASE_BSS]
    rw [hAddrEq]
    apply readBytes_eq_of_read8_gen; intro k hk
    rw [llmBssAddr_add]
    have hDisjLA : BssRangesDisjoint (llmLeafBssOff kvSlotOff bk off) sz (P.L.bundle.bss.loadArgsOff + 320) 80 := by
      cases leaf with
      | graphInput gi =>
        rcases hLeaf with ⟨hgi, hEq⟩; have hv := hInLocs gi hgi; rw [hEq] at hv
        rcases hv with ⟨rfl, hLo, _⟩ | ⟨rfl, hLo, _⟩
        · exact Or.inr (by unfold llmLeafBssOff; simp; omega)
        · exact Or.inr (by unfold llmLeafBssOff; simp [LLM_BASE_KVSLOT, LLM_BASE_BSS]; omega)
      | stageOutput ss so =>
        rcases hLeaf with ⟨_, _, _, _, _, rfl, rfl, rfl⟩
        exact Or.inr (by unfold llmLeafBssOff; simp; omega)
    rw [hPresOut _ _ hLb.2.1 hDisjLA k hk]
    exact hOutP _ fun c hc j hj => by
      have hcP := hCpProps c hc
      have hDisjC : BssRangesDisjoint (llmLeafBssOff kvSlotOff bk off) sz c.dstBssOff c.byteLen := by
        cases leaf with
        | graphInput gi =>
          rcases hLeaf with ⟨hgi, hEq⟩; have hv := hInLocs gi hgi; rw [hEq] at hv
          rcases hv with ⟨rfl, _, hHi⟩ | ⟨rfl, hLo, _⟩
          · exact Or.inl (by unfold llmLeafBssOff; simp; omega)
          · exact Or.inr (by unfold llmLeafBssOff; simp [LLM_BASE_KVSLOT, LLM_BASE_BSS]; omega)
        | stageOutput ss so =>
          rcases hLeaf with ⟨_, hss, _, _, hFit, rfl, rfl, rfl⟩
          have hD := hcP.2.2.2.1 ss hss
          simp only [List.get_eq_getElem, Array.getElem_toList] at hFit ⊢
          unfold llmLeafBssOff; simp only [beq_self_eq_true, ↓reduceIte]
          rcases hD with h1 | h2
          · exact Or.inr (by omega)
          · exact Or.inl (by omega)
      exact llmBss_addr_ne_of_disj P.L hLb.2.1 (by omega) hDisjC hk hj

private theorem chunk_step_inv_advance {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {rawOnnx : ByteArray} {expIn expOut graphInLocs : Array (Nat × Nat × Nat)}
    {dstOffs : List (Nat × Nat)} {xOutBssOff startIdx count : Nat} {rd : LlmChunkRodataInfo}
    {B : LlmChunkBound P.L P.progsLen P.progVh rawOnnx expIn expOut graphInLocs dstOffs xOutBssOff startIdx count rd}
    {wBase : BitVec 64} {kvSlotOff stepIdx : Nat} {frame outSurfs : Array (Surface UInt16)}
    (W : LlmChunkExecWitness B frame outSurfs)
    {m0 mP mE mI : Arm64.Memory}
    (hs : stepIdx < B.plan.stages.size)
    (hInLocs : LlmGraphInLocsValid P.L kvSlotOff graphInLocs)
    (hInv : LlmStageMemInv P B wBase kvSlotOff frame (W.finalStageOuts.extract 0 stepIdx) stepIdx m0)
    (hmI : mI = mE.writeBytes
      (llmBssAddr P.L (P.L.bundle.bss.stageScratchOff + (B.stageOutLocs[stepIdx]'(B.hScratchBounds.outSz.symm ▸ hs)).1))
      (surfaceToBytes (W.stageYHwx ⟨stepIdx, hs⟩)))
    (hOutP : ∀ a, (∀ c ∈ (B.execPlan.steps[stepIdx]'(B.hStepsLen.symm ▸ hs)).copies, ∀ j < c.byteLen, a ≠ llmBssAddr P.L (c.dstBssOff + j)) →
      mP.read8 a = m0.read8 a)
    (hOutPE : ∀ a, (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) → mE.read8 a = mP.read8 a)
    (hOutStep : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ k < B.scratchBytes, a ≠ llmBssAddr P.L (P.L.bundle.bss.stageScratchOff + k)) →
      mI.read8 a = m0.read8 a) :
    LlmStageMemInv P B wBase kvSlotOff frame (W.finalStageOuts.extract 0 (stepIdx + 1)) (stepIdx + 1) mI := by
  have hTotLe := llmBss_total_le_seg1MemSz P.L
  have hScrLe := B.hScratchLe
  have hScrKv := llmBss_stageScratch_le_kvBase P.L.bssBounds
  have hKvTot : P.L.bundle.bss.kvBaseOff ≤ P.L.bundle.bss.totalBssUsed := by
    rw [P.L.bssBounds.totalBssUsed_eq]; omega
  have hLALe := P.L.bssBounds.region_le_total .loadArgsBlock
  simp only [LlmBssBounds.regionRange] at hLALe
  have hLaX := llmBss_loadArgs_lt_xBufA P.L.bssBounds
  have hXScr := llmBss_xBufA_le_stageScratch P.L.bssBounds
  have hWst := W.stageOk ⟨stepIdx, hs⟩
  have hOutBndS := B.hScratchBounds.outMatch stepIdx hs
  let yBytes := surfaceToBytes (W.stageYHwx ⟨stepIdx, hs⟩)
  have hYLen : yBytes.length = (B.stageOutLocs[stepIdx]'(B.hScratchBounds.outSz.symm ▸ hs)).2 := by
    dsimp only [yBytes]; rw [surfaceToBytes_length, hOutBndS.1]; have := hWst.2.2.2.2.2.2.2.2.1; dsimp only at this; omega
  obtain ⟨hCpProps, _⟩ := llmStage_copies_props hs hInLocs
  exact {
    frameSz := hInv.frameSz
    inLocsSz := hInv.inLocsSz
    inputsInMem := fun gi hgi => by
      have hEq := hInv.inputsInMem gi hgi
      have hv := hInLocs gi (hInv.inLocsSz.symm ▸ hgi)
      rcases hLocEq : graphInLocs[gi]'(hInv.inLocsSz.symm ▸ hgi) with ⟨bk, off, sz⟩
      simp only [hLocEq] at hEq hv ⊢
      rcases hv with ⟨hbk, hLo, hHi⟩ | ⟨hbk, hLo, hHi⟩
      · rw [hbk, llmBaseAddr_bss] at hEq ⊢
        rw [← hEq]
        exact readBytes_eq_of_read8_gen fun k hk => by
          rw [llmBssAddr_add]
          exact hOutStep _
            (fun j hj => llmBss_addr_ne_of_disj P.L (by omega) (by omega) (Or.inr (by omega)) hk hj)
            (fun j hj => llmBss_addr_ne_of_disj P.L (by omega) (by omega) (Or.inl (by omega)) hk hj)
      · rw [hbk, llmBaseAddr_kv] at hEq ⊢
        rw [← hEq]
        exact readBytes_eq_of_read8_gen fun k hk => by
          rw [llmBssAddr_add]
          exact hOutStep _
            (fun j hj => llmBss_addr_ne_of_disj P.L (by omega) (by omega) (Or.inr (by omega)) hk hj)
            (fun j hj => llmBss_addr_ne_of_disj P.L (by omega) (by omega) (Or.inr (by omega)) hk hj)
    prevSz := by have := W.outsSz; rw [Array.size_extract]; omega
    prevStages := fun k hk hkS => by
      have hWsz := W.outsSz
      have hkExt : (W.finalStageOuts.extract 0 (stepIdx + 1))[k]'(by rw [Array.size_extract]; omega) =
          W.finalStageOuts[k]'(hWsz.symm ▸ hkS) := by simp [Array.getElem_extract]
      rw [hkExt]
      by_cases hke : k = stepIdx
      · subst hke
        refine ⟨W.stageYHwx ⟨k, hs⟩, hWst.1, ?_, fun oi hoi => ⟨hWst.2.2.2.2.2.1 oi hoi, hWst.2.2.2.2.2.2.2.2.2 oi hoi⟩⟩
        rw [hmI]
        have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
        simpa [yBytes, hYLen] using readBytes_writeBytes_self_gen mE
          (llmBssAddr P.L (P.L.bundle.bss.stageScratchOff + (B.stageOutLocs[k]'(B.hScratchBounds.outSz.symm ▸ hs)).1))
          yBytes (by omega)
      · have hkLt : k < stepIdx := by omega
        rcases hInv.prevStages k hkLt hkS with ⟨yPrev, hUnp, hRdPrev, hCl⟩
        have hkExtPrev : (W.finalStageOuts.extract 0 stepIdx)[k]'(by rw [Array.size_extract]; omega) =
            W.finalStageOuts[k]'(hWsz.symm ▸ hkS) := by simp [Array.getElem_extract]
        rw [hkExtPrev] at hUnp
        refine ⟨yPrev, hUnp, ?_, hCl⟩
        rw [← hRdPrev]
        apply readBytes_eq_of_read8_gen; intro d hd
        simp only [List.get_eq_getElem, Array.getElem_toList] at hd ⊢
        rw [llmBssAddr_add, hmI]
        have hOutK := B.hScratchBounds.outMatch k hkS
        have hDisjOO := B.hScratchBounds.outDisjOut k hkS stepIdx hs hke
        rw [writeBytes_read8_disjoint mE yBytes fun j hj heq => by
          rw [llmBssAddr_add] at heq
          have hj' : j < (B.stageOutLocs[stepIdx]'(B.hScratchBounds.outSz.symm ▸ hs)).2 := hYLen ▸ hj
          exact llmBss_addr_ne_of_disj P.L
            (a := P.L.bundle.bss.stageScratchOff + (B.stageOutLocs[k]'(B.hScratchBounds.outSz.symm ▸ hkS)).1)
            (alen := (B.stageOutLocs[k]'(B.hScratchBounds.outSz.symm ▸ hkS)).2)
            (b := P.L.bundle.bss.stageScratchOff + (B.stageOutLocs[stepIdx]'(B.hScratchBounds.outSz.symm ▸ hs)).1)
            (blen := (B.stageOutLocs[stepIdx]'(B.hScratchBounds.outSz.symm ▸ hs)).2)
            (by omega) (by omega)
            (by rcases hDisjOO with h1 | h2; exact Or.inl (by omega); exact Or.inr (by omega))
            hd hj' heq]
        rw [hOutPE _ fun j hj => llmBss_addr_ne_of_disj P.L (by omega) (by omega) (Or.inr (by omega)) hd hj]
        exact hOutP _ fun cp hcp j hj => by
          have hcP := hCpProps cp hcp
          have hD := hcP.2.2.2.1 k hkS
          exact llmBss_addr_ne_of_disj P.L (by omega) (by omega)
            (by rcases hD with h1 | h2; exact Or.inr h1; exact Or.inl h2) hd hj
  }

private theorem chunk_step_post_exec_phase {done : VaneState → List VaneEffect → Prop}
    {stepTableOff stepIdx rem' : Nat} {sI : VaneState} {tr' : List VaneEffect}
    (hRemLt64 : rem' + 1 < 2 ^ 64)
    (hI_run : sI.cpu.status = .Running)
    (hI_pc : sI.cpu.pc = pcAt 731)
    (hI_code : LlmCodeLoaded sI.cpu.mem)
    (hI_x0 : sI.cpu.readReg64 .x0 = 0#64)
    (hI_x7 : sI.cpu.readReg64 .x7 = llmRodataAddr (stepTableOff + 48 * stepIdx))
    (hI_x15 : sI.cpu.readReg64 (.gpr 15#5) = BitVec.ofNat 64 (rem' + 1))
    (hcont : ∀ sN,
      sN.cpu.status = .Running →
      sN.cpu.pc = pcAt 677 →
      sN.cpu.mem = sI.cpu.mem →
      sN.cpu.os = sI.cpu.os →
      sN.dev = sI.dev →
      sN.cpu.readReg64 .x7 = llmRodataAddr (stepTableOff + 48 * (stepIdx + 1)) →
      sN.cpu.readReg64 (.gpr 15#5) = BitVec.ofNat 64 rem' →
      (∀ r : BitVec 5, r = 6#5 ∨ (16 ≤ r.toNat ∧ r.toNat ≤ 29) →
        sN.cpu.readReg64 (.gpr r) = sI.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done sN tr') :
    VaneServerStepReachesTrace .h17 done sI tr' := by
  refine ls_cmpImm 731 .x0 0#12 false hI_run hI_pc hI_code ?_
  refine ls_bCond_false 732 .LT 0xfffffffffffffc84#64 (by simp [hI_run]) rfl hI_code (by simp [hI_x0]; decide) ?_
  refine ls_addImm 733 .x7 .x7 48#12 false (llmRodataAddr (stepTableOff + 48 * (stepIdx + 1)))
    (by simp [hI_run]) rfl hI_code
    (by simp only [setPC_readReg64, setPState_readReg64, hI_x7,
          Bool.false_eq_true, ↓reduceIte, show BitVec.zeroExtend 64 48#12 = BitVec.ofNat 64 48 from rfl]
        rw [llmRodataAddr_add, show stepTableOff + 48 * stepIdx + 48 = stepTableOff + 48 * (stepIdx + 1) by omega]) ?_
  refine ls_subImm 734 (.gpr 15#5) (.gpr 15#5) 1#12 false (BitVec.ofNat 64 rem') (by simp [hI_run]) rfl hI_code
    (by simp only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr,
          show (15#5 == 31#5) = false by decide, show (15#5 == 7#5) = false by decide,
          Bool.false_eq_true, ↓reduceIte, hI_x15,
          show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
        rw [bv64_sub_ofNat (by omega) hRemLt64]; simp) ?_
  refine ls_b 735 677 0xffffffffffffff18#64 (by simp [hI_run]) rfl hI_code ?_
  apply srv_with_state; intro sN hsN
  refine hcont sN (by rw [hsN]; simp [hI_run]) (by rw [hsN]; rfl)
    (by rw [hsN]; rfl) (by rw [hsN]; rfl) (by rw [hsN])
    (by rw [hsN]; simp [readReg64_writeReg64_gpr])
    (by rw [hsN]; simp [readReg64_writeReg64_gpr]) ?_
  intro r hr
  have hne15 : r ≠ 15#5 := fun heq => by
    subst heq; rcases hr with h | ⟨h1, _⟩
    · exact absurd h (by decide)
    · exact absurd h1 (by decide)
  have hne7 : r ≠ 7#5 := fun heq => by
    subst heq; rcases hr with h | ⟨h1, _⟩
    · exact absurd h (by decide)
    · exact absurd h1 (by decide)
  have hne31 : r ≠ 31#5 := fun heq => by
    subst heq; rcases hr with h | ⟨_, h2⟩
    · exact absurd h (by decide)
    · exact absurd h2 (by decide)
  rw [hsN]
  simp only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr,
    beq_false_of_ne hne31, beq_false_of_ne hne15, beq_false_of_ne hne7, Bool.false_eq_true, ↓reduceIte]

private theorem chunk_step_one_iter {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {rawOnnx : ByteArray} {expIn expOut graphInLocs : Array (Nat × Nat × Nat)}
    {dstOffs : List (Nat × Nat)} {xOutBssOff startIdx count : Nat} {rd : LlmChunkRodataInfo}
    (B : LlmChunkBound P.L P.progsLen P.progVh rawOnnx expIn expOut graphInLocs dstOffs xOutBssOff startIdx count rd)
    {wBase : BitVec 64} {kvSlotOff stepIdx rem' : Nat} {frame outSurfs : Array (Surface UInt16)}
    (W : LlmChunkExecWitness B frame outSurfs)
    (hInLocs : LlmGraphInLocsValid P.L kvSlotOff graphInLocs)
    {s : VaneState} {tr : List VaneEffect}
    (hSum : stepIdx + (rem' + 1) = B.plan.stages.size)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 677)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hwt : WeightsMappedOk P.L s.cpu.mem wBase srv.bundleBytes.size)
    (hInv : LlmStageMemInv P B wBase kvSlotOff frame (W.finalStageOuts.extract 0 stepIdx) stepIdx s.cpu.mem)
    (hAneOpen : ∀ j < P.L.bundle.numProgs, isAneFd s.cpu.os (BitVec.ofNat 64 (5 + j)) = true)
    (hSlotFds : ∀ j < P.L.bundle.numProgs, s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) = BitVec.ofNat 64 (5 + j))
    (hAneSlots : ∀ j (hj : j < P.L.bundle.numProgs),
      let vh := P.progVh j (P.progsLen.symm ▸ hj)
      ∃ prog : AneLoadedProg,
        s.dev.ane.slots (BitVec.ofNat 64 (5 + j)) = some (some prog) ∧
        prog.hwx = vh.hwx ∧ prog.info = vh.info ∧ prog.sections = vh.sections ∧
        verifyHwxTasksWithFootprints prog.hwx prog.info true = .ok (prog.summary, prog.fps))
    (hx7 : s.cpu.readReg64 .x7 = llmRodataAddr (rd.stepTableOff + 48 * stepIdx))
    (hx15 : s.cpu.readReg64 (.gpr 15#5) = BitVec.ofNat 64 (rem' + 1))
    (hx20 : s.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff)
    (hx22 : s.cpu.readReg64 (.gpr 22#5) = wBase)
    (hx23 : s.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff)
    (hx26 : s.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L kvSlotOff)
    (hcont : ∀ sN trN,
      sN.cpu.status = .Running →
      sN.cpu.pc = pcAt 677 →
      MemFramePreserved s.cpu.mem sN.cpu.mem →
      LlmStageMemInv P B wBase kvSlotOff frame (W.finalStageOuts.extract 0 (stepIdx + 1)) (stepIdx + 1) sN.cpu.mem →
      (∀ a,
        (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        (∀ k < B.scratchBytes, a ≠ llmBssAddr P.L (P.L.bundle.bss.stageScratchOff + k)) →
        sN.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      sN.cpu.os = s.cpu.os →
      sN.dev = s.dev →
      accelExecCount trN = accelExecCount tr + 1 →
      aneOpenCount trN = aneOpenCount tr →
      aneLoadCount trN = aneLoadCount tr →
      aneCloseCount trN = aneCloseCount tr →
      sN.cpu.readReg64 .x7 = llmRodataAddr (rd.stepTableOff + 48 * (stepIdx + 1)) →
      sN.cpu.readReg64 (.gpr 15#5) = BitVec.ofNat 64 rem' →
      (∀ r : BitVec 5, r = 6#5 ∨ (16 ≤ r.toNat ∧ r.toNat ≤ 29) →
        sN.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done sN trN) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hs : stepIdx < B.plan.stages.size := by omega
  have hTotLe := llmBss_total_le_seg1MemSz P.L
  have hScrLe := B.hScratchLe
  have hScrKv := llmBss_stageScratch_le_kvBase P.L.bssBounds
  have hKvTot : P.L.bundle.bss.kvBaseOff ≤ P.L.bundle.bss.totalBssUsed := by
    rw [P.L.bssBounds.totalBssUsed_eq]; omega
  have hLALe := P.L.bssBounds.region_le_total .loadArgsBlock
  simp only [LlmBssBounds.regionRange] at hLALe
  have hSfLe := llmBss_slotFds_le_loadArgs P.L.bssBounds
  have hLaX := llmBss_loadArgs_lt_xBufA P.L.bssBounds
  have hXScr := llmBss_xBufA_le_stageScratch P.L.bssBounds
  have hNPLe := P.L.numProgs_le; have hNpEq := P.L.numProgs_eq; have hMaxP : LLM_MAX_PROGRAM_SLOTS = 1019 := rfl
  have hRemLt64 : rem' + 1 < 2 ^ 64 := by have := B.hProgEnd; omega
  rcases B.hRodata with ⟨_, hRdStLen0, _, _, _, _, _, hRdStepsAt⟩
  have hStepIdxRd : stepIdx < rd.steps.length := (hRdStLen0.trans B.hStepsLen).symm ▸ hs
  let stEp := B.execPlan.steps[stepIdx]'(B.hStepsLen.symm ▸ hs)
  have hStRdCps : (rd.steps[stepIdx]'hStepIdxRd).copies = stEp.copies := (hRdStepsAt stepIdx (B.hStepsLen.symm ▸ hs)).2.2.2.2
  have hProgIdxEq : stEp.progIdx = B.progStartIdx + stepIdx := (B.hStepsMatch stepIdx hs).1
  have hProgLt : stEp.progIdx < P.L.bundle.numProgs := by have := B.hProgEnd; omega
  have hStMatch := (B.hStepsMatch stepIdx hs).2
  have hStM := B.compiled.hStageMatch stepIdx hs
  let hVh := B.compiled.chain.stageHwx[stepIdx]'(B.compiled.hHwxSz.symm ▸ hs)
  have hBufsLen : stEp.bufs.length = hVh.info.surfaces.size := by
    have h := llmStageSurfs_bufs_length hStMatch
    rw [hStM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] at h; simpa using h
  have hBufsLe4 : stEp.bufs.length ≤ 4 := by rw [hBufsLen]; exact hStM.2.2.1
  obtain ⟨hCpProps, _⟩ := llmStage_copies_props hs hInLocs
  -- Phase 1: precopy (677..700)
  refine chunk_step_precopy_phase B hs hInLocs hStepIdxRd hRemLt64 hrun hpc hmem hx7 hx15 hx22 hx26 ?_
  intro sP hPr hPpc hfP hAppP' hOutP' hosP hdevP hPreg
  have hAppP : LlmCopiesApplied P.L wBase (llmBssAddr P.L kvSlotOff) s.cpu.mem sP.cpu.mem stEp.copies :=
    hStRdCps ▸ hAppP'
  have hOutP : ∀ a, (∀ c ∈ stEp.copies, ∀ j < c.byteLen, a ≠ llmBssAddr P.L (c.dstBssOff + j)) →
      sP.cpu.mem.read8 a = s.cpu.mem.read8 a := hStRdCps ▸ hOutP'
  have hPmem := llmMemOk_of_frame hmem hfP
  have hP_slotFd : sP.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * stEp.progIdx)) =
      BitVec.ofNat 64 (5 + stEp.progIdx) := by
    rw [read64_eq_of_read8 (m2 := s.cpu.mem) fun k hk => by
      rw [llmBssAddr_add]
      exact hOutP _ fun c hc j hj => by
        have hcP := hCpProps c hc
        exact llmBss_addr_ne_of_disj P.L (a := P.L.bundle.bss.slotFdsOff + 8 * stEp.progIdx) (alen := 8)
          (b := c.dstBssOff) (blen := c.byteLen) (by omega) (by omega) (Or.inl (by omega)) hk hj]
    exact hSlotFds stEp.progIdx hProgLt
  -- Phase 2: buf loop + prep exec args (700..730)
  refine chunk_step_bufs_prep_phase B hs hInLocs hStepIdxRd hPr hPpc hPmem hP_slotFd
    (by rw [hPreg 7#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx7])
    (by rw [hPreg 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx20])
    (by rw [hPreg 22#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx22])
    (by rw [hPreg 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx23])
    (by rw [hPreg 26#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx26]) ?_
  intro sE hEr hEpc hfPE hE_ptr hE_cnt hE_flg hRdBufsE hOutPE hosPE hdevPE hE_x0 hE_x1 hE_x2 hE_x8 hEreg
  have hfPBE := hfP.trans hfPE
  have hEmem := llmMemOk_of_frame hmem hfPBE
  have hEwt := weightsMappedOk_of_frame hwt hfPBE
  obtain ⟨hAppliedE, hPresLeafE⟩ := chunk_step_copies_and_leaf hs hInLocs hAppP hOutP hOutPE
  -- Phase 3: ioctl exec at 730
  rcases hAneSlots stEp.progIdx hProgLt with ⟨prog, hSlotProg, hProgHwx, hProgInfo, _, hProgVer⟩
  have hVhEq : P.progVh stEp.progIdx (P.progsLen.symm ▸ hProgLt) = hVh := by
    have hpm := B.hProgsMatch stepIdx hs
    have hcongr : ∀ (a b : Nat) (heq : a = b) (h1 : a < P.L.bundle.progs.length) (h2 : b < P.L.bundle.progs.length),
        P.progVh a h1 = P.progVh b h2 := by intro a b heq; subst heq; intros; rfl
    exact (hcongr stEp.progIdx (B.progStartIdx + stepIdx) hProgIdxEq _ _).trans hpm
  rw [hVhEq] at hProgHwx hProgInfo
  have hWst := W.stageOk ⟨stepIdx, hs⟩
  have hProgHwxSt : prog.hwx = (B.compiled.vc.part.stages[stepIdx]'(B.compiled.hStagesEq.symm ▸ hs)).compiled.hwx :=
    hProgHwx.trans hWst.2.1
  have hProgInfoSt : prog.info = (B.compiled.vc.part.stages[stepIdx]'(B.compiled.hStagesEq.symm ▸ hs)).compiled.info :=
    hProgInfo.trans hWst.2.2.1
  have hFpsEq : prog.fps = W.stageFps ⟨stepIdx, hs⟩ := by
    rw [hProgHwxSt, hProgInfoSt] at hProgVer
    have h := hWst.2.2.2.2.1; dsimp only at h
    rw [hProgVer, Except.ok.injEq, Prod.mk.injEq] at h; exact h.2
  have hExecOk := llmStage_exec_buffers_ok hs hEmem hEwt hInLocs hInv hPresLeafE hAppliedE hWst.2.2.2.2.2.2.1
  rcases hExecOk with ⟨hChk, inList, hRdIn, hArrRef⟩
  have hPairsEq :
      prog.info.surfaces.toList.zip
        (readH16Buffers sE.cpu.mem (readH16ExecArgs sE.cpu.mem (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320))).buffersPtr
          prog.info.surfaces.size) =
      hVh.info.surfaces.toList.zip (stEp.bufs.map (llmBufDescToH16Buffer P.L wBase (llmBssAddr P.L kvSlotOff))) := by
    rw [hProgInfo, hE_ptr, ← hBufsLen, hRdBufsE]
  have hFdNonneg : ((BitVec.ofNat 64 (5 + stEp.progIdx)).truncate 32).slt 0#32 = false := by
    unfold BitVec.slt BitVec.toInt BitVec.truncate
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 5 + stEp.progIdx < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 5 + stEp.progIdx < 2 ^ 32 by omega),
      show (0#32 : BitVec 32).toNat = 0 from rfl, decide_eq_false_iff_not, Int.not_lt]; omega
  have hFdZE : ((BitVec.ofNat 64 (5 + stEp.progIdx)).truncate 32).zeroExtend 64 = BitVec.ofNat 64 (5 + stEp.progIdx) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 5 + stEp.progIdx < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show 5 + stEp.progIdx < 2 ^ 32 by omega)]
  have hExSched : ∃ (microTr : List MicroOp) (stEnd : ConcState),
      ConcTrace prog.fps initConcState microTr stEnd ∧ allDone prog.fps.size stEnd :=
    exists_complete_concTrace (verifyHwxTasksWithFootprints_props _ _ _ _ hProgVer).2.1
  have hEA16 : H16_EXEC_ARGS_SIZE = 16 := rfl
  have hBuf16 : H16_BUFFER_SIZE = 16 := rfl
  refine step_srv_ioctl_exec (target := .h17) (idx := 730) (fd := BitVec.ofNat 64 (5 + stEp.progIdx))
    (argPtr := llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320)) (prog := prog) (inList := inList)
    hEr hEpc (hEpc ▸ hEmem.codeLoaded.fetch_eq (idx := 730) (by decide) rfl)
    hE_x8 (by rw [hE_x0]; exact hFdNonneg) (by rw [hE_x0]; exact hFdZE)
    (by rw [hosPE, hosP]; exact hAneOpen stEp.progIdx hProgLt)
    hE_x1 hE_x2 (by rw [hdevPE, hdevP]; exact hSlotProg)
    (llmBss_userRangeOk P.L (by omega)) (hEmem.canRead_bss (by omega))
    ⟨hE_flg,
      by rw [hE_cnt, hProgInfo, ← hBufsLen, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by dsimp only [stEp] at hBufsLe4; omega)],
      by rw [hE_ptr, hProgInfo, ← hBufsLen, hBuf16]; exact llmBss_userRangeOk P.L (by omega),
      by rw [hE_ptr, hProgInfo, ← hBufsLen, hBuf16]; exact hEmem.canRead_bss (by omega)⟩
    (by dsimp only; rw [hPairsEq]; exact hChk)
    (by dsimp only; rw [hPairsEq]; exact hRdIn)
    hExSched ?_
  intro microTr stEnd hCt hDone
  have hRunP : runProgramConcurrent prog.hwx prog.info inList.toArray microTr = .ok #[W.stageYHwx ⟨stepIdx, hs⟩] := by
    rw [hProgHwxSt, hProgInfoSt]
    exact hWst.2.2.2.2.2.2.2.1 inList.toArray microTr stEnd hArrRef (hFpsEq ▸ hCt) (hFpsEq ▸ hDone)
  have hOutBndS := B.hScratchBounds.outMatch stepIdx hs
  have hYLen : (surfaceToBytes (W.stageYHwx ⟨stepIdx, hs⟩)).length =
      (B.stageOutLocs[stepIdx]'(B.hScratchBounds.outSz.symm ▸ hs)).2 := by
    rw [surfaceToBytes_length, hOutBndS.1]; have := hWst.2.2.2.2.2.2.2.2.1; dsimp only at this; omega
  have hWrOut : writeExecOutputSurfaces sE.cpu.mem
      (prog.info.surfaces.toList.zip
        (readH16Buffers sE.cpu.mem (readH16ExecArgs sE.cpu.mem (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320))).buffersPtr
          prog.info.surfaces.size))
      [W.stageYHwx ⟨stepIdx, hs⟩] =
      some (sE.cpu.mem.writeBytes
        (llmBssAddr P.L (P.L.bundle.bss.stageScratchOff + (B.stageOutLocs[stepIdx]'(B.hScratchBounds.outSz.symm ▸ hs)).1))
        (surfaceToBytes (W.stageYHwx ⟨stepIdx, hs⟩))) := by
    rw [hPairsEq]; exact llmStage_write_outputs_ok hs hYLen
  refine ⟨#[W.stageYHwx ⟨stepIdx, hs⟩], _, hRunP, by simpa using hWrOut, fun sve' _ => ?_⟩
  apply srv_with_state; intro sI hsI
  let yBytes := surfaceToBytes (W.stageYHwx ⟨stepIdx, hs⟩)
  have hI_mem : sI.cpu.mem = sE.cpu.mem.writeBytes
      (llmBssAddr P.L (P.L.bundle.bss.stageScratchOff + (B.stageOutLocs[stepIdx]'(B.hScratchBounds.outSz.symm ▸ hs)).1)) yBytes := by
    rw [hsI]; rfl
  have hOutFit : P.L.bundle.bss.stageScratchOff + (B.stageOutLocs[stepIdx]'(B.hScratchBounds.outSz.symm ▸ hs)).1 + yBytes.length ≤ P.L.seg1MemSz := by
    dsimp only [yBytes]; rw [hYLen]; omega
  have hfStep : MemFramePreserved s.cpu.mem sI.cpu.mem := by
    rw [hI_mem]; exact hfPBE.trans (memFramePreserved_writeBytes yBytes (hEmem.canWrite_bss hOutFit))
  have hI_memOk := llmMemOk_of_frame hmem hfStep
  have hI_reg : ∀ r : BitVec 5, r = 6#5 ∨ r = 7#5 ∨ (15 ≤ r.toNat ∧ r.toNat ≤ 29) →
      sI.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr => by
    have hne : ∀ k, (k ≤ 5 ∨ (8 ≤ k ∧ k ≤ 14) ∨ 30 ≤ k) → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
      subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr
      rcases hr with h6 | h7 | ⟨h1, h2⟩
      · have := congrArg BitVec.toNat h6; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at this; simp at this; omega
      · have := congrArg BitVec.toNat h7; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at this; simp at this; omega
      · omega
    have hSr : sI.cpu.readReg64 (.gpr r) = sE.cpu.readReg64 (.gpr r) := by
      rw [hsI]; simp only [syscallRetState_readReg64,
        beq_false_of_ne (hne 0 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 31 (Or.inr (Or.inr (by omega))) (by omega)),
        Bool.false_eq_true, ↓reduceIte]
    rw [hSr, hEreg r hr]
    exact hPreg r (hne 0 (Or.inl (by omega)) (by omega)) (hne 1 (Or.inl (by omega)) (by omega))
      (hne 2 (Or.inl (by omega)) (by omega)) (hne 3 (Or.inl (by omega)) (by omega))
      (hne 4 (Or.inl (by omega)) (by omega)) (hne 5 (Or.inl (by omega)) (by omega))
      (hne 9 (Or.inr (Or.inl (by omega))) (by omega)) (hne 30 (Or.inr (Or.inr (by omega))) (by omega))
  have hOutStep : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ k < B.scratchBytes, a ≠ llmBssAddr P.L (P.L.bundle.bss.stageScratchOff + k)) →
      sI.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a haLA haScr => by
    rw [hI_mem, writeBytes_read8_disjoint sE.cpu.mem yBytes fun k hk heq => by
      rw [llmBssAddr_add] at heq
      have hk' : k < (B.stageOutLocs[stepIdx]'(B.hScratchBounds.outSz.symm ▸ hs)).2 := hYLen ▸ hk
      exact haScr ((B.stageOutLocs[stepIdx]'(B.hScratchBounds.outSz.symm ▸ hs)).1 + k) (by omega)
        (heq.trans (by rw [Nat.add_assoc]))]
    rw [hOutPE a haLA]
    exact hOutP a fun cp hcp j hj => by
      have hcP := hCpProps cp hcp
      rw [show cp.dstBssOff + j = P.L.bundle.bss.stageScratchOff + (cp.dstBssOff - P.L.bundle.bss.stageScratchOff + j) by omega]
      exact haScr (cp.dstBssOff - P.L.bundle.bss.stageScratchOff + j) (by omega)
  have hInvNext := chunk_step_inv_advance W hs hInLocs hInv hI_mem hOutP hOutPE hOutStep
  -- Phase 4: post-exec branch & counter advance (731..735 → 677)
  refine chunk_step_post_exec_phase hRemLt64 (by rw [hsI]; exact hEr) (by rw [hsI]; rfl) hI_memOk.codeLoaded
    (by rw [hsI]; simp [syscallRetState_readReg64])
    (by rw [hI_reg 7#5 (Or.inr (Or.inl rfl)), hx7])
    (by rw [hI_reg 15#5 (Or.inr (Or.inr (by decide))), hx15]) ?_
  intro sN hNr hNpc hNmem hNos hNdev hN_x7 hN_x15 hNreg
  refine hcont sN _ hNr hNpc (hNmem.symm ▸ hfStep) (hNmem.symm ▸ hInvNext)
    (hNmem.symm ▸ hOutStep)
    (hNos.trans (by rw [hsI]; exact hosPE.trans hosP))
    (hNdev.trans (by rw [hsI]; exact hdevPE.trans hdevP))
    (by rw [accelExecCount_append]; simp [accelExecCount])
    (by rw [aneOpenCount_append_l]; simp [aneOpenCount])
    (by rw [aneLoadCount_append_l]; simp [aneLoadCount])
    (by rw [aneCloseCount_append_l]; simp [aneCloseCount])
    hN_x7 hN_x15
    (fun r hr => (hNreg r hr).trans (hI_reg r (by rcases hr with h | ⟨h1, h2⟩; exact Or.inl h; exact Or.inr (Or.inr ⟨by omega, h2⟩))))

/-- Full `chunk_step_loop` (`pcAt 677 → 736`) executing all `B.plan.stages.size` stages of a chunk. -/
theorem chunk_step_loop_run {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {rawOnnx : ByteArray} {expIn expOut : Array (Nat × Nat × Nat)}
    {graphInLocs : Array (Nat × Nat × Nat)} {dstOffs : List (Nat × Nat)}
    {xOutBssOff startIdx count : Nat} {rd : LlmChunkRodataInfo}
    (B : LlmChunkBound P.L P.progsLen P.progVh rawOnnx expIn expOut graphInLocs dstOffs xOutBssOff startIdx count rd)
    {wBase : BitVec 64} {kvSlotOff : Nat} {frame outSurfs : Array (Surface UInt16)}
    (W : LlmChunkExecWitness B frame outSurfs)
    (hInLocs : LlmGraphInLocsValid P.L kvSlotOff graphInLocs) :
    ∀ (rem stepIdx : Nat) (s : VaneState) (tr : List VaneEffect),
      stepIdx + rem = B.plan.stages.size →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 677 →
      LlmMemOk P.L ctx s.cpu.mem →
      WeightsMappedOk P.L s.cpu.mem wBase srv.bundleBytes.size →
      LlmStageMemInv P B wBase kvSlotOff frame (W.finalStageOuts.extract 0 stepIdx) stepIdx s.cpu.mem →
      (∀ j < P.L.bundle.numProgs, isAneFd s.cpu.os (BitVec.ofNat 64 (5 + j)) = true) →
      (∀ j < P.L.bundle.numProgs, s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) = BitVec.ofNat 64 (5 + j)) →
      (∀ j (hj : j < P.L.bundle.numProgs),
        let vh := P.progVh j (P.progsLen.symm ▸ hj)
        ∃ prog : AneLoadedProg,
          s.dev.ane.slots (BitVec.ofNat 64 (5 + j)) = some (some prog) ∧
          prog.hwx = vh.hwx ∧ prog.info = vh.info ∧ prog.sections = vh.sections ∧
          verifyHwxTasksWithFootprints prog.hwx prog.info true = .ok (prog.summary, prog.fps)) →
      s.cpu.readReg64 .x7 = llmRodataAddr (rd.stepTableOff + 48 * stepIdx) →
      s.cpu.readReg64 (.gpr 15#5) = BitVec.ofNat 64 rem →
      s.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff →
      s.cpu.readReg64 (.gpr 22#5) = wBase →
      s.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff →
      s.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L kvSlotOff →
      (∀ s' tr',
        s'.cpu.status = .Running →
        s'.cpu.pc = pcAt 736 →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        LlmStageMemInv P B wBase kvSlotOff frame W.finalStageOuts B.plan.stages.size s'.cpu.mem →
        (∀ a,
          (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
          (∀ k < B.scratchBytes, a ≠ llmBssAddr P.L (P.L.bundle.bss.stageScratchOff + k)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        accelExecCount tr' = accelExecCount tr + rem →
        aneOpenCount tr' = aneOpenCount tr →
        aneLoadCount tr' = aneLoadCount tr →
        aneCloseCount tr' = aneCloseCount tr →
        (∀ r : BitVec 5, r = 6#5 ∨ (16 ≤ r.toNat ∧ r.toNat ≤ 29) →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace .h17 done s' tr') →
      VaneServerStepReachesTrace .h17 done s tr := by
  intro rem
  induction rem with
  | zero =>
    intro stepIdx s tr hSum hrun hpc hmem _ hInv _ _ _ _ hx15 _ _ _ _ hcont
    have hEq : stepIdx = B.plan.stages.size := by omega
    subst hEq
    have hExtAll : W.finalStageOuts.extract 0 B.plan.stages.size = W.finalStageOuts := by
      rw [← W.outsSz]; exact Array.extract_size
    rw [hExtAll] at hInv
    refine ls_cbz_true 677 736 (.gpr 15#5) 0xec#64 hrun hpc hmem.codeLoaded (by simpa using hx15) ?_
    exact hcont _ tr (by simp [hrun]) rfl (MemFramePreserved.refl _) hInv
      (fun _ _ _ => rfl) rfl rfl (by omega) rfl rfl rfl (fun _ _ => rfl)
  | succ rem' ih =>
    intro stepIdx s tr hSum hrun hpc hmem hwt hInv hAneOpen hSlotFds hAneSlots hx7 hx15 hx20 hx22 hx23 hx26 hcont
    have hTotLe := llmBss_total_le_seg1MemSz P.L
    have hScrLe := B.hScratchLe
    have hScrKv := llmBss_stageScratch_le_kvBase P.L.bssBounds
    have hKvTot : P.L.bundle.bss.kvBaseOff ≤ P.L.bundle.bss.totalBssUsed := by
      rw [P.L.bssBounds.totalBssUsed_eq]; omega
    have hLALe := P.L.bssBounds.region_le_total .loadArgsBlock
    simp only [LlmBssBounds.regionRange] at hLALe
    have hSfLe := llmBss_slotFds_le_loadArgs P.L.bssBounds
    have hLaX := llmBss_loadArgs_lt_xBufA P.L.bssBounds
    have hXScr := llmBss_xBufA_le_stageScratch P.L.bssBounds
    have hNPLe := P.L.numProgs_le; have hNpEq := P.L.numProgs_eq; have hMaxP : LLM_MAX_PROGRAM_SLOTS = 1019 := rfl
    refine chunk_step_one_iter B W hInLocs hSum hrun hpc hmem hwt hInv hAneOpen hSlotFds hAneSlots
      hx7 hx15 hx20 hx22 hx23 hx26 ?_
    intro sN trN hNr hNpc hfN hInvN hOutN hosN hdevN hExN hOpN hLdN hClN hN_x7 hN_x15 hNreg
    have hN_slotFds : ∀ j < P.L.bundle.numProgs,
        sN.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) = BitVec.ofNat 64 (5 + j) := fun j hj => by
      rw [read64_eq_of_read8 (m2 := s.cpu.mem) fun k hk => by
        rw [llmBssAddr_add]
        exact hOutN _
          (fun b hb => llmBss_addr_ne_of_disj P.L (a := P.L.bundle.bss.slotFdsOff + 8 * j) (alen := 8)
            (b := P.L.bundle.bss.loadArgsOff + 320) (blen := 80) (by omega) (by omega) (Or.inl (by omega)) hk hb)
          (fun b hb => llmBss_addr_ne_of_disj P.L (a := P.L.bundle.bss.slotFdsOff + 8 * j) (alen := 8)
            (b := P.L.bundle.bss.stageScratchOff) (blen := B.scratchBytes) (by omega) (by omega) (Or.inl (by omega)) hk hb)]
      exact hSlotFds j hj
    refine ih (stepIdx + 1) sN trN (by omega) hNr hNpc (llmMemOk_of_frame hmem hfN) (weightsMappedOk_of_frame hwt hfN)
      hInvN (hosN ▸ hAneOpen) hN_slotFds (hdevN ▸ hAneSlots) hN_x7 hN_x15
      (by rw [hNreg 20#5 (Or.inr (by decide)), hx20])
      (by rw [hNreg 22#5 (Or.inr (by decide)), hx22])
      (by rw [hNreg 23#5 (Or.inr (by decide)), hx23])
      (by rw [hNreg 26#5 (Or.inr (by decide)), hx26]) ?_
    intro sF trF hFr hFpc hfF hInvF hOutF hosF hdevF hExF hOpF hLdF hClF hFreg
    exact hcont sF trF hFr hFpc (hfN.trans hfF) hInvF
      (fun a h1 h2 => (hOutF a h1 h2).trans (hOutN a h1 h2))
      (hosF.trans hosN) (hdevF.trans hdevN) (by omega)
      (hOpF.trans hOpN) (hLdF.trans hLdN) (hClF.trans hClN)
      (fun r hr => (hFreg r hr).trans (hNreg r hr))

private theorem chunk_outcopy_step_run {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {tableOff idx rem' : Nat} {cp0 : LlmCopyOp} {s : VaneState} {tr : List VaneEffect}
    (hCpAt : BytesAt srv.elfBytes (tableOff + 32 * idx) (llmCopyOpBytes P.L.seg1Vaddr cp0))
    (hRemLt64 : rem' + 1 < 2 ^ 64)
    (hBk0 : cp0.srcBaseKind = LLM_BASE_BSS)
    (hMod8 : cp0.byteLen % 8 = 0)
    (hDstHi : cp0.dstBssOff + cp0.byteLen ≤ P.L.bundle.bss.stageScratchOff)
    (hSrcLo : P.L.bundle.bss.stageScratchOff ≤ cp0.srcOffset)
    (hSrcHi : cp0.srcOffset + cp0.byteLen ≤ P.L.seg1MemSz)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 738)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hx3 : s.cpu.readReg64 .x3 = llmRodataAddr (tableOff + 32 * idx))
    (hx4 : s.cpu.readReg64 .x4 = BitVec.ofNat 64 (rem' + 1))
    (hcont : ∀ sN,
      sN.cpu.status = .Running →
      sN.cpu.pc = pcAt 738 →
      MemFramePreserved s.cpu.mem sN.cpu.mem →
      (∀ j < cp0.byteLen, sN.cpu.mem.read8 (llmBssAddr P.L cp0.dstBssOff + BitVec.ofNat 64 j) =
        s.cpu.mem.read8 (llmBssAddr P.L cp0.srcOffset + BitVec.ofNat 64 j)) →
      (∀ a, (∀ j < cp0.byteLen, a ≠ llmBssAddr P.L (cp0.dstBssOff + j)) → sN.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      sN.cpu.os = s.cpu.os →
      sN.dev = s.dev →
      sN.cpu.readReg64 .x3 = llmRodataAddr (tableOff + 32 * (idx + 1)) →
      sN.cpu.readReg64 .x4 = BitVec.ofNat 64 rem' →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 29 → sN.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done sN tr) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hTotLe := llmBss_total_le_seg1MemSz P.L
  have hScrLe := P.L.bssBounds.region_le_total .stageScratch
  simp only [LlmBssBounds.regionRange] at hScrLe
  have hDstFit : cp0.dstBssOff + cp0.byteLen ≤ P.L.seg1MemSz := by omega
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hLen8 : 8 * (cp0.byteLen / 8) = cp0.byteLen := by omega
  have hcode := hmem.codeLoaded
  have hneRem : BitVec.ofNat 64 (rem' + 1) ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt64] at this; simp at this
  have hRd := llmCopyOp_read64s hmem hCpAt
  refine ls_cbz_false 738 .x4 0x20#64 hrun hpc hcode (by rw [hx4]; exact hneRem) ?_
  refine ls_ldr64 739 .x0 .x3 0#64 (llmRodataAddr (tableOff + 32 * idx)) (llmBssAddr P.L cp0.dstBssOff)
    (by simp [hrun]) rfl hcode (by simp [hx3]) hRd.1.1 hRd.1.2.1 ?_
  refine ls_ldr64 740 .x1 .x3 16#64 (llmRodataAddr (tableOff + 32 * idx) + 16#64) (llmBssAddr P.L cp0.srcOffset)
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx3]) hRd.2.2.1.1
    (by have h := hRd.2.2.1.2.1; change _ = BitVec.ofNat 64 (if cp0.srcBaseKind == LLM_BASE_BSS then _ else _) at h; simpa [hBk0, llmBssAddr] using h) ?_
  refine ls_ldr64 741 .x2 .x3 24#64 (llmRodataAddr (tableOff + 32 * idx) + 24#64) (BitVec.ofNat 64 cp0.byteLen)
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx3]) hRd.2.2.2.1 hRd.2.2.2.2.1 ?_
  refine ls_bl 742 533 0xfffffffffffffcbc#64 (by simp [hrun]) rfl hcode ?_
  refine fn_memcpy8_spec (cp0.byteLen / 8) (dst := llmBssAddr P.L cp0.dstBssOff) (src := llmBssAddr P.L cp0.srcOffset)
    (retPc := pcAt 743) (by omega)
    (fun i hi j hj => by
      rw [llmBssAddr_add, llmBssAddr_add]
      exact llmBss_addr_ne_of_disj P.L hDstFit hSrcHi (Or.inl (by omega)) (by omega) (by omega))
    (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, hLen8]) (by simp [readReg64_writeReg64_gpr])
    (by rw [hLen8]; exact hmem.canWrite_bss hDstFit)
    (by rw [hLen8]; exact hmem.canRead_bss hSrcHi) ?_
  intro sC hCr hCpc hfC hCopyC hOutC hosC hdevC hregC
  have hCcode := (llmMemOk_of_frame hmem hfC).codeLoaded
  have hC_x3 : sC.cpu.readReg64 .x3 = llmRodataAddr (tableOff + 32 * idx) := by
    rw [hregC 3#5 (by decide) (by decide) (by decide) (by decide)]
    simp [readReg64_writeReg64_gpr, hx3]
  have hC_x4 : sC.cpu.readReg64 .x4 = BitVec.ofNat 64 (rem' + 1) := by
    rw [hregC 4#5 (by decide) (by decide) (by decide) (by decide)]
    simp [readReg64_writeReg64_gpr, hx4]
  refine ls_addImm 743 .x3 .x3 32#12 false (llmRodataAddr (tableOff + 32 * (idx + 1))) hCr hCpc hCcode
    (by simp only [hC_x3, Bool.false_eq_true, ↓reduceIte, show BitVec.zeroExtend 64 32#12 = BitVec.ofNat 64 32 from rfl]
        rw [llmRodataAddr_add, show tableOff + 32 * idx + 32 = tableOff + 32 * (idx + 1) by omega]) ?_
  refine ls_subImm 744 .x4 .x4 1#12 false (BitVec.ofNat 64 rem') (by simp [hCr]) rfl hCcode
    (by simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (4#5 == 31#5) = false by decide,
          show (4#5 == 3#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hC_x4,
          show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
        rw [bv64_sub_ofNat (by omega) hRemLt64]; simp) ?_
  refine ls_b 745 738 0xffffffffffffffe4#64 (by simp [hCr]) rfl hCcode ?_
  refine hcont _ (by simp [hCr]) rfl hfC
    (fun j hj => hCopyC j (by omega))
    (fun a ha => hOutC a fun j hj => by rw [llmBssAddr_add]; exact ha j (by omega))
    hosC hdevC (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr]) ?_
  intro r hr1 hr2
  have hne : ∀ k, (k ≤ 15 ∨ 30 ≤ k) → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
    subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1 hr2; omega
  simp only [setPC_readReg64, readReg64_writeReg64_gpr,
    beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
    beq_false_of_ne (hne 4 (Or.inl (by omega)) (by omega)),
    beq_false_of_ne (hne 3 (Or.inl (by omega)) (by omega)), Bool.false_eq_true, ↓reduceIte]
  rw [hregC r (hne 0 (Or.inl (by omega)) (by omega)) (hne 1 (Or.inl (by omega)) (by omega))
      (hne 2 (Or.inl (by omega)) (by omega)) (hne 9 (Or.inl (by omega)) (by omega))]
  simp only [setPC_readReg64, readReg64_writeReg64_gpr,
    beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
    beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega)),
    beq_false_of_ne (hne 2 (Or.inl (by omega)) (by omega)),
    beq_false_of_ne (hne 1 (Or.inl (by omega)) (by omega)),
    beq_false_of_ne (hne 0 (Or.inl (by omega)) (by omega)), Bool.false_eq_true, ↓reduceIte]

/-- Full `chunk_outcopy_loop` (`pcAt 738 → 746`) copying logical outputs from `stageScratch`
    into pairwise-disjoint `.bss` destinations `dstOffs`. -/
theorem chunk_outcopy_loop_run {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {tableOff : Nat} {allCps : List LlmCopyOp}
    (hCpsAt : ∀ j (hj : j < allCps.length), BytesAt srv.elfBytes (tableOff + 32 * j) (llmCopyOpBytes P.L.seg1Vaddr (allCps[j]'hj)))
    (hCpsLenLt : allCps.length < 2 ^ 64)
    (hCpsOk : ∀ cp ∈ allCps,
      cp.srcBaseKind = LLM_BASE_BSS ∧
      cp.byteLen % 8 = 0 ∧
      P.L.bundle.bss.xBufAOff ≤ cp.dstBssOff ∧ cp.dstBssOff + cp.byteLen ≤ P.L.bundle.bss.stageScratchOff ∧
      P.L.bundle.bss.stageScratchOff ≤ cp.srcOffset ∧ cp.srcOffset + cp.byteLen ≤ P.L.seg1MemSz)
    (hCpsPw : allCps.Pairwise (fun a b => BssRangesDisjoint a.dstBssOff a.byteLen b.dstBssOff b.byteLen)) :
    ∀ (rem idx : Nat) (s : VaneState) (tr : List VaneEffect),
      idx + rem = allCps.length →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 738 →
      LlmMemOk P.L ctx s.cpu.mem →
      (rem > 0 → s.cpu.readReg64 .x3 = llmRodataAddr (tableOff + 32 * idx)) →
      s.cpu.readReg64 .x4 = BitVec.ofNat 64 rem →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = pcAt 746 →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ cp ∈ allCps.drop idx,
          s'.cpu.mem.readBytes (llmBssAddr P.L cp.dstBssOff) cp.byteLen =
            s.cpu.mem.readBytes (llmBssAddr P.L cp.srcOffset) cp.byteLen) →
        (∀ a, (∀ cp ∈ allCps.drop idx, ∀ j < cp.byteLen, a ≠ llmBssAddr P.L (cp.dstBssOff + j)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 29 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace .h17 done s' tr) →
      VaneServerStepReachesTrace .h17 done s tr := by
  intro rem
  induction rem with
  | zero =>
    intro idx s tr hSum hrun hpc hmem _ hx4 hcont
    refine ls_cbz_true 738 746 .x4 0x20#64 hrun hpc hmem.codeLoaded (by simpa using hx4) ?_
    have hNil : allCps.drop idx = [] := by simp [List.drop_eq_nil_iff]; omega
    exact hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (by rw [hNil]; intro _ h; cases h) (fun _ _ => rfl) rfl rfl (fun _ _ _ => rfl)
  | succ rem' ih =>
    intro idx s tr hSum hrun hpc hmem hx3 hx4 hcont
    have hidx : idx < allCps.length := by omega
    let cp0 := allCps[idx]'hidx
    have hDrop : allCps.drop idx = cp0 :: allCps.drop (idx + 1) := List.drop_eq_getElem_cons hidx
    rcases hCpsOk cp0 (List.getElem_mem hidx) with ⟨hBk0, hMod8, hDstLo, hDstHi, hSrcLo, hSrcHi⟩
    have hTotLe := llmBss_total_le_seg1MemSz P.L
    have hScrLe := P.L.bssBounds.region_le_total .stageScratch
    simp only [LlmBssBounds.regionRange] at hScrLe
    have hDstFit : cp0.dstBssOff + cp0.byteLen ≤ P.L.seg1MemSz := by omega
    refine chunk_outcopy_step_run (hCpsAt idx hidx) (by omega) hBk0 hMod8 hDstHi hSrcLo hSrcHi
      hrun hpc hmem (hx3 (by omega)) hx4 ?_
    intro sN hNr hNpc hfN hCopyN hOutN hosN hdevN hN_x3 hN_x4 hNreg
    refine ih (idx + 1) sN tr (by omega) hNr hNpc (llmMemOk_of_frame hmem hfN) (fun _ => hN_x3) hN_x4 ?_
    intro sF hFr hFpc hfF hCpsF hOutF hosF hdevF hFreg
    have hDisjTail : ∀ c ∈ allCps.drop (idx + 1), BssRangesDisjoint cp0.dstBssOff cp0.byteLen c.dstBssOff c.byteLen := by
      have hPwD : (allCps.drop idx).Pairwise (fun a b => BssRangesDisjoint a.dstBssOff a.byteLen b.dstBssOff b.byteLen) :=
        List.Pairwise.drop hCpsPw
      rw [hDrop, List.pairwise_cons] at hPwD; exact hPwD.1
    refine hcont sF hFr hFpc (hfN.trans hfF) ?_ ?_ (hosF.trans hosN) (hdevF.trans hdevN)
      (fun r hr1 hr2 => (hFreg r hr1 hr2).trans (hNreg r hr1 hr2))
    · intro c hc
      rw [hDrop] at hc
      rcases List.mem_cons.mp hc with rfl | hcRest
      · apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
        intro j hj1 _
        have hj : j < cp0.byteLen := by rw [readBytes_len] at hj1; exact hj1
        rw [readBytes_getElem _ _ _ j hj, readBytes_getElem _ _ _ j hj]
        rw [hOutF _ fun c' hc' k hk => by
          rcases hCpsOk c' (List.mem_of_mem_drop hc') with ⟨_, _, _, hc'Hi, _, _⟩
          rw [llmBssAddr_add]
          exact llmBss_addr_ne_of_disj P.L hDstFit (by omega) (hDisjTail c' hc') hj hk]
        exact hCopyN j hj
      · rw [hCpsF c hcRest]
        rcases hCpsOk c (List.mem_of_mem_drop hcRest) with ⟨_, _, _, _, hcSrcLo, hcSrcHi⟩
        exact readBytes_eq_of_read8_gen fun j hj => by
          rw [llmBssAddr_add]
          exact hOutN _ fun k hk => llmBss_addr_ne_of_disj P.L hcSrcHi hDstFit (Or.inr (by dsimp only [cp0] at *; omega)) hj hk
    · intro a ha
      rw [hOutF a (fun c hc j hj => ha c (by rw [hDrop]; exact List.mem_cons_of_mem _ hc) j hj)]
      exact hOutN a (fun j hj => ha cp0 (by rw [hDrop]; exact List.mem_cons_self) j hj)

end Vane.Proofs.Elf.LlmExecBridge
