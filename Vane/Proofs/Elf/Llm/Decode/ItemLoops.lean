module


import all Vane.Proofs.Elf.Llm.StepRules
public import Vane.Proofs.Elf.Llm.Loader
import Vane.Proofs.Elf.Llm.TopK.Loop
import Vane.Proofs.Elf.Llm.ExecBridge
import Vane.Proofs.Elf.Llm.SurfaceBridge
import Vane.Proofs.Elf.Server.Inv
public import Vane.Proofs.Elf.Llm.Plan.Rodata
public import Vane.Proofs.Elf.Llm.TopK.LoopHelpers
public import Vane.Proofs.Elf.Llm.TopK.Props
import Vane.Proofs.Elf.Llm.Decode.CoreHelpers
import Vane.Proofs.Elf.Llm.SurfaceBridge.Base
import Vane.Proofs.Elf.Llm.Inv
import all Vane.Elf.LlmBundle

public section

/-!
# Decode-Item Top-K Init, LM-Head and Copy-Out Loops (`Vane.Proofs.Elf.LlmDecodeItem`)

Top-K initialization, the LM-head chunk loop, and the Top-K copy-out loop:
`dec_init_topk_loop_run`, `dec_lm_loop_run`, and `dec_copy_topk_loop_run`.
-/

namespace Vane.Proofs.Elf.LlmDecodeItem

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
open Vane.Proofs.Elf.LlmTopKLoop
open Vane.Proofs.Elf.LlmInv
open Vane.Proofs.Elf.LlmExecBridge
open Vane.Proofs.Elf.LlmSurfaceBridge
open Vane.Proofs.Elf.LlmDecodeCore

theorem dec_init_topk_loop_run {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (rem : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {bufAddr : BitVec 64},
      rem < 2 ^ 64 →
      8 * rem < 2 ^ 64 →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 374 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x10 = bufAddr →
      s.cpu.readReg64 .x11 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 .x12 = 0xffffffffffffffff#64 →
      s.cpu.mem.canWrite bufAddr (8 * rem) = true →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = pcAt 380 →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        TopKBufMatches s'.cpu.mem bufAddr (initTopKAcc rem) →
        (∀ a, (∀ j < 8 * rem, a ≠ bufAddr + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction rem with
  | zero =>
    intro s tr bufAddr _ _ hrun hpc hcode _ hx11 _ _ hcont
    refine ls_cbz_true 374 380 .x11 0x18#64 hrun hpc hcode hx11 ?_
    refine hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun i hi => absurd hi (by simp [initTopKAcc])) (fun _ _ => rfl) rfl rfl (fun _ _ _ => rfl)
  | succ rem' ih =>
    intro s tr bufAddr hremLt h8Lt hrun hpc hcode hx10 hx11 hx12 hcw hcont
    have hne0 : BitVec.ofNat 64 (rem' + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hremLt] at this; simp at this
    have hcwSplit := canWrite_split_add (a := 8) (b := 8 * rem') (by rw [show 8 + 8 * rem' = 8 * (rem' + 1) by omega]; exact hcw)
    have hcw4 := (canWrite_split_add (a := 4) (b := 4) hcwSplit.1).1
    refine ls_cbz_false 374 .x11 0x18#64 hrun hpc hcode (by rw [hx11]; exact hne0) ?_
    refine ls_str64 375 .xzr .x10 0#64 bufAddr 0#64 (by simp [hrun]) rfl hcode
      (by simp [hx10]) (by rfl) hcwSplit.1 ?_
    have hf1 := memFramePreserved_write64 (m := s.cpu.mem) (addr := bufAddr) 0#64 hcwSplit.1
    have hcode1 := hf1.codeLoaded hcode
    refine ls_str32 376 .x12 .x10 0#64 bufAddr 0xffffffff#32 (by simp [hrun]) rfl hcode1
      (by simp [hx10]) (by simp [hx12]) (hf1.canWrite hcw4) ?_
    have hf2 := memFramePreserved_write32 (m := s.cpu.mem.write64 bufAddr 0#64) (addr := bufAddr) 0xffffffff#32 (hf1.canWrite hcw4)
    have hf12 := hf1.trans hf2; have hcode2 := hf12.codeLoaded hcode
    refine ls_addImm 377 .x10 .x10 8#12 false (bufAddr + 8#64) (by simp [hrun]) rfl hcode2
      (by simp [hx10]) ?_
    refine ls_subImm 378 .x11 .x11 1#12 false (BitVec.ofNat 64 rem') (by simp [hrun]) rfl hcode2
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            show (11#5 == 31#5) = false by decide, show (11#5 == 10#5) = false by decide,
            Bool.false_eq_true, ↓reduceIte, setMem_readReg64, hx11,
            show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
          rw [bv64_sub_ofNat (by omega) hremLt]; congr 1) ?_
    refine ls_b 379 374 0xffffffffffffffec#64 (by simp [hrun]) rfl hcode2 ?_
    apply srv_with_state; intro s1 hs1
    have h1_mem : s1.cpu.mem = (s.cpu.mem.write64 bufAddr 0#64).write32 bufAddr 0xffffffff#32 := by rw [hs1]; rfl
    refine ih (s := s1) (bufAddr := bufAddr + 8#64) (by omega) (by omega)
      (by rw [hs1]; simp [hrun]) (by rw [hs1]; rfl) (h1_mem ▸ hcode2)
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx12])
      (by rw [h1_mem]; exact hf12.canWrite hcwSplit.2) ?_
    intro s' hrun' hpc' hf' hbuf' hout' hos' hdev' hreg'
    refine hcont s' hrun' hpc' (hf12.trans (h1_mem ▸ hf')) ?_ ?_
      (hos'.trans (by rw [hs1]; rfl)) (hdev'.trans (by rw [hs1])) ?_
    · intro i hi
      cases i with
      | zero =>
        have hElem : (initTopKAcc (rem' + 1))[0]'hi = (0, { tokenId := TOKEN_INVALID, logitFp16 := 0 }) := by
          simp [initTopKAcc]
        rw [hElem, show 8 * 0 = 0 by rfl, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        have hEq0 : ∀ k < 8, s'.cpu.mem.read8 (bufAddr + BitVec.ofNat 64 k) = s1.cpu.mem.read8 (bufAddr + BitVec.ofNat 64 k) := fun k hk => by
          rw [hout' _ fun j hj => by
            rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq]
            exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)]
        refine ⟨?_, ?_, ?_⟩
        · rw [read32_eq_of_read8 (fun k hk => hEq0 k (by omega)), h1_mem, read32_write32_self]; rfl
        · refine (read16_eq_of_read8 (m2 := s1.cpu.mem) fun k hk => ?_).trans ?_
          · rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat_eq]; exact hEq0 (4 + k) (by omega)
          · rw [h1_mem]; unfold Mem.read16
            have hb : ∀ k < 2, ((s.cpu.mem.write64 bufAddr 0#64).write32 bufAddr 0xffffffff#32).read8 (bufAddr + 4#64 + BitVec.ofNat 64 k) = 0#8 := fun k hk => by
              rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat_eq,
                  read8_write32_ne _ _ (fun j hj => bv64_add_ne_of_lt (by omega) (by omega) (by omega)),
                  read8_write64_at _ _ _ (by omega)]; simp
            rw [hb 0 (by omega), hb 1 (by omega)]; rfl
        · refine (read16_eq_of_read8 (m2 := s1.cpu.mem) fun k hk => ?_).trans ?_
          · rw [show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, bv64_add_ofNat_eq]; exact hEq0 (6 + k) (by omega)
          · rw [h1_mem]; unfold Mem.read16
            have hb : ∀ k < 2, ((s.cpu.mem.write64 bufAddr 0#64).write32 bufAddr 0xffffffff#32).read8 (bufAddr + 6#64 + BitVec.ofNat 64 k) = 0#8 := fun k hk => by
              rw [show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, bv64_add_ofNat_eq,
                  read8_write32_ne _ _ (fun j hj => bv64_add_ne_of_lt (by omega) (by omega) (by omega)),
                  read8_write64_at _ _ _ (by omega)]; simp
            rw [hb 0 (by omega), hb 1 (by omega)]; rfl
      | succ i' =>
        have hi' : i' < (initTopKAcc rem').length := by simp [initTopKAcc] at hi ⊢; omega
        have hElem : (initTopKAcc (rem' + 1))[i' + 1]'hi = (initTopKAcc rem')[i']'hi' := by
          simp [initTopKAcc]
        rw [hElem]
        have hAddr : bufAddr + BitVec.ofNat 64 (8 * (i' + 1)) = bufAddr + 8#64 + BitVec.ofNat 64 (8 * i') := by
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq]; congr 2; omega
        rw [hAddr]; exact hbuf' i' hi'
    · intro a ha
      rw [hout' a fun j hj => by
            rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq]
            exact ha (8 + j) (by omega),
          h1_mem,
          read8_write32_ne _ _ (fun j hj => ha j (by omega)),
          read8_write64_ne _ _ (fun j hj => ha j (by omega))]
    · intro r hr1 hr2
      rw [hreg' r hr1 hr2, hs1]
      have hne := reg_ne_of_range hr1 hr2
      simp [readReg64_writeReg64_gpr,
        beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 11 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 10 (Or.inl (by omega)) (by omega))]

private theorem dec_lm_step_chunk {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {wBase : BitVec 64} {slotIdx ci : Nat} {xNormed : Machine.Surface UInt16}
    {s : VaneState} {tr : List VaneEffect}
    (hci : ci < spec.lmHeadChunks.size)
    (hLmSzLt : spec.lmHeadChunks.size < 2 ^ 32)
    (hXNormD : SurfaceHasDims { c := spec.hiddenSize, h := 1, w := 1 } xNormed)
    (hXNormC : SurfaceClean xNormed)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 382)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hwt : WeightsMappedOk P.L s.cpu.mem wBase srv.bundleBytes.size)
    (hAneOpen : ∀ j < P.L.bundle.numProgs, isAneFd s.cpu.os (BitVec.ofNat 64 (5 + j)) = true)
    (hSlotFds : ∀ j < P.L.bundle.numProgs,
      s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) = BitVec.ofNat 64 (5 + j))
    (hAneSlots : ∀ j (hj : j < P.L.bundle.numProgs),
      let vh := P.progVh j (P.progsLen.symm ▸ hj)
      ∃ prog : AneLoadedProg,
        s.dev.ane.slots (BitVec.ofNat 64 (5 + j)) = some (some prog) ∧
        prog.hwx = vh.hwx ∧ prog.info = vh.info ∧ prog.sections = vh.sections ∧
        verifyHwxTasksWithFootprints prog.hwx prog.info true = .ok (prog.summary, prog.fps))
    (hXNormMem : s.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.finalNormOutBssOff) P.L.bundle.bss.xDecBytes = surfaceToBytes xNormed)
    (hx16 : s.cpu.readReg64 (.gpr 16#5) = BitVec.ofNat 64 ci)
    (hx17 : s.cpu.readReg64 (.gpr 17#5) = llmRodataAddr (P.L.lmTableOff + 64 * ci))
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (hx20 : s.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff)
    (hx22 : s.cpu.readReg64 (.gpr 22#5) = wBase)
    (hx23 : s.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff)
    (hx26 : s.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride))
    (hcont : ∀ outSurfs s1 tr1,
      evalOnnxBytes (spec.lmHeadChunks[ci]'hci).rawOnnx spec.compileOpts #[xNormed] = .ok outSurfs →
      ∀ (hOutSz : outSurfs.size = 1),
      SurfaceHasDims { c := (spec.lmHeadChunks[ci]'hci).vocabCount, h := 1, w := 1 } (outSurfs[0]'(by omega)) →
      s1.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.lmOutScratchOff)
        (llmSurfSpan (spec.lmHeadChunks[ci]'hci).vocabCount 1 1) = surfaceToBytes (outSurfs[0]'(by omega)) →
      s1.cpu.status = .Running →
      s1.cpu.pc = pcAt 387 →
      MemFramePreserved s.cpu.mem s1.cpu.mem →
      (∀ a,
        (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        (∀ off, P.L.bundle.bss.lmOutScratchOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
        s1.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s1.cpu.os = s.cpu.os →
      s1.dev = s.dev →
      accelExecCount tr1 = accelExecCount tr + (P.lmChunksBound ci hci).plan.stages.size →
      aneOpenCount tr1 = aneOpenCount tr →
      aneLoadCount tr1 = aneLoadCount tr →
      aneCloseCount tr1 = aneCloseCount tr →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s1 tr1) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hOrd := llmBss_chain_order P.L
  have hcode := hmem.codeLoaded
  have hCfg52 := llmCfg_at hmem 52 (by decide) (by rw [P.L.cfg_fields_eq, P.lmChunksLen]; rfl)
  have hCondF : ConditionHolds .CS
      (AddWithCarry64 (BitVec.ofNat 64 ci) (~~~(BitVec.ofNat 64 spec.lmHeadChunks.size)) true).2 = false := by
    rw [condHolds_hs_after_cmp64, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  refine ls_ldr64 382 .x0 (.gpr 19#5) 0x1a0#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x1a0#64)
    (BitVec.ofNat 64 spec.lmHeadChunks.size) hrun hpc hcode (by simp [hx19]) hCfg52.1 hCfg52.2.1 ?_
  refine ls_cmpReg 383 (.gpr 16#5) .x0 (by simp [hrun]) rfl hcode ?_
  refine ls_bCond_false 384 .CS 0x38#64 (by simp [hrun]) rfl hcode
    (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
          show (16#5 == 31#5) = false by decide, show (16#5 == 0#5) = false by decide,
          show (0#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx16]
        exact hCondF) ?_
  refine ls_movReg 385 .x0 (.gpr 17#5) (llmRodataAddr (P.L.lmTableOff + 64 * ci))
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx17]) ?_
  refine ls_bl 386 673 0x47c#64 (by simp [hrun]) rfl hcode ?_
  apply srv_with_state; intro s0b hs0b
  have h0b_mem : s0b.cpu.mem = s.cpu.mem := by rw [hs0b]; rfl
  have h0b_os : s0b.cpu.os = s.cpu.os := by rw [hs0b]; rfl
  have h0b_dev : s0b.dev = s.dev := by rw [hs0b]
  let c := spec.lmHeadChunks[ci]'hci
  let B := P.lmChunksBound ci hci
  have hInLocs := llmLmHeadGraphInLocs_valid P (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride)
  have hDstValid := llmLmHeadDstOffs_valid P hci
  have hInLocsSz : (#[(LLM_BASE_BSS, P.L.bundle.finalNormOutBssOff, P.L.bundle.bss.xDecBytes)] : Array (Nat × Nat × Nat)).size =
      B.compiled.vc.part.inputs.size := by
    have h1 := B.compiled.hPartInSz; simp [llmLmHeadChunkExpectedInDims] at h1 ⊢; omega
  have hDimsIn : SurfacesHaveDims
      ((llmLmHeadChunkExpectedInDims spec).toList.map fun t => { c := t.1, h := t.2.1, w := t.2.2 }) #[xNormed] := by
    rw [llmLmHeadExpectedInDims_map]
    refine ⟨rfl, fun ⟨i, hi⟩ => ?_⟩
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0; exact hXNormD
  obtain ⟨hNN, hNorm⟩ := inputsClean_of_all_surfaceClean #[xNormed] fun i hi => by
    have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0; exact hXNormC
  refine fn_run_chunk_chain_spec (P := P) (ctx := ctx) (B := B)
    (chunkDescOff := P.L.lmTableOff + 64 * ci)
    (wBase := wBase) (kvSlotOff := P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride)
    (retPc := pcAt 387) (frame := #[xNormed])
    (P.L.lmChunkTable_at ci (P.lmChunksLen.symm ▸ hci))
    hInLocs hInLocsSz hDstValid hDimsIn hNN hNorm
    (fun gi hgi => by
      have hgi0 : gi = 0 := by have := B.compiled.hPartInSz; simp [llmLmHeadChunkExpectedInDims] at this; omega
      subst hgi0; rw [h0b_mem]; simpa [llmBaseAddr] using hXNormMem)
    (by rw [hs0b]; simp [hrun]) (by rw [hs0b]; rfl) (h0b_mem ▸ hmem) (h0b_mem ▸ hwt)
    (h0b_os ▸ hAneOpen) (h0b_mem ▸ hSlotFds) (h0b_dev ▸ hAneSlots)
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr, hx20])
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr, hx22])
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr, hx23])
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr, hx26])
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr]) ?_
  intro outSurfs s1 tr1 hEvalOk h1r h1pc hf1' hOutMem1 hOutUnch1' hos1' hdev1' hEx1 hOp1 hLd1 hCl1 h1reg
  have hDimsOut : SurfacesHaveDims [{ c := c.vocabCount, h := 1, w := 1 }] outSurfs := by
    have hTot := P.chunksTotal.2.2.2 ⟨ci, hci⟩ #[xNormed] (by rw [← llmLmHeadExpectedInDims_map]; exact hDimsIn) hNN hNorm
    rcases hTot.2 with ⟨outs', hEv', hD'⟩
    exact (Except.ok.inj (hEv'.symm.trans hEvalOk)) ▸ hD'
  rcases hDimsOut with ⟨hOutSz0, hOutDimAt⟩
  have hOutSz : outSurfs.size = 1 := by simpa using hOutSz0
  have hOut0Dim : SurfaceHasDims { c := c.vocabCount, h := 1, w := 1 } (outSurfs[0]'(by omega)) :=
    hOutDimAt ⟨0, Nat.zero_lt_one⟩
  rcases hOutMem1 with ⟨_, hDstAt⟩
  have hLmOutMem1 : s1.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.lmOutScratchOff) (llmSurfSpan c.vocabCount 1 1) =
      surfaceToBytes (outSurfs[0]'(by omega)) := by simpa using hDstAt 0 Nat.zero_lt_one
  refine hcont outSurfs s1 tr1 hEvalOk hOutSz hOut0Dim hLmOutMem1 h1r h1pc (h0b_mem ▸ hf1')
    (fun a haLA haLm =>
      (hOutUnch1' a haLA
        (fun k hk => by have := B.hScratchLe; exact haLm (P.L.bundle.bss.stageScratchOff + k) (by omega) (by omega))
        (fun p hp k hk => by
          simp only [List.mem_singleton] at hp; subst hp
          have := P.hMaxLmVocab ci hci
          exact haLm (P.L.bundle.bss.lmOutScratchOff + k) (by omega) (by omega))).trans (by rw [h0b_mem]))
    (hos1'.trans h0b_os) (hdev1'.trans h0b_dev) hEx1 hOp1 hLd1 hCl1 ?_
  intro r hr1 hr2
  rw [h1reg r hr1 hr2, hs0b]
  have hne0 : r ≠ 0#5 := by intro h; subst h; simp at hr1
  have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
  have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
  simp [readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hne30, beq_false_of_ne hne0]

private theorem dec_lm_step_scan {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {ci : Nat} {acc : List (UInt16 × TopKEntry)} {outSurfs : Array (Machine.Surface UInt16)}
    {s1 : VaneState} {tr1 : List VaneEffect}
    (hci : ci < spec.lmHeadChunks.size)
    (hOutSz : outSurfs.size = 1)
    (hOut0Dim : SurfaceHasDims { c := (spec.lmHeadChunks[ci]'hci).vocabCount, h := 1, w := 1 } (outSurfs[0]'(by omega)))
    (hLmOutMem1 : s1.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.lmOutScratchOff)
      (llmSurfSpan (spec.lmHeadChunks[ci]'hci).vocabCount 1 1) = surfaceToBytes (outSurfs[0]'(by omega)))
    (haccLen : acc.length = spec.topK)
    (hsorted : TopKSorted acc)
    (hvalid : ∀ p ∈ acc, TopKEntryValid p)
    (h1r : s1.cpu.status = .Running)
    (h1pc : s1.cpu.pc = pcAt 387)
    (h1mem : LlmMemOk P.L ctx s1.cpu.mem)
    (h1_buf : TopKBufMatches s1.cpu.mem (llmBssAddr P.L P.L.bundle.bss.topKBufOff) acc)
    (h1_x17 : s1.cpu.readReg64 (.gpr 17#5) = llmRodataAddr (P.L.lmTableOff + 64 * ci))
    (h1_x19 : s1.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (hcont : ∀ s2,
      s2.cpu.status = .Running →
      s2.cpu.pc = pcAt 391 →
      MemFramePreserved s1.cpu.mem s2.cpu.mem →
      (∀ a, (∀ j < 8 * spec.topK, a ≠ llmBssAddr P.L (P.L.bundle.bss.topKBufOff + j)) →
        s2.cpu.mem.read8 a = s1.cpu.mem.read8 a) →
      s2.cpu.os = s1.cpu.os →
      s2.dev = s1.dev →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s2.cpu.readReg64 (.gpr r) = s1.cpu.readReg64 (.gpr r)) →
      (match exactTopKStepList acc (unpackLmHeadChunkLogits (outSurfs.getD 0 #[])
          (spec.lmHeadChunks[ci]'hci).vocabStart (spec.lmHeadChunks[ci]'hci).vocabCount).toList with
       | .ok acc' => s2.cpu.readReg64 .x0 = 0#64 ∧
           TopKBufMatches s2.cpu.mem (llmBssAddr P.L P.L.bundle.bss.topKBufOff) acc'
       | .error badTok => s2.cpu.readReg64 .x0 = 1#64 ∧ s2.cpu.readReg64 .x1 = badTok.toBitVec.zeroExtend 64) →
      VaneServerStepReachesTrace .h17 done s2 tr1) :
    VaneServerStepReachesTrace .h17 done s1 tr1 := by
  let c := spec.lmHeadChunks[ci]'hci
  let B := P.lmChunksBound ci hci
  have hOrd := llmBss_chain_order P.L
  have hTopKPos := specValid_topKPos P.specValid
  have hTopKLe := specValid_topKLeVocab P.specValid
  have hVocabLt := specValid_vocabLt P.specValid
  have hTopKGe := P.L.bssBounds.topKBuf_ge
  have hCBndC := specValid_lmHeadChunk_bounds P.specValid ci hci
  have h1code := h1mem.codeLoaded
  have hDescTail := llmChunkDesc_tail_read64s h1mem (P.L.lmChunkTable_at ci (P.lmChunksLen.symm ▸ hci))
  have hRdStart : (P.L.lmChunks[ci]'(P.lmChunksLen.symm ▸ hci)).startIdx = c.vocabStart := by
    rw [B.hRodata.2.2.2.2.2.1, B.hStart]
  have hRdCnt : (P.L.lmChunks[ci]'(P.lmChunksLen.symm ▸ hci)).count = c.vocabCount := by
    rw [B.hRodata.2.2.2.2.2.2.1, B.hCount]
  have hCfg36 := llmCfg_bss_at h1mem 36 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg16 := llmCfg_at h1mem 16 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg10 := llmCfg_bss_at h1mem 10 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hLmSpanEq : llmSurfSpan c.vocabCount 1 1 = 64 * c.vocabCount := by
    unfold llmSurfSpan llmSurfPlane llmSurfRow; have : alignUp64 2 = 64 := rfl
    rw [show 2 * 1 = 2 by rfl, this]; omega
  have hLmMax := P.hMaxLmVocab ci hci; rw [hLmSpanEq] at hLmMax
  refine ls_ldr64 387 .x0 (.gpr 19#5) 0x120#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x120#64)
    (llmBssAddr P.L P.L.bundle.bss.lmOutScratchOff) h1r h1pc h1code
    (by rw [h1_x19]) hCfg36.1 hCfg36.2.1 ?_
  refine ls_ldr64 388 .x1 (.gpr 17#5) 40#64 (llmRodataAddr (P.L.lmTableOff + 64 * ci) + 40#64)
    (BitVec.ofNat 64 c.vocabStart) (by simp [h1r]) rfl h1code
    (by simp [readReg64_writeReg64_gpr, h1_x17])
    hDescTail.2.1.1 (by change s1.cpu.mem.read64 _ = _; rw [hDescTail.2.1.2.1, hRdStart]) ?_
  refine ls_ldr64 389 .x2 (.gpr 17#5) 48#64 (llmRodataAddr (P.L.lmTableOff + 64 * ci) + 48#64)
    (BitVec.ofNat 64 c.vocabCount) (by simp [h1r]) rfl h1code
    (by simp [readReg64_writeReg64_gpr, h1_x17])
    hDescTail.2.2.1 (by change s1.cpu.mem.read64 _ = _; rw [hDescTail.2.2.2.1, hRdCnt]) ?_
  refine ls_bl 390 613 0x37c#64 (by simp [h1r]) rfl h1code ?_
  apply srv_with_state; intro s1b hs1b
  have h1b_mem : s1b.cpu.mem = s1.cpu.mem := by rw [hs1b]; rfl
  have h1b_os : s1b.cpu.os = s1.cpu.os := by rw [hs1b]; rfl
  have h1b_dev : s1b.dev = s1.dev := by rw [hs1b]
  refine fn_topk_scan_chunk_spec
    (cfgPtr := BitVec.ofNat 64 LLM_CFG_VADDR)
    (lmOutPtr := llmBssAddr P.L P.L.bundle.bss.lmOutScratchOff)
    (bufAddr := llmBssAddr P.L P.L.bundle.bss.topKBufOff)
    (retPc := pcAt 391) (candTok := c.vocabStart) (vocabCount := c.vocabCount) (topK := spec.topK)
    (acc := acc) hTopKPos haccLen hsorted hvalid (by have : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl; omega)
    (by have : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl; dsimp only [c]; omega)
    (fun i hi k hk j hj => by
      rw [llmBssAddr_add, llmBssAddr_add]
      exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
    (by rw [hs1b]; simp [h1r]) (by rw [hs1b]; rfl) (h1b_mem ▸ h1code)
    (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs1b]; simp [readReg64_writeReg64_gpr, h1_x19])
    (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
    (h1b_mem ▸ hCfg16.1) (by rw [h1b_mem]; exact hCfg16.2.1)
    (h1b_mem ▸ hCfg10.1) (by rw [h1b_mem]; exact hCfg10.2.1)
    (fun i hi => by rw [h1b_mem, llmBssAddr_add]; exact llmBss_canRead h1mem (by omega))
    (h1b_mem ▸ llmBss_canRead h1mem (by omega)) (h1b_mem ▸ llmBss_canWrite h1mem (by omega)) (h1b_mem ▸ h1_buf) ?_
  intro s2 h2r h2pc hf2' hOutUnch2' hos2' hdev2' h2reg hScan
  have hLogitsEq : memReadLmHeadLogits s1.cpu.mem (llmBssAddr P.L P.L.bundle.bss.lmOutScratchOff)
        c.vocabStart c.vocabCount =
      (unpackLmHeadChunkLogits (outSurfs.getD 0 #[]) c.vocabStart c.vocabCount).toList := by
    have hGetD : outSurfs.getD 0 #[] = outSurfs[0]'(by omega) := by
      simp [Array.getD, show 0 < outSurfs.size by omega]
    rw [hGetD]; exact memReadLmHeadLogits_eq_unpack hOut0Dim hLmOutMem1
  rw [h1b_mem, hLogitsEq] at hScan
  refine hcont s2 h2r h2pc (h1b_mem ▸ hf2')
    (fun a ha => (hOutUnch2' a fun j hj => by rw [llmBssAddr_add]; exact ha j hj).trans (by rw [h1b_mem]))
    (hos2'.trans h1b_os) (hdev2'.trans h1b_dev) ?_ hScan
  intro r hr1 hr2
  rw [h2reg r hr1, hs1b]
  have hne0 : r ≠ 0#5 := by intro h; subst h; simp at hr1
  have hne1 : r ≠ 1#5 := by intro h; subst h; simp at hr1
  have hne2 : r ≠ 2#5 := by intro h; subst h; simp at hr1
  have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
  have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
  simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31,
    beq_false_of_ne hne30, beq_false_of_ne hne2, beq_false_of_ne hne1, beq_false_of_ne hne0,
    Bool.false_eq_true, ↓reduceIte]

theorem dec_lm_loop_run {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {wBase : BitVec 64} {slotIdx : Nat} {xNormed : Machine.Surface UInt16}
    (_hs : slotIdx < spec.maxSlots)
    (hXNormD : SurfaceHasDims { c := spec.hiddenSize, h := 1, w := 1 } xNormed)
    (hXNormC : SurfaceClean xNormed)
    (rem : Nat) :
    ∀ {ci : Nat} {acc : List (UInt16 × TopKEntry)} {execsAcc : Nat}
      {s : VaneState} {tr : List VaneEffect},
      ci ≤ spec.lmHeadChunks.size →
      spec.lmHeadChunks.size - ci = rem →
      acc.length = spec.topK →
      TopKSorted acc →
      (∀ p ∈ acc, TopKEntryValid p) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 382 →
      LlmMemOk P.L ctx s.cpu.mem →
      WeightsMappedOk P.L s.cpu.mem wBase srv.bundleBytes.size →
      (∀ j < P.L.bundle.numProgs, isAneFd s.cpu.os (BitVec.ofNat 64 (5 + j)) = true) →
      (∀ j < P.L.bundle.numProgs,
        s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) = BitVec.ofNat 64 (5 + j)) →
      (∀ j (hj : j < P.L.bundle.numProgs),
        let vh := P.progVh j (P.progsLen.symm ▸ hj)
        ∃ prog : AneLoadedProg,
          s.dev.ane.slots (BitVec.ofNat 64 (5 + j)) = some (some prog) ∧
          prog.hwx = vh.hwx ∧ prog.info = vh.info ∧ prog.sections = vh.sections ∧
          verifyHwxTasksWithFootprints prog.hwx prog.info true = .ok (prog.summary, prog.fps)) →
      s.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.finalNormOutBssOff) P.L.bundle.bss.xDecBytes = surfaceToBytes xNormed →
      TopKBufMatches s.cpu.mem (llmBssAddr P.L P.L.bundle.bss.topKBufOff) acc →
      s.cpu.readReg64 (.gpr 16#5) = BitVec.ofNat 64 ci →
      s.cpu.readReg64 (.gpr 17#5) = llmRodataAddr (P.L.lmTableOff + 64 * ci) →
      s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR →
      s.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff →
      s.cpu.readReg64 (.gpr 22#5) = wBase →
      s.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff →
      s.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride) →
      (∀ outcome s' tr',
        runLmHeadChunksAux spec srv.execCounts xNormed ci acc execsAcc = some outcome →
        s'.cpu.status = .Running →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ a,
          (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
          (∀ j < 8 * spec.topK, a ≠ llmBssAddr P.L (P.L.bundle.bss.topKBufOff + j)) →
          (∀ off, P.L.bundle.bss.lmOutScratchOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        aneOpenCount tr' = aneOpenCount tr →
        aneLoadCount tr' = aneLoadCount tr →
        aneCloseCount tr' = aneCloseCount tr →
        (∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat ≤ 28 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        (match outcome with
         | .ok entries execsFin =>
           s'.cpu.pc = pcAt 398 ∧
           accelExecCount tr' + execsAcc = accelExecCount tr + execsFin ∧
           entries.size = spec.topK ∧
           ∃ finalAcc, finalAcc.length = spec.topK ∧ entries = (finalAcc.map Prod.snd).toArray ∧
             TopKBufMatches s'.cpu.mem (llmBssAddr P.L P.L.bundle.bss.topKBufOff) finalAcc
         | .nanFault stage off execsFin =>
           s'.cpu.pc = pcAt 446 ∧
           (s'.cpu.readReg64 .x1).truncate 32 = stage.toBitVec ∧
           (s'.cpu.readReg64 .x2).truncate 32 = off.toBitVec ∧
           accelExecCount tr' + execsAcc = accelExecCount tr + execsFin) →
        VaneServerStepReachesTrace .h17 done s' tr') →
      VaneServerStepReachesTrace .h17 done s tr := by
  have hOrd := llmBss_chain_order P.L
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hTopKGe := P.L.bssBounds.topKBuf_ge
  have hLmSzLt : spec.lmHeadChunks.size < 2 ^ 32 := by
    have hL := P.lmChunksLen
    have hPos : 0 < spec.lmHeadChunks.size := by
      have hne := specValid_lmHeadNonEmpty P.specValid
      cases hz : spec.lmHeadChunks.size with
      | zero => simp [Array.eq_empty_of_size_eq_zero hz] at hne
      | succ _ => exact Nat.succ_pos _
    have hAt := (P.L.lmChunkTable_at (spec.lmHeadChunks.size - 1) (by omega)).1
    rw [P.L.elfBytes_eq, baBytes_length, P.L.buf_size, llmChunkDescBytes_length] at hAt
    have hS1 : SEG0_VADDR + P.L.seg0Len ≤ P.L.seg1Vaddr := by rw [P.L.seg1Vaddr_eq]; exact alignUp_ge _ _
    omega
  have hFnOutInX : P.L.bundle.finalNormOutBssOff = P.L.bundle.bss.xBufAOff ∨
      P.L.bundle.finalNormOutBssOff = P.L.bundle.bss.xBufBOff := by
    have hFn := P.fnBound; dsimp only at hFn
    cases hsf : spec.finalNorm with
    | none =>
      rw [hsf] at hFn; rw [hFn.2.1]
      by_cases he : (spec.decodeChunks.size % 2 == 0) = true <;> simp [he]
    | some _ =>
      rw [hsf] at hFn; rcases hFn with ⟨_, _, hEq, _, _⟩
      rw [hEq]
      by_cases he : (spec.decodeChunks.size % 2 == 0) = true <;> simp [he]
  induction rem with
  | zero =>
    intro ci acc execsAcc s tr hciLe hrem haccLen hsorted hvalid hrun hpc hmem _ _ _ _ _ hbuf
      hx16 _ hx19 _ _ _ _ hcont
    have hciEq : ci = spec.lmHeadChunks.size := by omega
    subst hciEq
    have hcode := hmem.codeLoaded
    have hCfg52 := llmCfg_at hmem 52 (by decide) (by rw [P.L.cfg_fields_eq, P.lmChunksLen]; rfl)
    have hCondT : ConditionHolds .CS
        (AddWithCarry64 (BitVec.ofNat 64 spec.lmHeadChunks.size) (~~~(BitVec.ofNat 64 spec.lmHeadChunks.size)) true).2 = true := by
      rw [condHolds_hs_after_cmp64, decide_eq_true_eq]; exact Nat.le_refl _
    refine ls_ldr64 382 .x0 (.gpr 19#5) 0x1a0#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x1a0#64)
      (BitVec.ofNat 64 spec.lmHeadChunks.size) hrun hpc hcode (by simp [hx19]) hCfg52.1 hCfg52.2.1 ?_
    refine ls_cmpReg 383 (.gpr 16#5) .x0 (by simp [hrun]) rfl hcode ?_
    refine ls_bCond_true 384 398 .CS 0x38#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
            show (16#5 == 31#5) = false by decide, show (16#5 == 0#5) = false by decide,
            show (0#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx16]
          exact hCondT) ?_
    have hRunEq : runLmHeadChunksAux spec srv.execCounts xNormed spec.lmHeadChunks.size acc execsAcc =
        some (.ok (acc.map Prod.snd).toArray execsAcc) := by
      unfold runLmHeadChunksAux; simp
    refine hcont (.ok (acc.map Prod.snd).toArray execsAcc) _ tr hRunEq (by simp [hrun])
      (MemFramePreserved.refl _) (fun _ _ _ _ => rfl) rfl rfl rfl rfl rfl ?_ ?_
    · intro r hr1 hr2
      have hne0 : r ≠ 0#5 := by intro h; subst h; simp at hr1
      have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
      simp [readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hne0]
    · exact ⟨rfl, rfl, by simp [haccLen], acc, haccLen, rfl, hbuf⟩
  | succ rem' ih =>
    intro ci acc execsAcc s tr hciLe hrem haccLen hsorted hvalid hrun hpc hmem hwt hAneOpen hSlotFds hAneSlots
      hXNormMem hbuf hx16 hx17 hx19 hx20 hx22 hx23 hx26 hcont
    have hci : ci < spec.lmHeadChunks.size := by omega
    let c := spec.lmHeadChunks[ci]'hci
    let B := P.lmChunksBound ci hci
    -- Phase 1: run LM-head chunk chain (382..387)
    refine dec_lm_step_chunk hci hLmSzLt hXNormD hXNormC hrun hpc hmem hwt hAneOpen hSlotFds hAneSlots
      hXNormMem hx16 hx17 hx19 hx20 hx22 hx23 hx26 ?_
    intro outSurfs s1 tr1 hEvalOk hOutSz hOut0Dim hLmOutMem1 h1r h1pc hf1 h1_unch hos1 hdev1 hEx1 hOp1 hLd1 hCl1 h1reg
    have h1mem := llmMemOk_of_frame hmem hf1
    have h1wt := weightsMappedOk_of_frame hwt hf1
    have h1_buf : TopKBufMatches s1.cpu.mem (llmBssAddr P.L P.L.bundle.bss.topKBufOff) acc := by
      intro i hi
      have hEq8 : ∀ k < 8, s1.cpu.mem.read8 (llmBssAddr P.L P.L.bundle.bss.topKBufOff + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k) =
          s.cpu.mem.read8 (llmBssAddr P.L P.L.bundle.bss.topKBufOff + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 k) := fun k hk => by
        rw [llmBssAddr_add, llmBssAddr_add]
        exact h1_unch _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun off ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      exact topKSlotAt_of_read8_eq hEq8 (hbuf i hi)
    -- Phase 2: scan chunk logits into Top-K buffer (387..391)
    refine dec_lm_step_scan hci hOutSz hOut0Dim hLmOutMem1 haccLen hsorted hvalid h1r h1pc h1mem h1_buf
      (by rw [h1reg 17#5 (by decide) (by decide), hx17])
      (by rw [h1reg 19#5 (by decide) (by decide), hx19]) ?_
    intro s2 h2r h2pc hf2 hOutUnch2 hos2 hdev2 h2reg hScan
    have h2mem := llmMemOk_of_frame h1mem hf2
    have h2code := h2mem.codeLoaded
    have h2wt := weightsMappedOk_of_frame h1wt hf2
    have h2_reg_eq : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
        s2.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 =>
      (h2reg r hr1 hr2).trans (h1reg r hr1 hr2)
    have hExecStepEq : srv.execCounts.lmHeadSteps.getD ci 0 = B.plan.stages.size := P.lmStepsEq ci hci
    have hRunUnfold : runLmHeadChunksAux spec srv.execCounts xNormed ci acc execsAcc =
        match exactTopKStepList acc (unpackLmHeadChunkLogits (outSurfs.getD 0 #[]) c.vocabStart c.vocabCount).toList with
        | .error badTok => some (.nanFault LLM_FAULT_STAGE_LM_HEAD badTok (execsAcc + B.plan.stages.size))
        | .ok acc' => runLmHeadChunksAux spec srv.execCounts xNormed (ci + 1) acc' (execsAcc + B.plan.stages.size) := by
      conv => lhs; unfold runLmHeadChunksAux
      simp only [hci, ↓reduceDIte]
      change (match evalOnnxBytes c.rawOnnx spec.compileOpts #[xNormed] with
        | .error _ => none
        | .ok outs =>
          if outs.size != 1 then none
          else match exactTopKStepList acc (unpackLmHeadChunkLogits (outs.getD 0 #[]) c.vocabStart c.vocabCount).toList with
            | .error badTok => some (LmHeadOutcome.nanFault LLM_FAULT_STAGE_LM_HEAD badTok (execsAcc + srv.execCounts.lmHeadSteps.getD ci 0))
            | .ok acc' => runLmHeadChunksAux spec srv.execCounts xNormed (ci + 1) acc' (execsAcc + srv.execCounts.lmHeadSteps.getD ci 0)) = _
      rw [hEvalOk, hExecStepEq]; simp [hOutSz]
    cases hStep : exactTopKStepList acc (unpackLmHeadChunkLogits (outSurfs.getD 0 #[]) c.vocabStart c.vocabCount).toList with
    | error badTok =>
      rw [hStep] at hScan; rcases hScan with ⟨h2_x0, h2_x1⟩
      have hRunFin : runLmHeadChunksAux spec srv.execCounts xNormed ci acc execsAcc =
          some (.nanFault LLM_FAULT_STAGE_LM_HEAD badTok (execsAcc + B.plan.stages.size)) := by
        rw [hRunUnfold, hStep]
      refine ls_cbnz_true 391 395 .x0 0x10#64 h2r h2pc h2code (by rw [h2_x0]; decide) ?_
      refine ls_movReg 395 .x2 .x1 (badTok.toBitVec.zeroExtend 64) (by simp [h2r]) rfl h2code (by simp [h2_x1]) ?_
      refine ls_movn 396 .x1 0#16 0 0xffffffffffffffff#64 (by simp [h2r]) rfl h2code ?_
      refine ls_b 397 446 0xc4#64 (by simp [h2r]) rfl h2code ?_
      refine hcont (.nanFault LLM_FAULT_STAGE_LM_HEAD badTok (execsAcc + B.plan.stages.size)) _ tr1 hRunFin
        (by simp [h2r]) (hf1.trans hf2)
        (fun a haLA haTk haLm => by
          change s2.cpu.mem.read8 a = s.cpu.mem.read8 a
          rw [hOutUnch2 a haTk]; exact h1_unch a haLA haLm)
        (hos2.trans hos1) (hdev2.trans hdev1) hOp1 hLd1 hCl1 ?_ ?_
      · intro r hr1 hr2
        have hne1 : r ≠ 1#5 := by intro h; subst h; simp at hr1
        have hne2 : r ≠ 2#5 := by intro h; subst h; simp at hr1
        have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
        simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31,
          beq_false_of_ne hne1, beq_false_of_ne hne2, Bool.false_eq_true, ↓reduceIte]
        exact h2_reg_eq r (by omega) hr2
      · refine ⟨rfl, ?_, ?_, by dsimp only [B]; omega⟩
        · simp [readReg64_writeReg64_gpr]; rfl
        · simp [readReg64_writeReg64_gpr]
    | ok acc' =>
      rw [hStep] at hScan; rcases hScan with ⟨h2_x0, h2_buf'⟩
      obtain ⟨hLen', hSort', hVal'⟩ := exactTopKStepList_preserves acc _ hsorted hvalid hStep
      refine ls_cbnz_false 391 .x0 0x10#64 h2r h2pc h2code h2_x0 ?_
      refine ls_addImm 392 (.gpr 16#5) (.gpr 16#5) 1#12 false (BitVec.ofNat 64 (ci + 1)) (by simp [h2r]) rfl h2code
        (by simp only [setPC_readReg64, Bool.false_eq_true, ↓reduceIte]
            rw [h2_reg_eq 16#5 (by decide) (by decide), hx16,
              show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_pack]) ?_
      refine ls_addImm 393 (.gpr 17#5) (.gpr 17#5) 64#12 false (llmRodataAddr (P.L.lmTableOff + 64 * (ci + 1)))
        (by simp [h2r]) rfl h2code
        (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
              show (17#5 == 31#5) = false by decide, show (17#5 == 16#5) = false by decide,
              Bool.false_eq_true, ↓reduceIte, h2_reg_eq 17#5 (by decide) (by decide), hx17,
              show BitVec.zeroExtend 64 64#12 = BitVec.ofNat 64 64 from rfl]
            rw [llmRodataAddr_add]; exact congrArg llmRodataAddr (by omega)) ?_
      refine ls_b 394 382 0xffffffffffffffd0#64 (by simp [h2r]) rfl h2code ?_
      apply srv_with_state; intro s3 hs3
      have h3_mem : s3.cpu.mem = s2.cpu.mem := by rw [hs3]; rfl
      have h3_os : s3.cpu.os = s.cpu.os := by rw [hs3]; exact hos2.trans hos1
      have h3_dev : s3.dev = s.dev := by rw [hs3]; exact hdev2.trans hdev1
      have h3_reg_hi : ∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat ≤ 28 →
          s3.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => by
        rw [hs3]
        have hne16 : r ≠ 16#5 := by intro h; subst h; simp at hr1
        have hne17 : r ≠ 17#5 := by intro h; subst h; simp at hr1
        have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
        simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31,
          beq_false_of_ne hne17, beq_false_of_ne hne16, Bool.false_eq_true, ↓reduceIte]
        exact h2_reg_eq r (by omega) hr2
      have h3_slotFds : ∀ j < P.L.bundle.numProgs,
          s3.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) = BitVec.ofNat 64 (5 + j) := by
        intro j hj; rw [h3_mem, ← hSlotFds j hj]
        refine read64_eq_of_read8 fun k hk => ?_
        rw [llmBssAddr_add, hOutUnch2 _ fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)]
        exact h1_unch _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun off ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      have h3_xNormMem : s3.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.finalNormOutBssOff) P.L.bundle.bss.xDecBytes =
          surfaceToBytes xNormed := by
        rw [h3_mem, ← hXNormMem]
        apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
        intro k hk1 _; have hk : k < P.L.bundle.bss.xDecBytes := by rw [readBytes_len] at hk1; exact hk1
        rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
        have hxB := P.L.bssBounds.xDec_le_xBuf
        have hInX : P.L.bundle.bss.xBufAOff ≤ P.L.bundle.finalNormOutBssOff + k ∧
            P.L.bundle.finalNormOutBssOff + k < P.L.bundle.bss.cosScratchOff := by
          rcases hFnOutInX with hEq | hEq <;> rw [hEq] <;> omega
        rw [hOutUnch2 _ fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)]
        exact h1_unch _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun off ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      refine ih (ci := ci + 1) (acc := acc') (execsAcc := execsAcc + B.plan.stages.size) (s := s3) (tr := tr1)
        (by omega) (by omega) (hLen'.trans haccLen) hSort' hVal'
        (by rw [hs3]; simp [h2r]) (by rw [hs3]; rfl) (h3_mem ▸ h2mem) (h3_mem ▸ h2wt)
        (by rw [h3_os]; exact hAneOpen) h3_slotFds (by rw [h3_dev]; exact hAneSlots)
        h3_xNormMem (h3_mem ▸ h2_buf')
        (by rw [hs3]; simp [readReg64_writeReg64_gpr])
        (by rw [hs3]; simp [readReg64_writeReg64_gpr])
        (by rw [h3_reg_hi 19#5 (by decide) (by decide), hx19])
        (by rw [h3_reg_hi 20#5 (by decide) (by decide), hx20])
        (by rw [h3_reg_hi 22#5 (by decide) (by decide), hx22])
        (by rw [h3_reg_hi 23#5 (by decide) (by decide), hx23])
        (by rw [h3_reg_hi 26#5 (by decide) (by decide), hx26]) ?_
      intro outcome s' tr' hRunNext hrun' hf' hUnch' hos' hdev' hOp' hLd' hCl' hreg' hOut'
      have hRunCur : runLmHeadChunksAux spec srv.execCounts xNormed ci acc execsAcc = some outcome := by
        rw [hRunUnfold, hStep]; exact hRunNext
      refine hcont outcome s' tr' hRunCur hrun' (hf1.trans (hf2.trans (h3_mem ▸ hf')))
        (fun a haLA haTk haLm => by
          rw [hUnch' a haLA haTk haLm, h3_mem, hOutUnch2 a haTk]
          exact h1_unch a haLA haLm)
        (hos'.trans h3_os) (hdev'.trans h3_dev) (hOp'.trans hOp1) (hLd'.trans hLd1) (hCl'.trans hCl1)
        (fun r hr1 hr2 => (hreg' r hr1 hr2).trans (h3_reg_hi r hr1 hr2)) ?_
      cases outcome with
      | ok entries execsFin =>
        rcases hOut' with ⟨hpc', hEx', h1, h2⟩
        exact ⟨hpc', by dsimp only [B] at *; omega, h1, h2⟩
      | nanFault stage off execsFin =>
        rcases hOut' with ⟨hpc', hx1', hx2', hEx'⟩
        exact ⟨hpc', hx1', hx2', by dsimp only [B] at *; omega⟩

private theorem dec_copy_topk_step {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {rem' : Nat} {s : VaneState} {tr : List VaneEffect} {srcAddr dstAddr : BitVec 64}
    {e : TopKEntry}
    (hremLt : rem' + 1 < 2 ^ 64)
    (hDisj : ∀ i < 8, ∀ j < 8, srcAddr + BitVec.ofNat 64 i ≠ dstAddr + BitVec.ofNat 64 j)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 415)
    (hcode : LlmCodeLoaded s.cpu.mem)
    (hx10 : s.cpu.readReg64 .x10 = BitVec.ofNat 64 (rem' + 1))
    (hx11 : s.cpu.readReg64 .x11 = srcAddr)
    (hx12 : s.cpu.readReg64 .x12 = dstAddr)
    (hcr8 : s.cpu.mem.canRead srcAddr 8 = true)
    (hcw8 : s.cpu.mem.canWrite dstAddr 8 = true)
    (hSrcTok : s.cpu.mem.read32 srcAddr = e.tokenId.toBitVec)
    (hSrcLogit : s.cpu.mem.read16 (srcAddr + 4#64) = e.logitFp16.toBitVec)
    (hcont : ∀ s1,
      s1.cpu.status = .Running →
      s1.cpu.pc = pcAt 415 →
      s1.cpu.mem = (s.cpu.mem.write32 dstAddr e.tokenId.toBitVec).write16 (dstAddr + 4#64) e.logitFp16.toBitVec →
      MemFramePreserved s.cpu.mem s1.cpu.mem →
      s1.cpu.os = s.cpu.os →
      s1.dev = s.dev →
      s1.cpu.readReg64 .x10 = BitVec.ofNat 64 rem' →
      s1.cpu.readReg64 .x11 = srcAddr + 8#64 →
      s1.cpu.readReg64 .x12 = dstAddr + 8#64 →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s1 tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hne0 : BitVec.ofNat 64 (rem' + 1) ≠ 0#64 := by
    intro h; have := congrArg BitVec.toNat h
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hremLt] at this; simp at this
  have hcr4 := (canRead_split_add (a := 4) (b := 4) hcr8).1
  have hcr2 := (canRead_split_add (a := 2) (b := 2) (canRead_split_add (a := 4) (b := 4) hcr8).2).1
  have hcw4 := (canWrite_split_add (a := 4) (b := 4) hcw8).1
  have hcw2 := (canWrite_split_add (a := 2) (b := 2) (canWrite_split_add (a := 4) (b := 4) hcw8).2).1
  refine ls_cbz_false 415 .x10 0x24#64 hrun hpc hcode (by rw [hx10]; exact hne0) ?_
  refine ls_ldr32 416 .x13 .x11 0#64 srcAddr e.tokenId.toBitVec (by simp [hrun]) rfl hcode
    (by simp [hx11]) hcr4 hSrcTok ?_
  refine ls_str32 417 .x13 .x12 0#64 dstAddr e.tokenId.toBitVec (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hx12]) (by simp [readReg64_writeReg64_gpr]) hcw4 ?_
  have hf1 := memFramePreserved_write32 (m := s.cpu.mem) (addr := dstAddr) e.tokenId.toBitVec hcw4
  have hcode1 := hf1.codeLoaded hcode
  have hRead16_1 : (s.cpu.mem.write32 dstAddr e.tokenId.toBitVec).read16 (srcAddr + 4#64) = e.logitFp16.toBitVec := by
    rw [← hSrcLogit]; refine read16_eq_of_read8 fun k hk => ?_
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat_eq]
    exact read8_write32_ne _ _ (fun j hj => hDisj (4 + k) (by omega) j (by omega))
  refine ls_ldrh 418 .x13 .x11 4#64 (srcAddr + 4#64) e.logitFp16.toBitVec (by simp [hrun]) rfl hcode1
    (by simp [readReg64_writeReg64_gpr, hx11]) (hf1.canRead hcr2) hRead16_1 ?_
  refine ls_strh 419 .x13 .x12 4#64 (dstAddr + 4#64) e.logitFp16.toBitVec (by simp [hrun]) rfl hcode1
    (by simp [readReg64_writeReg64_gpr, hx12]) (by simp [readReg64_writeReg64_gpr]) (hf1.canWrite hcw2) ?_
  have hf2 := memFramePreserved_write16 (m := s.cpu.mem.write32 dstAddr e.tokenId.toBitVec) (addr := dstAddr + 4#64) e.logitFp16.toBitVec (hf1.canWrite hcw2)
  have hf12 := hf1.trans hf2; have hcode2 := hf12.codeLoaded hcode
  refine ls_addImm 420 .x11 .x11 8#12 false (srcAddr + 8#64) (by simp [hrun]) rfl hcode2
    (by simp [readReg64_writeReg64_gpr, hx11]) ?_
  refine ls_addImm 421 .x12 .x12 8#12 false (dstAddr + 8#64) (by simp [hrun]) rfl hcode2
    (by simp [readReg64_writeReg64_gpr, hx12]) ?_
  refine ls_subImm 422 .x10 .x10 1#12 false (BitVec.ofNat 64 rem') (by simp [hrun]) rfl hcode2
    (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          show (10#5 == 31#5) = false by decide, show (10#5 == 12#5) = false by decide,
          show (10#5 == 11#5) = false by decide, show (10#5 == 13#5) = false by decide,
          Bool.false_eq_true, ↓reduceIte, setMem_readReg64, hx10,
          show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
        rw [bv64_sub_ofNat (by omega) hremLt]; congr 1) ?_
  refine ls_b 423 415 0xffffffffffffffe0#64 (by simp [hrun]) rfl hcode2 ?_
  apply srv_with_state; intro s1 hs1
  have h1_mem : s1.cpu.mem = (s.cpu.mem.write32 dstAddr e.tokenId.toBitVec).write16 (dstAddr + 4#64) e.logitFp16.toBitVec := by
    rw [hs1]; rfl
  refine hcont s1 (by rw [hs1]; simp [hrun]) (by rw [hs1]; rfl) h1_mem (h1_mem ▸ hf12)
    (by rw [hs1]; rfl) (by rw [hs1])
    (by rw [hs1]; simp [readReg64_writeReg64_gpr])
    (by rw [hs1]; simp [readReg64_writeReg64_gpr])
    (by rw [hs1]; simp [readReg64_writeReg64_gpr]) ?_
  intro r hr1 hr2
  rw [hs1]
  have hne := reg_ne_of_range hr1 hr2
  simp [readReg64_writeReg64_gpr,
    beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
    beq_false_of_ne (hne 13 (Or.inl (by omega)) (by omega)),
    beq_false_of_ne (hne 12 (Or.inl (by omega)) (by omega)),
    beq_false_of_ne (hne 11 (Or.inl (by omega)) (by omega)),
    beq_false_of_ne (hne 10 (Or.inl (by omega)) (by omega))]

private theorem dec_copy_topk_entry0 {m m1 m' : Arm64.Memory} {dstAddr : BitVec 64} {rem' : Nat} {e : TopKEntry}
    (h8Lt : 8 * (rem' + 1) < 2 ^ 64)
    (h1_mem : m1 = (m.write32 dstAddr e.tokenId.toBitVec).write16 (dstAddr + 4#64) e.logitFp16.toBitVec)
    (hzero : ∀ j < 8 * (rem' + 1), m.read8 (dstAddr + BitVec.ofNat 64 j) = 0#8)
    (hout' : ∀ a, (∀ j < 8 * rem', a ≠ dstAddr + 8#64 + BitVec.ofNat 64 j) → m'.read8 a = m1.read8 a) :
    m'.read32 dstAddr = e.tokenId.toBitVec ∧
    m'.read16 (dstAddr + 4#64) = e.logitFp16.toBitVec ∧
    m'.read16 (dstAddr + 6#64) = 0#16 := by
  have hEq0 : ∀ k < 8, m'.read8 (dstAddr + BitVec.ofNat 64 k) = m1.read8 (dstAddr + BitVec.ofNat 64 k) := fun k hk =>
    hout' _ fun j hj => by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq]
      exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
  refine ⟨?_, ?_, ?_⟩
  · rw [read32_eq_of_read8 (fun k hk => hEq0 k (by omega)), h1_mem]
    have h32 : ((m.write32 dstAddr e.tokenId.toBitVec).write16 (dstAddr + 4#64) e.logitFp16.toBitVec).read32 dstAddr =
        (m.write32 dstAddr e.tokenId.toBitVec).read32 dstAddr :=
      read32_eq_of_read8 fun k hk => read8_write16_ne _ _ fun j hj => by
        rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat_eq]
        exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
    rw [h32, read32_write32_self]
  · rw [read16_eq_of_read8 (m2 := m1) (fun k hk => by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat_eq]; exact hEq0 (4 + k) (by omega)), h1_mem]
    exact read16_write16_self _ _ _
  · rw [read16_eq_of_read8 (m2 := m1) (fun k hk => by rw [show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, bv64_add_ofNat_eq]; exact hEq0 (6 + k) (by omega)), h1_mem]
    unfold Mem.read16
    have hb : ∀ k < 2, ((m.write32 dstAddr e.tokenId.toBitVec).write16 (dstAddr + 4#64) e.logitFp16.toBitVec).read8
        (dstAddr + 6#64 + BitVec.ofNat 64 k) = 0#8 := fun k hk => by
      rw [show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, bv64_add_ofNat_eq,
          read8_write16_ne _ _ (fun j hj => by
            rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat_eq]
            exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)),
          read8_write32_ne _ _ (fun j hj => bv64_add_ne_of_lt (by omega) (by omega) (by omega))]
      exact hzero (6 + k) (by omega)
    rw [hb 0 (by omega), hb 1 (by omega)]; rfl

theorem dec_copy_topk_loop_run {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (rem : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {srcAddr dstAddr : BitVec 64}
      {acc : List (UInt16 × TopKEntry)},
      ∀ (haccLen : acc.length = rem),
      rem < 2 ^ 64 →
      8 * rem < 2 ^ 64 →
      (∀ i < 8 * rem, ∀ j < 8 * rem, srcAddr + BitVec.ofNat 64 i ≠ dstAddr + BitVec.ofNat 64 j) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 415 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x10 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 .x11 = srcAddr →
      s.cpu.readReg64 .x12 = dstAddr →
      s.cpu.mem.canRead srcAddr (8 * rem) = true →
      s.cpu.mem.canWrite dstAddr (8 * rem) = true →
      TopKBufMatches s.cpu.mem srcAddr acc →
      (∀ j < 8 * rem, s.cpu.mem.read8 (dstAddr + BitVec.ofNat 64 j) = 0#8) →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = pcAt 424 →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ i (hi : i < rem),
          let e := (acc[i]'(haccLen.symm ▸ hi)).2
          s'.cpu.mem.read32 (dstAddr + BitVec.ofNat 64 (8 * i)) = e.tokenId.toBitVec ∧
          s'.cpu.mem.read16 (dstAddr + BitVec.ofNat 64 (8 * i + 4)) = e.logitFp16.toBitVec ∧
          s'.cpu.mem.read16 (dstAddr + BitVec.ofNat 64 (8 * i + 6)) = 0#16) →
        (∀ a, (∀ j < 8 * rem, a ≠ dstAddr + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction rem with
  | zero =>
    intro s tr srcAddr dstAddr acc _ _ _ _ hrun hpc hcode hx10 _ _ _ _ _ _ hcont
    refine ls_cbz_true 415 424 .x10 0x24#64 hrun hpc hcode hx10 ?_
    refine hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun _ hi => absurd hi (Nat.not_lt_zero _)) (fun _ _ => rfl) rfl rfl (fun _ _ _ => rfl)
  | succ rem' ih =>
    intro s tr srcAddr dstAddr acc haccLen hremLt h8Lt hDisj hrun hpc hcode hx10 hx11 hx12 hcr hcw hbuf hzero hcont
    cases acc with
    | nil => simp at haccLen
    | cons p rest =>
      have hRestLen : rest.length = rem' := by simp at haccLen; exact haccLen
      have hcrSplit := canRead_split_add (a := 8) (b := 8 * rem') (by rw [show 8 + 8 * rem' = 8 * (rem' + 1) by omega]; exact hcr)
      have hcwSplit := canWrite_split_add (a := 8) (b := 8 * rem') (by rw [show 8 + 8 * rem' = 8 * (rem' + 1) by omega]; exact hcw)
      have hp0 := hbuf 0 (by simp)
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at hp0
      refine dec_copy_topk_step hremLt (fun i hi j hj => hDisj i (by omega) j (by omega))
        hrun hpc hcode hx10 hx11 hx12 hcrSplit.1 hcwSplit.1 hp0.1 hp0.2.1 ?_
      intro s1 h1r h1pc h1_mem hf1 hos1 hdev1 h1_x10 h1_x11 h1_x12 h1reg
      have h1_buf : TopKBufMatches s1.cpu.mem (srcAddr + 8#64) rest := by
        intro i hi
        have hOld := hbuf (i + 1) (by simp [hRestLen] at hi ⊢; omega)
        have hAddr : srcAddr + 8#64 + BitVec.ofNat 64 (8 * i) = srcAddr + BitVec.ofNat 64 (8 * (i + 1)) := by
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq]; congr 2; omega
        rw [hAddr]
        refine topKSlotAt_of_read8_eq (fun k hk => ?_) (by simpa using hOld)
        rw [h1_mem, bv64_add_ofNat_eq,
            read8_write16_ne _ _ (fun j hj => by
              rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat_eq]
              exact hDisj (8 * (i + 1) + k) (by omega) (4 + j) (by omega)),
            read8_write32_ne _ _ (fun j hj => hDisj (8 * (i + 1) + k) (by omega) j (by omega))]
      have h1_zero : ∀ j < 8 * rem', s1.cpu.mem.read8 (dstAddr + 8#64 + BitVec.ofNat 64 j) = 0#8 := fun j hj => by
        rw [h1_mem, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq,
            read8_write16_ne _ _ (fun b hb => by
              rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat_eq]
              exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)),
            read8_write32_ne _ _ (fun b hb => bv64_add_ne_of_lt (by omega) (by omega) (by omega))]
        exact hzero (8 + j) (by omega)
      refine ih (s := s1) (srcAddr := srcAddr + 8#64) (dstAddr := dstAddr + 8#64) (acc := rest)
        hRestLen (by omega) (by omega)
        (fun i hi j hj => by
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq, bv64_add_ofNat_eq]
          exact hDisj (8 + i) (by omega) (8 + j) (by omega))
        h1r h1pc (hf1.codeLoaded hcode) h1_x10 h1_x11 h1_x12
        (hf1.canRead hcrSplit.2) (hf1.canWrite hcwSplit.2) h1_buf h1_zero ?_
      intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
      refine hcont s' hrun' hpc' (hf1.trans hf') ?_ ?_ (hos'.trans hos1) (hdev'.trans hdev1)
        (fun r hr1 hr2 => (hreg' r hr1 hr2).trans (h1reg r hr1 hr2))
      · intro i hi
        cases i with
        | zero =>
          dsimp only [List.getElem_cons_zero, Nat.mul_zero, Nat.zero_add]
          rw [show dstAddr + BitVec.ofNat 64 0 = dstAddr by simp]
          exact dec_copy_topk_entry0 h8Lt h1_mem hzero hout'
        | succ i' =>
          have hV := hvals' i' (by omega)
          have hA : ∀ c : Nat, dstAddr + BitVec.ofNat 64 (8 * (i' + 1) + c) = dstAddr + 8#64 + BitVec.ofNat 64 (8 * i' + c) := fun c => by
            rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq]; congr 2; omega
          have hA0 : dstAddr + BitVec.ofNat 64 (8 * (i' + 1)) = dstAddr + 8#64 + BitVec.ofNat 64 (8 * i') := by simpa using hA 0
          simpa [hA0, hA 4, hA 6] using hV
      · intro a ha
        rw [hout' a fun j hj => by
              rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq]
              exact ha (8 + j) (by omega),
            h1_mem,
            read8_write16_ne _ _ (fun j hj => by
              rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat_eq]
              exact ha (4 + j) (by omega)),
            read8_write32_ne _ _ (fun j hj => ha j (by omega))]

end Vane.Proofs.Elf.LlmDecodeItem
