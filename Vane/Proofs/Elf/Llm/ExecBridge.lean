module


import all Vane.Proofs.Elf.Llm.StepRules
import all Vane.Elf.LlmBundle
import Vane.Proofs.Elf.Llm.Inv
import Vane.Proofs.Elf.Core.StepRules

public import Vane.Proofs.Elf.Llm.ExecBridgeHelpers

import Vane.Proofs.Elf.Llm.ExecBridgeDesc
import Vane.Proofs.Elf.Llm.ExecBridgeStep
public import Vane.Proofs.Elf.Llm.LeafLoopsMem
import Vane.Proofs.Elf.Llm.ExecBridgeStage

public section

/-! Top-level `fn_run_chunk_chain_spec` for `Vane.Proofs.Elf.LlmExecBridge`; all supporting witnesses and loop proofs live in the `LlmExecBridge*` sub-modules. -/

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
-- 5. Top-Level `fn_run_chunk_chain_spec` (`pcAt 673 → retPc`)
-- ============================================================================

/-- Universal specification of `fn_run_chunk_chain` (`pcAt 673 → retPc`), polymorphic over any
    compiled LLM chunk (`LlmChunkBound`).
    Executes all `B.plan.stages.size` ANE stages, copies all logical outputs into `dstOffs`,
    matches `evalOnnxBytes rawOnnx spec.compileOpts frame = .ok outSurfs`, increments
    `accelExecCount` by `B.plan.stages.size`, and leaves every other `.bss` region, KV slot,
    `SHM_SLOT`, `os`, `dev`, and `x16..x28` completely untouched. -/
theorem fn_run_chunk_chain_spec {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {rawOnnx : ByteArray} {expIn expOut : Array (Nat × Nat × Nat)}
    {graphInLocs : Array (Nat × Nat × Nat)} {dstOffs : List (Nat × Nat)}
    {xOutBssOff startIdx count : Nat} {rd : LlmChunkRodataInfo}
    (B : LlmChunkBound P.L P.progsLen P.progVh rawOnnx expIn expOut graphInLocs dstOffs xOutBssOff startIdx count rd)
    {chunkDescOff kvSlotOff : Nat} {wBase retPc : BitVec 64}
    {frame : Array (Surface UInt16)} {s : VaneState} {tr : List VaneEffect}
    (hDescAt : BytesAt srv.elfBytes chunkDescOff (llmChunkDescBytes P.L.seg1Vaddr rd))
    (hInLocs : LlmGraphInLocsValid P.L kvSlotOff graphInLocs)
    (hInLocsSz : graphInLocs.size = B.compiled.vc.part.inputs.size)
    (hDstValid : LlmDstOffsValid P.L dstOffs)
    (hDimsIn : SurfacesHaveDims (expIn.toList.map fun t => { c := t.1, h := t.2.1, w := t.2.2 }) frame)
    (hNN : InputsNonNaN frame)
    (hNorm : InputsNeNorm frame)
    (hInputsMem : ∀ gi (hgi : gi < B.compiled.vc.part.inputs.size),
      let (bk, off, sz) := graphInLocs[gi]'(hInLocsSz.symm ▸ hgi)
      s.cpu.mem.readBytes (llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) bk off) sz =
        surfaceToBytes (frame[gi]'(by rcases hDimsIn with ⟨hSz, _⟩; simp at hSz; have := B.compiled.hPartInSz; omega)))
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 673)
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
    (hx0 : s.cpu.readReg64 .x0 = llmRodataAddr chunkDescOff)
    (hx20 : s.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff)
    (hx22 : s.cpu.readReg64 (.gpr 22#5) = wBase)
    (hx23 : s.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff)
    (hx26 : s.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L kvSlotOff)
    (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hcont : ∀ outSurfs s' tr',
      evalOnnxBytes rawOnnx spec.compileOpts frame = .ok outSurfs →
      s'.cpu.status = .Running →
      s'.cpu.pc = retPc →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      (∃ hLen : dstOffs.length = outSurfs.size,
        ∀ oi (hoi : oi < dstOffs.length),
          let (dstOff, expSz) := dstOffs[oi]'hoi
          s'.cpu.mem.readBytes (llmBssAddr P.L dstOff) expSz = surfaceToBytes (outSurfs[oi]'(hLen ▸ hoi))) →
      (∀ a,
        (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        (∀ k < B.scratchBytes, a ≠ llmBssAddr P.L (P.L.bundle.bss.stageScratchOff + k)) →
        (∀ p ∈ dstOffs, ∀ k < p.2, a ≠ llmBssAddr P.L (p.1 + k)) →
        s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      accelExecCount tr' = accelExecCount tr + B.plan.stages.size →
      aneOpenCount tr' = aneOpenCount tr →
      aneLoadCount tr' = aneLoadCount tr →
      aneCloseCount tr' = aneCloseCount tr →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s' tr') :
    VaneServerStepReachesTrace .h17 done s tr := by
  obtain ⟨outSurfs, hEvalOk, ⟨W⟩⟩ := llmBuildChunkExecWitness B hDimsIn hNN hNorm
  have hcode := hmem.codeLoaded
  have hChRd := llmChunkDesc_read64s hmem hDescAt
  have hNumStepsEq : rd.numSteps = B.plan.stages.size := B.hRodata.1.trans B.hStepsLen
  -- Steps 673..676: mov x29, x30; mov x6, x0; ldr x7, [x6,#0]; ldr x15, [x6,#8]
  refine ls_movReg 673 (.gpr 29#5) (.gpr 30#5) retPc hrun hpc hcode hlr ?_
  refine ls_movReg 674 .x6 .x0 (llmRodataAddr chunkDescOff) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hx0]) ?_
  refine ls_ldr64 675 .x7 .x6 0#64 (llmRodataAddr chunkDescOff) (llmRodataAddr rd.stepTableOff)
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr]) hChRd.1.1 hChRd.1.2.1 ?_
  refine ls_ldr64 676 (.gpr 15#5) .x6 8#64 (llmRodataAddr chunkDescOff + 8#64) (BitVec.ofNat 64 rd.numSteps)
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr]) hChRd.2.1.1 hChRd.2.1.2.1 ?_
  -- Initial `LlmStageMemInv` at stage 0
  have hInv0 : LlmStageMemInv P B wBase kvSlotOff frame (W.finalStageOuts.extract 0 0) 0 s.cpu.mem := {
    frameSz := W.frameSz
    inLocsSz := hInLocsSz
    inputsInMem := fun gi hgi => hInputsMem gi hgi
    prevSz := by simp
    prevStages := fun _ hk => by omega
  }
  -- Run `chunk_step_loop` (677 → 736)
  refine chunk_step_loop_run B W hInLocs B.plan.stages.size 0 _ tr (by omega)
    (by simp [hrun]) rfl hmem hwt hInv0 hAneOpen hSlotFds hAneSlots
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, hNumStepsEq])
    (by simp [readReg64_writeReg64_gpr, hx20])
    (by simp [readReg64_writeReg64_gpr, hx22])
    (by simp [readReg64_writeReg64_gpr, hx23])
    (by simp [readReg64_writeReg64_gpr, hx26]) ?_
  intro s1 tr1 h1r h1pc hf1 hInv1 hOut1 hos1 hdev1 hEx1 hOp1 hLd1 hCl1 h1reg
  have h1mem := llmMemOk_of_frame hmem hf1
  have h1code := h1mem.codeLoaded
  have h1_x6 : s1.cpu.readReg64 .x6 = llmRodataAddr chunkDescOff := by
    rw [h1reg 6#5 (Or.inl rfl)]; simp [readReg64_writeReg64_gpr]
  have h1_x29 : s1.cpu.readReg64 (.gpr 29#5) = retPc := by
    rw [h1reg 29#5 (Or.inr (by decide))]; simp [readReg64_writeReg64_gpr]
  have h1_rd2 := hChRd.2.2.1.of_frame hf1
  have h1_rd3 := hChRd.2.2.2.of_frame hf1
  -- Steps 736..737: ldr x3, [x6,#16]; ldr x4, [x6,#24]
  refine ls_ldr64 736 .x3 .x6 16#64 (llmRodataAddr chunkDescOff + 16#64)
    (if rd.outCopyCount == 0 then 0#64 else llmRodataAddr rd.outCopyTableOff)
    h1r h1pc h1code (by simp [h1_x6]) h1_rd2.1 h1_rd2.2.1 ?_
  refine ls_ldr64 737 .x4 .x6 24#64 (llmRodataAddr chunkDescOff + 24#64) (BitVec.ofNat 64 rd.outCopyCount)
    (by simp [h1r]) rfl h1code (by simp [readReg64_writeReg64_gpr, h1_x6]) h1_rd3.1 h1_rd3.2.1 ?_
  -- Establish `chunk_outcopy_loop_run` preconditions from `B.hOutCopiesMatch` and `hDstValid`
  rcases B.hRodata with ⟨_, _, hRdOcCnt, hOcEq, _, _, _, _⟩
  have hOutCpsProps :
      (∀ cp ∈ B.execPlan.outCopies,
        cp.srcBaseKind = LLM_BASE_BSS ∧ cp.byteLen % 8 = 0 ∧
        P.L.bundle.bss.xBufAOff ≤ cp.dstBssOff ∧ cp.dstBssOff + cp.byteLen ≤ P.L.bundle.bss.stageScratchOff ∧
        P.L.bundle.bss.stageScratchOff ≤ cp.srcOffset ∧ cp.srcOffset + cp.byteLen ≤ P.L.seg1MemSz ∧
        (cp.dstBssOff, cp.byteLen) ∈ dstOffs) ∧
      B.execPlan.outCopies.Pairwise (fun a b => BssRangesDisjoint a.dstBssOff a.byteLen b.dstBssOff b.byteLen) := by
    have hTotLe := llmBss_total_le_seg1MemSz P.L
    have hScrLe := B.hScratchLe
    have hScrKv := llmBss_stageScratch_le_kvBase P.L.bssBounds
    have hKvTot : P.L.bundle.bss.kvBaseOff ≤ P.L.bundle.bss.totalBssUsed := by
      rw [P.L.bssBounds.totalBssUsed_eq]; omega
    have hAux : ∀ (refs : List (Nat × Nat × Nat × Nat)) (dsts : List (Nat × Nat)) (cps : List LlmCopyOp),
        (∀ r ∈ refs, ∃ (hs : r.1 < B.plan.stages.size),
          r.2.2.1 + r.2.2.2 ≤ (B.stageOutLocs[r.1]'(B.hScratchBounds.outSz.symm ▸ hs)).2) →
        (∀ p ∈ dsts, P.L.bundle.bss.xBufAOff ≤ p.1 ∧ p.1 + p.2 ≤ P.L.bundle.bss.stageScratchOff ∧ p.2 % 8 = 0) →
        dsts.Pairwise (fun a b => BssRangesDisjoint a.1 a.2 b.1 b.2) →
        LlmOutCopiesMatched B.stageOutLocs P.L.bundle.bss.stageScratchOff refs dsts cps →
        (∀ cp ∈ cps,
          cp.srcBaseKind = LLM_BASE_BSS ∧ cp.byteLen % 8 = 0 ∧
          P.L.bundle.bss.xBufAOff ≤ cp.dstBssOff ∧ cp.dstBssOff + cp.byteLen ≤ P.L.bundle.bss.stageScratchOff ∧
          P.L.bundle.bss.stageScratchOff ≤ cp.srcOffset ∧ cp.srcOffset + cp.byteLen ≤ P.L.seg1MemSz ∧
          (cp.dstBssOff, cp.byteLen) ∈ dsts) ∧
        cps.Pairwise (fun a b => BssRangesDisjoint a.dstBssOff a.byteLen b.dstBssOff b.byteLen) := by
      intro refs; induction refs with
      | nil =>
        intro dsts cps _ _ _ hm
        cases dsts <;> cases cps <;> try exact False.elim hm
        exact ⟨fun _ h => (by cases h), by simp⟩
      | cons r rRest ih =>
        intro dsts cps hRefs hDstP hDstPw hm
        cases dsts with
        | nil => cases cps <;> exact False.elim hm
        | cons d dRest =>
          cases cps with
          | nil => exact False.elim hm
          | cons cp cpRest =>
            rcases r with ⟨stIdx, oIdx, relOff, sz⟩
            rcases d with ⟨dstOff, expSz⟩
            rcases hm with ⟨hSzEq, hst, hCpEq, hmRest⟩
            rcases hRefs _ List.mem_cons_self with ⟨hsLt, hRelFit⟩
            have hd0 := hDstP _ List.mem_cons_self
            dsimp only at hRelFit hd0
            have hPwCons := List.pairwise_cons.mp hDstPw
            obtain ⟨hRestOk, hRestPw⟩ := ih dRest cpRest
              (fun x hx => hRefs x (List.mem_cons_of_mem _ hx))
              (fun x hx => hDstP x (List.mem_cons_of_mem _ hx)) hPwCons.2 hmRest
            have hOutM := B.hScratchBounds.outMatch stIdx hsLt
            refine ⟨fun c hc => ?_, List.pairwise_cons.mpr ⟨fun c hc => ?_, hRestPw⟩⟩
            · rcases List.mem_cons.mp hc with rfl | hc'
              · rw [hCpEq]; dsimp only
                refine ⟨rfl, by omega, hd0.1, by omega, by omega, by omega, ?_⟩
                rw [hSzEq]; exact List.mem_cons_self
              · rcases hRestOk c hc' with ⟨a1, a2, a3, a4, a5, a6, a7⟩
                exact ⟨a1, a2, a3, a4, a5, a6, List.mem_cons_of_mem _ a7⟩
            · rcases hRestOk c hc with ⟨_, _, _, _, _, _, hMem⟩
              rw [hCpEq]; dsimp only; rw [hSzEq]
              exact hPwCons.1 (c.dstBssOff, c.byteLen) hMem
    refine hAux B.plan.outputRefs.toList dstOffs B.execPlan.outCopies ?_ hDstValid.1 hDstValid.2 B.hOutCopiesMatch
    intro r hr
    rcases List.getElem_of_mem hr with ⟨j, hj, rfl⟩
    have hjP : j < B.compiled.vc.part.outputs.size := B.compiled.hOutRefsSz ▸ (by simpa using hj)
    rcases B.compiled.hOutRefsMatch j hjP with ⟨hsLt, hoSt, hRefEq, _, _, _⟩
    have hStM := B.compiled.hStageMatch _ hsLt
    rcases hStM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨hSlSz, hSlAt⟩
    have hSl := hSlAt _ hoSt
    have hOutM := B.hScratchBounds.outMatch _ hsLt
    simp only [Array.getElem_toList, hRefEq]
    exact ⟨hsLt, by rw [hOutM.1]; exact hSl.2.2.2.2⟩
  have hOcLenLt64 : rd.outCopies.length < 2 ^ 64 := by
    by_cases hz : rd.outCopies.length = 0
    · omega
    · have h0 := (B.hRodataAt.2.2.2.2 (rd.outCopies.length - 1) (by omega)).1
      have h32 : (llmCopyOpBytes P.L.seg1Vaddr (rd.outCopies[rd.outCopies.length - 1]'(by omega))).length = 32 := rfl
      rw [P.L.elfBytes_eq, baBytes_length, P.L.buf_size, h32] at h0
      have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
      have hSeg1 : P.L.seg1Vaddr ≥ SEG0_VADDR + P.L.seg0Len := by rw [P.L.seg1Vaddr_eq]; exact alignUp_ge _ _
      omega
  -- Run `chunk_outcopy_loop` (738 → 746)
  refine chunk_outcopy_loop_run (P := P) (ctx := ctx) (tableOff := rd.outCopyTableOff) (allCps := rd.outCopies)
    B.hRodataAt.2.2.2.2 hOcLenLt64
    (fun cp hcp => by rw [hOcEq] at hcp; have h := hOutCpsProps.1 cp hcp; exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩)
    (hOcEq ▸ hOutCpsProps.2)
    rd.outCopies.length 0 _ tr1 (by omega)
    (by simp [h1r]) rfl h1mem
    (fun hpos => by
      simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (3#5 == 31#5) = false by decide,
        show (3#5 == 4#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
      have hnz : (rd.outCopyCount == 0) = false := by
        rw [B.hRodataAt.2.1]; exact beq_false_of_ne (by omega)
      simp [hnz])
    (by simp [readReg64_writeReg64_gpr, show rd.outCopyCount = rd.outCopies.length from B.hRodataAt.2.1]) ?_
  intro s2 h2r h2pc hf2 hCps2 hOut2 hos2 hdev2 h2reg
  have h2code := (hf1.trans hf2).codeLoaded hcode
  have h2_x29 : s2.cpu.readReg64 (.gpr 29#5) = retPc := by
    rw [h2reg 29#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, h1_x29]
  -- Steps 746..747: mov x30, x29; ret
  refine ls_movReg 746 (.gpr 30#5) (.gpr 29#5) retPc h2r h2pc h2code h2_x29 ?_
  refine ls_ret 747 retPc (by simp [h2r]) rfl h2code (by simp [readReg64_writeReg64_gpr]) ?_
  refine hcont outSurfs _ tr1 hEvalOk (by simp [h2r]) rfl (hf1.trans hf2)
    (llmOutCopies_readBytes_eq hInv1 W.collectOk (fun cp hcp => hCps2 cp (by rw [List.drop_zero, hOcEq]; exact hcp)))
    ?_ (hos2.trans hos1) (hdev2.trans hdev1) hEx1 hOp1 hLd1 hCl1 ?_
  · intro a haLA haScr haDst
    simp only [setPC_mem, writeReg64_mem]
    rw [hOut2 a fun cp hcp j hj => by
      rw [List.drop_zero, hOcEq] at hcp
      exact haDst (cp.dstBssOff, cp.byteLen) (hOutCpsProps.1 cp hcp).2.2.2.2.2.2 j hj]
    exact hOut1 a haLA haScr
  · intro r hr1 hr2
    have hne : ∀ k, (k ≤ 15 ∨ 29 ≤ k) → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
      subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1 hr2; omega
    simp only [setPC_readReg64, readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega)), Bool.false_eq_true, ↓reduceIte]
    rw [h2reg r hr1 (by omega)]
    simp only [setPC_readReg64, readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 4 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 3 (Or.inl (by omega)) (by omega)), Bool.false_eq_true, ↓reduceIte]
    rw [h1reg r (Or.inr ⟨hr1, by omega⟩)]
    simp only [setPC_readReg64, readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 15 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 7 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 6 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 29 (Or.inr (by omega)) (by omega)), Bool.false_eq_true, ↓reduceIte]

end Vane.Proofs.Elf.LlmExecBridge
