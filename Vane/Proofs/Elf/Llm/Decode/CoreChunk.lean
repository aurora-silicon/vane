module

import all Vane.Proofs.Elf.Llm.StepRules
import Vane.Proofs.Elf.Llm.Decode.CoreChunk.Blocks
import Vane.Proofs.Elf.Llm.Decode.CoreHelpers
import Vane.Proofs.Elf.Llm.Inv
import Vane.Proofs.Elf.Llm.SurfaceBridge.Base
import Vane.Proofs.Elf.Server.Inv
public import Vane.Proofs.Elf.Llm.LeafLoops.Mem
public import Vane.Proofs.Elf.Llm.Loader
public import Vane.Proofs.Elf.Llm.Plan.Rodata
public import Vane.Proofs.Elf.Llm.TopK.Props

public section

/-!
# Decode Chunk Loop (`Vane.Proofs.Elf.LlmDecodeCoreChunk`)

The `dec_core_chunk_loop` run (`pcAt 1066..1102`): chunk-chain execution with NaN checks and
KV writes, matching `runDecodeChunksAux` on `.ok` and `.nanFault`. Submodule of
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
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmTopKProps
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmInv
open Vane.Proofs.Elf.LlmSurfaceBridge

theorem dec_core_chunk_loop_run {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {wBase : BitVec 64} {slotIdx pos : Nat}
    {cos sin mask : Machine.Surface UInt16}
    (hs : slotIdx < spec.maxSlots)
    (hPosLt : pos < spec.ctxLen)
    (hCosD : SurfaceHasDims { c := 1, h := spec.headDim / 2, w := 1 } cos)
    (hSinD : SurfaceHasDims { c := 1, h := spec.headDim / 2, w := 1 } sin)
    (hMaskD : SurfaceHasDims { c := 1, h := 1, w := spec.ctxLen } mask)
    (hCosC : SurfaceClean cos) (hSinC : SurfaceClean sin) (hMaskC : SurfaceClean mask)
    (rem : Nat) :
    ∀ {ci : Nat} {xCur : Machine.Surface UInt16}
      {kCache vCache : Array (Machine.Surface UInt16)}
      {s : VaneState} {tr : List VaneEffect} {retPc : BitVec 64} {execsAcc : Nat},
      ci ≤ spec.decodeChunks.size →
      spec.decodeChunks.size - ci = rem →
      SurfaceHasDims { c := spec.hiddenSize, h := 1, w := 1 } xCur →
      SurfaceClean xCur →
      ∀ (hkSz : kCache.size = spec.numLayers) (hvSz : vCache.size = spec.numLayers),
      (∀ l (hl : l < spec.numLayers),
        SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (kCache[l]'(hkSz.symm ▸ hl))) →
      (∀ l (hl : l < spec.numLayers),
        SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (vCache[l]'(hvSz.symm ▸ hl))) →
      (∀ l (hl : l < spec.numLayers), SurfaceClean (kCache[l]'(hkSz.symm ▸ hl))) →
      (∀ l (hl : l < spec.numLayers), SurfaceClean (vCache[l]'(hvSz.symm ▸ hl))) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 1066 →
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
      s.cpu.mem.readBytes (llmBssAddr P.L (if ci % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff))
        P.L.bundle.bss.xDecBytes = surfaceToBytes xCur →
      s.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.cosScratchOff) P.L.bundle.bss.ropeDecBytes = surfaceToBytes cos →
      s.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.sinScratchOff) P.L.bundle.bss.ropeDecBytes = surfaceToBytes sin →
      s.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.maskScratchOff) P.L.bundle.bss.maskDecBytes = surfaceToBytes mask →
      (∀ l (hl : l < spec.numLayers),
        s.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
          (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
          surfaceToBytes (kCache[l]'(hkSz.symm ▸ hl))) →
      (∀ l (hl : l < spec.numLayers),
        s.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
          (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
          surfaceToBytes (vCache[l]'(hvSz.symm ▸ hl))) →
      s.cpu.readReg64 (.gpr 16#5) = BitVec.ofNat 64 ci →
      s.cpu.readReg64 (.gpr 17#5) = llmRodataAddr (P.L.decTableOff + 64 * ci) →
      s.cpu.readReg64 (.gpr 18#5) = BitVec.ofNat 64 pos →
      s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR →
      s.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff →
      s.cpu.readReg64 (.gpr 22#5) = wBase →
      s.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff →
      s.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride) →
      s.cpu.readReg64 (.gpr 27#5) = retPc →
      (∀ outcome s' tr',
        runDecodeChunksAux spec srv.execCounts cos sin mask pos ci xCur kCache vCache execsAcc = some outcome →
        s'.cpu.status = .Running →
        s'.cpu.pc = retPc →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ a,
          (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
          (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
          (∀ off < P.L.bundle.bss.kvSlotStride,
            a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        aneOpenCount tr' = aneOpenCount tr →
        aneLoadCount tr' = aneLoadCount tr →
        aneCloseCount tr' = aneCloseCount tr →
        (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 27#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        (match outcome with
         | .ok xOut kCache' vCache' execsFin =>
           s'.cpu.readReg64 .x0 = 0#64 ∧
           accelExecCount tr' + execsAcc = accelExecCount tr + execsFin ∧
           SurfaceHasDims { c := spec.hiddenSize, h := 1, w := 1 } xOut ∧
           SurfaceClean xOut ∧
           s'.cpu.mem.readBytes (llmBssAddr P.L (if spec.decodeChunks.size % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff))
             P.L.bundle.bss.xDecBytes = surfaceToBytes xOut ∧
           ∃ (hkSz' : kCache'.size = spec.numLayers) (hvSz' : vCache'.size = spec.numLayers),
           (∀ l (hl : l < spec.numLayers),
             SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (kCache'[l]'(hkSz'.symm ▸ hl)) ∧
             SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (vCache'[l]'(hvSz'.symm ▸ hl)) ∧
             SurfaceClean (kCache'[l]'(hkSz'.symm ▸ hl)) ∧ SurfaceClean (vCache'[l]'(hvSz'.symm ▸ hl)) ∧
             s'.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
               (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
               surfaceToBytes (kCache'[l]'(hkSz'.symm ▸ hl)) ∧
             s'.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
               (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
               surfaceToBytes (vCache'[l]'(hvSz'.symm ▸ hl)))
         | .nanFault stage off execsFin =>
           s'.cpu.readReg64 .x0 = 1#64 ∧
           (s'.cpu.readReg64 .x1).truncate 32 = stage.toBitVec ∧
           (s'.cpu.readReg64 .x2).truncate 32 = off.toBitVec ∧
           accelExecCount tr' + execsAcc = accelExecCount tr + execsFin) →
        VaneServerStepReachesTrace .h17 done s' tr') →
      VaneServerStepReachesTrace .h17 done s tr := by
  have hOrd := llmBss_chain_order P.L
  have hSlotFit := llmBss_kvSlot_fit P.L hs
  have hXLe := P.L.bssBounds.xDec_le_xBuf
  induction rem with
  | zero =>
    intro ci xCur kCache vCache s tr retPc execsAcc hciLe hrem hXD hXC hkSz hvSz hkD hvD hkC hvC
      hrun hpc hmem _ _ _ _ hXMem _ _ _ hkMem hvMem hx16 _ _ hx19 _ _ _ _ hx27 hcont
    have hciEq : ci = spec.decodeChunks.size := by omega
    subst hciEq
    have hcode := hmem.codeLoaded
    have hCfg48 := llmCfg_at hmem 48 (by decide) (by rw [P.L.cfg_fields_eq, P.decChunksLen]; rfl)
    have hCondT : ConditionHolds .CS
        (AddWithCarry64 (BitVec.ofNat 64 spec.decodeChunks.size) (~~~(BitVec.ofNat 64 spec.decodeChunks.size)) true).2 = true := by
      rw [condHolds_hs_after_cmp64, decide_eq_true_iff]; exact Nat.le_refl _
    refine ls_ldr64 1066 .x0 (.gpr 19#5) 0x180#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x180#64)
      (BitVec.ofNat 64 spec.decodeChunks.size) hrun hpc hcode (by simp [hx19]) hCfg48.1 hCfg48.2.1 ?_
    refine ls_cmpReg 1067 (.gpr 16#5) .x0 (by simp [hrun]) rfl hcode ?_
    refine ls_bCond_true 1068 1100 .CS 0x80#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
            show (16#5 == 31#5) = false by decide, show (16#5 == 0#5) = false by decide,
            show (0#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx16]
          exact hCondT) ?_
    refine ls_movz 1100 .x0 0#16 0 0#64 (by simp [hrun]) rfl hcode ?_
    refine ls_movReg 1101 (.gpr 30#5) (.gpr 27#5) retPc (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx27]) ?_
    refine ls_ret 1102 retPc (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr]) ?_
    have hRunDone : runDecodeChunksAux spec srv.execCounts cos sin mask pos spec.decodeChunks.size xCur kCache vCache execsAcc =
        some (.ok xCur kCache vCache execsAcc) := by
      unfold runDecodeChunksAux; simp
    refine hcont _ _ tr hRunDone (by simp [hrun]) rfl (MemFramePreserved.refl _) (fun _ _ _ _ => rfl) rfl rfl rfl rfl rfl ?_ ?_
    · intro r hr1 hr2 _
      have hne0 : r ≠ 0#5 := by intro h; subst h; simp at hr1
      have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
      have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
      simp [readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hne30, beq_false_of_ne hne0]
    · exact ⟨by simp [readReg64_writeReg64_gpr], rfl, hXD, hXC, hXMem, hkSz, hvSz,
        fun l hl => ⟨hkD l hl, hvD l hl, hkC l hl, hvC l hl, hkMem l hl, hvMem l hl⟩⟩
  | succ rem' ih =>
    intro ci xCur kCache vCache s tr retPc execsAcc hciLe hrem hXD hXC hkSz hvSz hkD hvD hkC hvC
      hrun hpc hmem hwt hAneOpen hSlotFds hAneSlots hXMem hCosMem hSinMem hMaskMem hkMem hvMem
      hx16 hx17 hx18 hx19 hx20 hx22 hx23 hx26 hx27 hcont
    have hci : ci < spec.decodeChunks.size := by omega
    let c := spec.decodeChunks[ci]'hci
    let B := P.decChunksBound ci hci
    have hcStartEq : c.layerStart = (spec.decodeChunks[ci]'hci).layerStart := rfl
    have hcCntEq : c.layerCount = (spec.decodeChunks[ci]'hci).layerCount := rfl
    have hKvTotMulEq : 2 * c.layerCount * P.L.bundle.bss.kvNewDecBytes =
        2 * (spec.decodeChunks[ci]'hci).layerCount * P.L.bundle.bss.kvNewDecBytes := rfl
    have hCBnd := specValid_decodeChunk_bounds P.specValid ci hci
    have hKvTot := P.hMaxDecLayers ci hci
    -- Phase 1: run decode chunk chain (1066..1071)
    refine dec_chunk_phase1_chain hs hci hXD hCosD hSinD hMaskD hXC hCosC hSinC hMaskC
      hkSz hvSz hkD hvD hkC hvC hrun hpc hmem hwt hAneOpen hSlotFds hAneSlots
      hXMem hCosMem hSinMem hMaskMem hkMem hvMem hx16 hx17 hx19 hx20 hx22 hx23 hx26 ?_
    intro outSurfs s1 tr1 hEvalOk hOutSz hOut0Dim hOutKvDim hOut0Mem1 hOutKvMem1
      h1r h1pc hf1 h1_unch h1_mid hos1 hdev1 hEx1 hOp1 hLd1 hCl1 h1reg
    have h1mem := llmMemOk_of_frame hmem hf1
    have h1wt := weightsMappedOk_of_frame hwt hf1
    have hOut0Sz : (outSurfs[0]'(by omega)).size = P.L.bundle.bss.xDecBytes / 2 := by
      rw [surfaceHasDims_size hOut0Dim]; dsimp only; rw [← P.hBssFields.2.2.2.2.2.1]
    have hExecStepEq : srv.execCounts.decodeSteps.getD ci 0 = B.plan.stages.size := P.decStepsEq ci hci
    have hRunUnfold : runDecodeChunksAux spec srv.execCounts cos sin mask pos ci xCur kCache vCache execsAcc =
        match firstNaNInSurfaces outSurfs with
        | some elemOff =>
          some (DecodeChunksOutcome.nanFault ci.toUInt32 elemOff.toUInt32 (execsAcc + B.plan.stages.size))
        | none =>
          let xNext := canonicalizeNegZeroSurface (outSurfs.getD 0 #[])
          let (kCache', vCache') := applyDecodeKVUpdatesAux spec outSurfs pos c.layerStart 0 c.layerCount kCache vCache
          runDecodeChunksAux spec srv.execCounts cos sin mask pos (ci + 1) xNext kCache' vCache' (execsAcc + B.plan.stages.size) := by
      conv => lhs; unfold runDecodeChunksAux
      simp only [hci, ↓reduceDIte]
      change (match evalOnnxBytes c.rawOnnx spec.compileOpts _ with
        | .error _ => none
        | .ok outs =>
          if outs.size != 1 + 2 * c.layerCount then none
          else match firstNaNInSurfaces outs with
            | some elemOff => some (DecodeChunksOutcome.nanFault ci.toUInt32 elemOff.toUInt32 (execsAcc + srv.execCounts.decodeSteps.getD ci 0))
            | none =>
              let xNext := canonicalizeNegZeroSurface (outs.getD 0 #[])
              let (kCache', vCache') := applyDecodeKVUpdatesAux spec outs pos c.layerStart 0 c.layerCount kCache vCache
              runDecodeChunksAux spec srv.execCounts cos sin mask pos (ci + 1) xNext kCache' vCache'
                (execsAcc + srv.execCounts.decodeSteps.getD ci 0)) = _
      rw [hEvalOk, hExecStepEq]; simp [hOutSz, hcCntEq]
    have hSplitNan := firstNaNInSurfaces_split (by omega) hOut0Sz
    -- Phase 2: NaN check + canonicalize on xOut (1071..1074)
    refine dec_chunk_phase2_nan_x hci hOutSz hOut0Dim hOut0Mem1 h1r h1pc h1mem
      (by rw [h1reg 16#5 (by decide) (by decide), hx16])
      (by rw [h1reg 17#5 (by decide) (by decide), hx17])
      (by rw [h1reg 19#5 (by decide) (by decide), hx19])
      (by rw [h1reg 27#5 (by decide) (by decide), hx27]) ?_ ?_
    · intro badX sF hFX hFr hFpc hfF hF_unch hosF hdevF hFx0 hFx1 hFx2 hFreg
      have hRunFin : runDecodeChunksAux spec srv.execCounts cos sin mask pos ci xCur kCache vCache execsAcc =
          some (.nanFault ci.toUInt32 badX.toUInt32 (execsAcc + B.plan.stages.size)) := by
        rw [hRunUnfold, hSplitNan, hFX]
      exact hcont _ sF tr1 hRunFin hFr hFpc (hf1.trans hfF)
        (fun a haLA haScr _ => (hF_unch a haScr).trans (h1_unch a haLA haScr))
        (hosF.trans hos1) (hdevF.trans hdev1) hOp1 hLd1 hCl1
        (fun r hr1 hr2 hr27 => (hFreg r hr1 hr2 hr27).trans (h1reg r (by omega) hr2))
        ⟨hFx0, hFx1, hFx2, by dsimp only [B] at *; omega⟩
    · intro s2 hFX h2r h2pc hf2 h2_x0 h2_x1 h2_xNextMem h2_unch hos2 hdev2 h2reg
      have h2mem := llmMemOk_of_frame h1mem hf2
      have h2wt := weightsMappedOk_of_frame h1wt hf2
      have h2_reg_s : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
          s2.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => (h2reg r hr1 hr2).trans (h1reg r hr1 hr2)
      have hOutKvMem2 : ∀ si (hsi : si < 2 * c.layerCount),
          s2.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewDecBytes))
            P.L.bundle.bss.kvNewDecBytes = surfaceToBytes (outSurfs[1 + si]'(by omega)) := fun si hsi => by
        rw [← hOutKvMem1 si hsi]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
        intro k hk1 _; have hk : k < P.L.bundle.bss.kvNewDecBytes := by rw [readBytes_len] at hk1; exact hk1
        rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
        have hSiEnd : (si + 1) * P.L.bundle.bss.kvNewDecBytes ≤ 2 * c.layerCount * P.L.bundle.bss.kvNewDecBytes :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hSiEnd
        exact h2_unch _ fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by split <;> omega) (by split <;> omega)
      -- Phase 3: NaN check + canonicalize on kvNewScratch (1074..1082)
      refine dec_chunk_phase3_nan_kv hci hOutSz hOutKvDim hOutKvMem2 h2r h2pc h2mem h2_x0 h2_x1
        (by rw [h2_reg_s 16#5 (by decide) (by decide), hx16])
        (by rw [h2_reg_s 17#5 (by decide) (by decide), hx17])
        (by rw [h2_reg_s 19#5 (by decide) (by decide), hx19])
        (by rw [h2_reg_s 27#5 (by decide) (by decide), hx27]) ?_ ?_
      · intro badKv sF hFKv hFr hFpc hfF hF_unch hosF hdevF hFx0 hFx1 hFx2 hFreg
        have hRunFin : runDecodeChunksAux spec srv.execCounts cos sin mask pos ci xCur kCache vCache execsAcc =
            some (.nanFault ci.toUInt32 (P.L.bundle.bss.xDecBytes / 2 + badKv).toUInt32 (execsAcc + B.plan.stages.size)) := by
          rw [hRunUnfold, hSplitNan, hFX, hFKv]; rfl
        exact hcont _ sF tr1 hRunFin hFr hFpc (hf1.trans (hf2.trans hfF))
          (fun a haLA haScr _ => (hF_unch a haScr).trans ((h2_unch a fun j hj => haScr _ (by split <;> omega) (by split <;> omega)).trans (h1_unch a haLA haScr)))
          (hosF.trans (hos2.trans hos1)) (hdevF.trans (hdev2.trans hdev1)) hOp1 hLd1 hCl1
          (fun r hr1 hr2 hr27 => (hFreg r hr1 hr2 hr27).trans (h2_reg_s r (by omega) hr2))
          ⟨hFx0, hFx1, hFx2, by dsimp only [B] at *; omega⟩
      · intro s3 hFKv hOutKvNN h3_kvCanonSlice h3r h3pc hf3 h3_x0 h3_unch hos3 hdev3 h3reg
        have h3mem := llmMemOk_of_frame h2mem hf3
        have h3wt := weightsMappedOk_of_frame h2wt hf3
        have h3_reg_s : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
            s3.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => (h3reg r hr1 hr2).trans (h2_reg_s r hr1 hr2)
        have h3_unch_s : ∀ a,
            (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
            (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
            s3.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a haLA haScr =>
          (h3_unch a fun j hj => haScr _ (by omega) (by omega)).trans
            ((h2_unch a fun j hj => haScr _ (by split <;> omega) (by split <;> omega)).trans (h1_unch a haLA haScr))
        -- Phase 4: write KV decode + advance loop counters (1082..1089 → 1066)
        refine dec_chunk_phase4_write_kv hs hPosLt hci h3r h3pc h3mem h3_x0
          (by rw [h3_reg_s 16#5 (by decide) (by decide), hx16])
          (by rw [h3_reg_s 17#5 (by decide) (by decide), hx17])
          (by rw [h3_reg_s 18#5 (by decide) (by decide), hx18])
          (by rw [h3_reg_s 19#5 (by decide) (by decide), hx19])
          (by rw [h3_reg_s 26#5 (by decide) (by decide), hx26]) ?_
        intro s5 h5r h5pc hf5 hWriteKv h5_unch_not_kv hos5 hdev5 h5_x16 h5_x17 h5reg
        have h5_os : s5.cpu.os = s.cpu.os := hos5.trans (hos3.trans (hos2.trans hos1))
        have h5_dev : s5.dev = s.dev := hdev5.trans (hdev3.trans (hdev2.trans hdev1))
        have h5_reg_hi : ∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat ≤ 28 →
            s5.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => (h5reg r hr1 hr2).trans (h3_reg_s r (by omega) hr2)
        have hkMem3 : ∀ l (hl : l < spec.numLayers),
            s3.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
              (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes = surfaceToBytes (kCache[l]'(hkSz.symm ▸ hl)) := by
          intro l hl; rw [← hkMem l hl]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
          intro k hk1 _; have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
          rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
          have hIn := P.L.bssBounds.kvLayerSurface_in_slot slotIdx l hl false
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hIn
          exact h3_unch_s _ (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            (fun off ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
        have hvMem3 : ∀ l (hl : l < spec.numLayers),
            s3.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
              (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes = surfaceToBytes (vCache[l]'(hvSz.symm ▸ hl)) := by
          intro l hl; rw [← hvMem l hl]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
          intro k hk1 _; have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
          rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
          have hIn := P.L.bssBounds.kvLayerSurface_in_slot slotIdx l hl true
          simp only [↓reduceIte] at hIn
          exact h3_unch_s _ (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            (fun off ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
        have hKvUpd := llmSlotMatchesMem_after_writeKVDecode P hs hPosLt hCBnd.2 hkSz hvSz
          hkD hvD hkC hvC hkMem3 hvMem3 hOutSz hOutKvDim hOutKvNN h3_kvCanonSlice hWriteKv
        let xNext := canonicalizeNegZeroSurface (outSurfs.getD 0 #[])
        have hXNextEq : xNext = canonicalizeNegZeroSurface (outSurfs[0]'(by omega)) := by
          dsimp only [xNext]; simp [Array.getD, show 0 < outSurfs.size by omega]
        obtain ⟨h5_slotFds, h5_xNextMem, h5_cosMem, h5_sinMem, h5_maskMem⟩ :=
          dec_chunk_pres_after_step hs hci h1_unch h1_mid h2_unch h3_unch h5_unch_not_kv
            hSlotFds (hXNextEq ▸ h2_xNextMem) hCosMem hSinMem hMaskMem
        let kvUpd := applyDecodeKVUpdatesAux spec outSurfs pos c.layerStart 0 c.layerCount kCache vCache
        refine ih (ci := ci + 1) (xCur := xNext) (kCache := kvUpd.1) (vCache := kvUpd.2)
          (s := s5) (tr := tr1) (retPc := retPc) (execsAcc := execsAcc + B.plan.stages.size)
          (by omega) (by omega) (hXNextEq ▸ surfaceHasDims_canonicalize hOut0Dim)
          (hXNextEq ▸ surfaceClean_canonicalizeNegZeroSurface hFX) hKvUpd.1 hKvUpd.2.1
          (fun l hl => (hKvUpd.2.2 l hl).1) (fun l hl => (hKvUpd.2.2 l hl).2.1)
          (fun l hl => (hKvUpd.2.2 l hl).2.2.1) (fun l hl => (hKvUpd.2.2 l hl).2.2.2.1)
          h5r h5pc (llmMemOk_of_frame h3mem hf5) (weightsMappedOk_of_frame h3wt hf5)
          (h5_os ▸ hAneOpen) h5_slotFds (h5_dev ▸ hAneSlots)
          h5_xNextMem h5_cosMem h5_sinMem h5_maskMem
          (fun l hl => (hKvUpd.2.2 l hl).2.2.2.2.1) (fun l hl => (hKvUpd.2.2 l hl).2.2.2.2.2)
          h5_x16 h5_x17
          (by rw [h5_reg_hi 18#5 (by decide) (by decide), hx18])
          (by rw [h5_reg_hi 19#5 (by decide) (by decide), hx19])
          (by rw [h5_reg_hi 20#5 (by decide) (by decide), hx20])
          (by rw [h5_reg_hi 22#5 (by decide) (by decide), hx22])
          (by rw [h5_reg_hi 23#5 (by decide) (by decide), hx23])
          (by rw [h5_reg_hi 26#5 (by decide) (by decide), hx26])
          (by rw [h5_reg_hi 27#5 (by decide) (by decide), hx27]) ?_
        intro outcome s' tr' hRunNext hrun' hpc' hf' hUnch' hos' hdev' hOp' hLd' hCl' hreg' hOut'
        have hRunCur : runDecodeChunksAux spec srv.execCounts cos sin mask pos ci xCur kCache vCache execsAcc = some outcome := by
          rw [hRunUnfold, hSplitNan, hFX, hFKv]; exact hRunNext
        refine hcont outcome s' tr' hRunCur hrun' hpc' (hf1.trans (hf2.trans (hf3.trans (hf5.trans hf'))))
          (fun a haLA haScr haKv => by rw [hUnch' a haLA haScr haKv, h5_unch_not_kv a haKv, h3_unch_s a haLA haScr])
          (hos'.trans h5_os) (hdev'.trans h5_dev) (hOp'.trans hOp1) (hLd'.trans hLd1) (hCl'.trans hCl1)
          (fun r hr1 hr2 hr27 => (hreg' r hr1 hr2 hr27).trans (h5_reg_hi r (by omega) hr2)) ?_
        cases outcome with
        | ok xOut kFin vFin execsFin =>
          rcases hOut' with ⟨hx0', hEx', h1, h2, h3, h4, h5, h6⟩
          exact ⟨hx0', by dsimp only [B] at *; omega, h1, h2, h3, h4, h5, h6⟩
        | nanFault stage off execsFin =>
          rcases hOut' with ⟨hx0', hx1', hx2', hEx'⟩
          exact ⟨hx0', hx1', hx2', by dsimp only [B] at *; omega⟩

end Vane.Proofs.Elf.LlmDecodeCore
