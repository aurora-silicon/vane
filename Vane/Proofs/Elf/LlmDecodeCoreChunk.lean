module

import all Vane.Proofs.Elf.LlmStepRules
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.LlmExecBridge
import Vane.Proofs.Elf.LlmSurfaceBridge
import Vane.Proofs.Elf.ServerInv
public import Vane.Proofs.Elf.LlmLeafLoopsMem
public import Vane.Proofs.Elf.LlmLoader
public import Vane.Proofs.Elf.LlmPlanRodata
public import Vane.Proofs.Elf.LlmTopKProps
import Vane.Proofs.Elf.LlmDecodeCoreHelpers
import Vane.Proofs.Elf.LlmHostOpsKv.Decode
import Vane.Proofs.Elf.LlmInv
import Vane.Proofs.Elf.LlmLeafLoops
import all Vane.Elf.LlmBundle
import Vane.Proofs.Elf.LlmSurfaceBridgeBase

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
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmHostOps
open Vane.Proofs.Elf.LlmTopKLoop
open Vane.Proofs.Elf.LlmInv
open Vane.Proofs.Elf.LlmExecBridge
open Vane.Proofs.Elf.LlmSurfaceBridge

-- ============================================================================
-- 2. `dec_core_chunk_loop` (`pcAt 1066..1102`) & `fn_decode_one_core` (`pcAt 1056..1102`)
-- ============================================================================

set_option maxHeartbeats 3200000 in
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
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hSlotFit := llmBss_kvSlot_fit P.L hs
  have hCtxGe2 := specValid_ctxGe2 P.specValid
  have hCtxLt32 := specValid_ctxLt P.specValid
  have hDecSzLt : spec.decodeChunks.size < 2 ^ 32 := decodeChunks_size_lt_pow32 P
  induction rem with
  | zero =>
    intro ci xCur kCache vCache s tr retPc execsAcc hciLe hrem hXD hXC hkSz hvSz hkD hvD hkC hvC
      hrun hpc hmem hwt hAneOpen hSlotFds hAneSlots hXMem hCosMem hSinMem hMaskMem hkMem hvMem
      hx16 hx17 hx18 hx19 hx20 hx22 hx23 hx26 hx27 hcont
    have hciEq : ci = spec.decodeChunks.size := by omega
    subst hciEq
    have hcode := hmem.codeLoaded
    have hCfg48 := llmCfg_at hmem 48 (by decide) (by rw [P.L.cfg_fields_eq, P.decChunksLen]; rfl)
    have hCondT : ConditionHolds .CS
        (AddWithCarry64 (BitVec.ofNat 64 spec.decodeChunks.size) (~~~(BitVec.ofNat 64 spec.decodeChunks.size)) true).2 = true := by
      rw [condHolds_hs_after_cmp64, decide_eq_true_eq]
      exact Nat.le_refl _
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
    have hRunEq : runDecodeChunksAux spec srv.execCounts cos sin mask pos spec.decodeChunks.size xCur kCache vCache execsAcc =
        some (.ok xCur kCache vCache execsAcc) := by
      unfold runDecodeChunksAux; simp
    refine hcont (.ok xCur kCache vCache execsAcc) _ tr hRunEq (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun _ _ _ _ => rfl) rfl rfl rfl rfl rfl ?_ ?_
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
    have hcode := hmem.codeLoaded
    have hCfg48 := llmCfg_at hmem 48 (by decide) (by rw [P.L.cfg_fields_eq, P.decChunksLen]; rfl)
    have hCondF : ConditionHolds .CS
        (AddWithCarry64 (BitVec.ofNat 64 ci) (~~~(BitVec.ofNat 64 spec.decodeChunks.size)) true).2 = false := by
      rw [condHolds_hs_after_cmp64, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    -- Steps 1066..1070: loop check & bl fn_run_chunk_chain
    refine ls_ldr64 1066 .x0 (.gpr 19#5) 0x180#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x180#64)
      (BitVec.ofNat 64 spec.decodeChunks.size) hrun hpc hcode (by simp [hx19]) hCfg48.1 hCfg48.2.1 ?_
    refine ls_cmpReg 1067 (.gpr 16#5) .x0 (by simp [hrun]) rfl hcode ?_
    refine ls_bCond_false 1068 .CS 0x80#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
            show (16#5 == 31#5) = false by decide, show (16#5 == 0#5) = false by decide,
            show (0#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx16]
          exact hCondF) ?_
    refine ls_movReg 1069 .x0 (.gpr 17#5) (llmRodataAddr (P.L.decTableOff + 64 * ci))
      (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx17]) ?_
    refine ls_bl 1070 673 0xfffffffffffff9cc#64 (by simp [hrun]) rfl hcode ?_
    -- Prepare inputs & call `fn_run_chunk_chain_spec`
    let c := spec.decodeChunks[ci]'hci
    let B := P.decChunksBound ci hci
    let frame := buildDecodeChunkInputsAux kCache vCache c.layerStart 0 c.layerCount #[xCur, cos, sin, mask]
    have hCBnd := specValid_decodeChunk_bounds P.specValid ci hci
    have hInDimsEq := expectedInDims_map_eq_inDims spec 1 c.layerCount
    have hOutDimsEq := expectedOutDims_map_eq_outDims spec 1 c.layerCount
    have hFrameSz : frame.size = 4 + 2 * c.layerCount := by
      dsimp only [frame]; rw [buildDecodeChunkInputsAux_size]; rfl
    have hDimsIn : SurfacesHaveDims
        ((llmLayerChunkExpectedInDims spec 1 c.layerCount).toList.map fun t => { c := t.1, h := t.2.1, w := t.2.2 }) frame := by
      rw [hInDimsEq]
      exact decodeChunkFrame_dims hkSz hvSz hXD hCosD hSinD hMaskD hkD hvD hCBnd.2
    have hAllClean : ∀ i (hi : i < frame.size), SurfaceClean (frame[i]'hi) :=
      decodeChunkFrame_clean hkSz hvSz hXC hCosC hSinC hMaskC hkC hvC hCBnd.2
    have hRangeC : c.layerStart + c.layerCount ≤ spec.numLayers := hCBnd.2
    obtain ⟨hNN, hNorm⟩ := inputsClean_of_all_surfaceClean frame hAllClean
    have hInLocs := llmDecodeGraphInLocs_valid P hs hci
    have hDstValid := llmDecodeDstOffs_valid P hci
    have hInLocsSz : (llmDecodeGraphInLocs P.L.bundle.bss ci c.layerStart c.layerCount).size =
        B.compiled.vc.part.inputs.size := by
      have h1 : B.compiled.vc.part.inputs.size = (llmLayerChunkExpectedInDims spec 1 c.layerCount).size :=
        B.compiled.hPartInSz
      have h2 : (llmLayerChunkExpectedInDims spec 1 c.layerCount).size = 4 + 2 * c.layerCount := by
        rw [← Array.length_toList, ← List.length_map (f := fun t : Nat × Nat × Nat => ({ c := t.1, h := t.2.1, w := t.2.2 } : Vane.Pe.TensorDims)),
            hInDimsEq]; simp [llmLayerChunkInDims]; omega
      have h3 : (llmDecodeGraphInLocs P.L.bundle.bss ci c.layerStart c.layerCount).size = 4 + 2 * c.layerCount := by
        unfold llmDecodeGraphInLocs; simp [llmDecodeKvIns_length]; omega
      omega
    have hInputsMem : ∀ gi (hgi : gi < B.compiled.vc.part.inputs.size),
        let (bk, off, sz) := (llmDecodeGraphInLocs P.L.bundle.bss ci c.layerStart c.layerCount)[gi]'(hInLocsSz.symm ▸ hgi)
        s.cpu.mem.readBytes (llmBaseAddr P.L wBase
          (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride)) bk off) sz =
          surfaceToBytes (frame[gi]'(by rw [hFrameSz]; have := hInLocsSz; unfold llmDecodeGraphInLocs at this; simp [llmDecodeKvIns_length] at this; omega)) := by
      intro gi hgi
      have hgi4 : gi < 4 + 2 * c.layerCount := by
        have := hInLocsSz; unfold llmDecodeGraphInLocs at this; simp [llmDecodeKvIns_length] at this; omega
      by_cases h4 : gi < 4
      · have hEqF : frame[gi]'(by rw [hFrameSz]; omega) = (#[xCur, cos, sin, mask] : Array (Machine.Surface UInt16))[gi]'h4 :=
          buildDecodeChunkInputsAux_getElem_lt kCache vCache c.layerStart 0 c.layerCount #[xCur, cos, sin, mask] gi h4
        rw [hEqF]
        have hLoc : (llmDecodeGraphInLocs P.L.bundle.bss ci c.layerStart c.layerCount)[gi]'(hInLocsSz.symm ▸ hgi) =
            ([(LLM_BASE_BSS, if ci % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff, P.L.bundle.bss.xDecBytes),
              (LLM_BASE_BSS, P.L.bundle.bss.cosScratchOff, P.L.bundle.bss.ropeDecBytes),
              (LLM_BASE_BSS, P.L.bundle.bss.sinScratchOff, P.L.bundle.bss.ropeDecBytes),
              (LLM_BASE_BSS, P.L.bundle.bss.maskScratchOff, P.L.bundle.bss.maskDecBytes)] : List (Nat × Nat × Nat))[gi]'h4 := by
          simp only [llmDecodeGraphInLocs, List.getElem_toArray]
          exact List.getElem_append_left h4
        rw [hLoc]
        rcases (show gi = 0 ∨ gi = 1 ∨ gi = 2 ∨ gi = 3 by omega) with rfl | rfl | rfl | rfl
        · simpa [llmBaseAddr] using hXMem
        · simpa [llmBaseAddr] using hCosMem
        · simpa [llmBaseAddr] using hSinMem
        · simpa [llmBaseAddr] using hMaskMem
      · have hEqF := buildDecodeChunkInputsAux_getElem_kv kCache vCache c.layerStart 0 c.layerCount
          #[xCur, cos, sin, mask] (gi - 4) (by omega)
        have hEqF' : frame[gi]'(by rw [hFrameSz]; omega) =
            if (gi - 4) % 2 = 0 then kCache.getD (c.layerStart + (gi - 4) / 2) #[]
            else vCache.getD (c.layerStart + (gi - 4) / 2) #[] := by
          have h1 : frame[4 + (gi - 4)]'(by rw [hFrameSz]; omega) =
              if (gi - 4) % 2 = 0 then kCache.getD (c.layerStart + (gi - 4) / 2) #[]
              else vCache.getD (c.layerStart + (gi - 4) / 2) #[] := by
            simpa [Nat.add_zero] using hEqF
          exact (by congr 1; omega : frame[gi]'(by rw [hFrameSz]; omega) = frame[4 + (gi - 4)]'(by rw [hFrameSz]; omega)).trans h1
        have hLoc : (llmDecodeGraphInLocs P.L.bundle.bss ci c.layerStart c.layerCount)[gi]'(hInLocsSz.symm ▸ hgi) =
            (LLM_BASE_KVSLOT, (2 * (c.layerStart + (gi - 4) / 2) + (gi - 4) % 2) * P.L.bundle.bss.kvPersistBytes,
              P.L.bundle.bss.kvPersistBytes) := by
          have hIdx : gi < ([(LLM_BASE_BSS, if ci % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff, P.L.bundle.bss.xDecBytes),
              (LLM_BASE_BSS, P.L.bundle.bss.cosScratchOff, P.L.bundle.bss.ropeDecBytes),
              (LLM_BASE_BSS, P.L.bundle.bss.sinScratchOff, P.L.bundle.bss.ropeDecBytes),
              (LLM_BASE_BSS, P.L.bundle.bss.maskScratchOff, P.L.bundle.bss.maskDecBytes)] ++
              llmDecodeKvIns P.L.bundle.bss.kvPersistBytes c.layerStart c.layerCount).length := by
            simp [llmDecodeKvIns_length]; omega
          have hEq0 : (llmDecodeGraphInLocs P.L.bundle.bss ci c.layerStart c.layerCount)[gi]'(hInLocsSz.symm ▸ hgi) =
              ([(LLM_BASE_BSS, if ci % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff, P.L.bundle.bss.xDecBytes),
                (LLM_BASE_BSS, P.L.bundle.bss.cosScratchOff, P.L.bundle.bss.ropeDecBytes),
                (LLM_BASE_BSS, P.L.bundle.bss.sinScratchOff, P.L.bundle.bss.ropeDecBytes),
                (LLM_BASE_BSS, P.L.bundle.bss.maskScratchOff, P.L.bundle.bss.maskDecBytes)] ++
                llmDecodeKvIns P.L.bundle.bss.kvPersistBytes c.layerStart c.layerCount)[gi]'hIdx := rfl
          rw [hEq0, List.getElem_append_right (by simp; omega)]
          simp only [List.length_cons, List.length_nil]
          have hKv := llmDecodeKvIns_getElem P.L.bundle.bss.kvPersistBytes c.layerStart c.layerCount (gi - 4) (by omega)
          rw [hKv]; congr 1; congr 1; congr 1; omega
        rw [hLoc, hEqF']
        dsimp only [llmBaseAddr]
        simp only [show (LLM_BASE_KVSLOT == LLM_BASE_BSS) = false by decide,
          show (LLM_BASE_KVSLOT == LLM_BASE_WEIGHTS) = false by decide, Bool.false_eq_true, ↓reduceIte]
        rw [llmBssAddr_add]
        have hlLt : c.layerStart + (gi - 4) / 2 < spec.numLayers := by omega
        by_cases hEven : (gi - 4) % 2 = 0
        · simp only [hEven, ↓reduceIte, Nat.add_zero, Array.getD,
            show c.layerStart + (gi - 4) / 2 < kCache.size by omega, ↓reduceDIte]
          exact hkMem _ hlLt
        · have hOdd : (gi - 4) % 2 = 1 := by omega
          simp only [hOdd, show (1 = 0) = false by decide, Array.getD,
            show c.layerStart + (gi - 4) / 2 < vCache.size by omega, ↓reduceDIte]
          exact hvMem _ hlLt
    refine fn_run_chunk_chain_spec (P := P) (ctx := ctx) (B := B)
      (chunkDescOff := P.L.decTableOff + 64 * ci)
      (wBase := wBase) (kvSlotOff := P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride)
      (retPc := pcAt 1071) (frame := frame)
      (P.L.decChunkTable_at ci (P.decChunksLen.symm ▸ hci))
      hInLocs hInLocsSz hDstValid hDimsIn hNN hNorm hInputsMem
      (by simp [hrun]) rfl hmem hwt hAneOpen hSlotFds hAneSlots
      (by simp [readReg64_writeReg64_gpr])
      (by simp [readReg64_writeReg64_gpr, hx20])
      (by simp [readReg64_writeReg64_gpr, hx22])
      (by simp [readReg64_writeReg64_gpr, hx23])
      (by simp [readReg64_writeReg64_gpr, hx26])
      (by simp [readReg64_writeReg64_gpr]) ?_
    intro outSurfs s1 tr1 hEvalOk h1r h1pc hf1 hOutMem1 hOutUnch1 hos1 hdev1 hEx1 hOp1 hLd1 hCl1 h1reg
    have h1mem := llmMemOk_of_frame hmem hf1
    have h1code := h1mem.codeLoaded
    have h1wt := weightsMappedOk_of_frame hwt hf1
    -- Output dimensions from `P.chunksTotal.2.1`
    have hDimsOut : SurfacesHaveDims (llmLayerChunkOutDims spec 1 c.layerCount) outSurfs := by
      have hInD' : SurfacesHaveDims (llmLayerChunkInDims spec 1 c.layerCount) frame := hInDimsEq ▸ hDimsIn
      have hTot := P.chunksTotal.2.1 ⟨ci, hci⟩ frame hInD' hNN hNorm
      rcases hTot.2 with ⟨outs', hEv', hD'⟩
      have hEq : outs' = outSurfs := Except.ok.inj (hEv'.symm.trans hEvalOk)
      exact hEq ▸ hD'
    rcases hDimsOut with ⟨hOutSz0, hOutDimAt⟩
    have hOutSz : outSurfs.size = 1 + 2 * c.layerCount := by
      simp [llmLayerChunkOutDims] at hOutSz0; omega
    have hOut0Dim : SurfaceHasDims { c := spec.hiddenSize, h := 1, w := 1 } (outSurfs[0]'(by omega)) := by
      simpa [llmLayerChunkOutDims] using hOutDimAt ⟨0, by simp [llmLayerChunkOutDims]⟩
    have hOutKvDim : ∀ si (hsi : si < 2 * c.layerCount),
        SurfaceHasDims { c := spec.numKVHeads, h := 1, w := spec.headDim } (outSurfs[1 + si]'(by omega)) := by
      intro si hsi
      have h1 : SurfaceHasDims ((llmLayerChunkOutDims spec 1 c.layerCount)[1 + si]'(by simp [llmLayerChunkOutDims]; omega))
          (outSurfs[1 + si]'(by omega)) := hOutDimAt ⟨1 + si, by simp [llmLayerChunkOutDims]; omega⟩
      have hDimEq : (llmLayerChunkOutDims spec 1 c.layerCount)[1 + si]'(by simp [llmLayerChunkOutDims]; omega) =
          { c := spec.numKVHeads, h := 1, w := spec.headDim } := by
        unfold llmLayerChunkOutDims
        have hSub : si < (List.replicate c.layerCount
            ([{ c := spec.numKVHeads, h := 1, w := spec.headDim },
              { c := spec.numKVHeads, h := 1, w := spec.headDim }] : List Vane.Pe.TensorDims)).flatten.length := by simp; omega
        have hMem := List.getElem_mem hSub
        simp only [List.mem_flatten, List.mem_replicate] at hMem
        rcases hMem with ⟨_, ⟨_, rfl⟩, hm2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
        have hShift : ({ c := spec.hiddenSize, h := 1, w := 1 } ::
            (List.replicate c.layerCount
              ([{ c := spec.numKVHeads, h := 1, w := spec.headDim },
                { c := spec.numKVHeads, h := 1, w := spec.headDim }] : List Vane.Pe.TensorDims)).flatten)[1 + si]'(by simp; omega) =
            (List.replicate c.layerCount
              ([{ c := spec.numKVHeads, h := 1, w := spec.headDim },
                { c := spec.numKVHeads, h := 1, w := spec.headDim }] : List Vane.Pe.TensorDims)).flatten[si]'hSub := by
          have : 1 + si = si + 1 := by omega
          simp [this]
        rw [hShift]
        rcases hm2 with heq | heq <;> exact heq
      rwa [hDimEq] at h1
    -- Extract memory readouts from `hOutMem1`
    rcases hOutMem1 with ⟨hDstLen, hDstAt⟩
    let xOutOff := if ci % 2 == 0 then P.L.bundle.bss.xBufBOff else P.L.bundle.bss.xBufAOff
    have hOut0Mem1 : s1.cpu.mem.readBytes (llmBssAddr P.L xOutOff) P.L.bundle.bss.xDecBytes =
        surfaceToBytes (outSurfs[0]'(by omega)) := by
      have h0 := hDstAt 0 (by simp [llmDecodeDstOffs])
      simpa [llmDecodeDstOffs, xOutOff] using h0
    have hOutKvMem1 : ∀ si (hsi : si < 2 * c.layerCount),
        s1.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewDecBytes))
          P.L.bundle.bss.kvNewDecBytes = surfaceToBytes (outSurfs[1 + si]'(by omega)) := by
      intro si hsi
      have h1 : s1.cpu.mem.readBytes (llmBssAddr P.L ((llmDecodeDstOffs P.L.bundle.bss ci c.layerCount)[1 + si]'(by simp [llmDecodeDstOffs, llmLayerKvDsts_length]; omega)).1)
          ((llmDecodeDstOffs P.L.bundle.bss ci c.layerCount)[1 + si]'(by simp [llmDecodeDstOffs, llmLayerKvDsts_length]; omega)).2 =
          surfaceToBytes (outSurfs[1 + si]'(by omega)) :=
        hDstAt (1 + si) (by rw [hDstLen, hOutSz]; omega)
      have hEqLoc : (llmDecodeDstOffs P.L.bundle.bss ci c.layerCount)[1 + si]'(by simp [llmDecodeDstOffs, llmLayerKvDsts_length]; omega) =
          (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewDecBytes, P.L.bundle.bss.kvNewDecBytes) := by
        have hIdxS : (llmDecodeDstOffs P.L.bundle.bss ci c.layerCount)[1 + si]'(by simp [llmDecodeDstOffs, llmLayerKvDsts_length]; omega) =
            (llmDecodeDstOffs P.L.bundle.bss ci c.layerCount)[si + 1]'(by simp [llmDecodeDstOffs, llmLayerKvDsts_length]; omega) := by
          congr 1; omega
        rw [hIdxS]; unfold llmDecodeDstOffs; rw [List.getElem_cons_succ]
        exact llmLayerKvDsts_getElem _ _ _ si hsi
      rwa [hEqLoc] at h1
    -- Helper: registers preserved from `s` to `s1` (`16..28`)
    have h1_reg_eq : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
        s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => by
      rw [h1reg r hr1 hr2]
      have hne0 : r ≠ 0#5 := by intro h; subst h; simp at hr1
      have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
      have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
      simp [readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hne30, beq_false_of_ne hne0]
    -- Helper: `hOutUnch1` simplified for any address outside `loadArgs+320..400` and `[xBufAOff, kvBaseOff)`
    have h1_unch : ∀ a,
        (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
        s1.cpu.mem.read8 a = s.cpu.mem.read8 a := by
      intro a haLA haScr
      apply hOutUnch1 a haLA
      · intro k hk
        have hScrLe := B.hScratchLe
        exact haScr (P.L.bundle.bss.stageScratchOff + k) (by omega) (by omega)
      · intro p hp k hk
        have hpV := hDstValid.1 p hp
        exact haScr (p.1 + k) (by omega) (by omega)
    -- Step 1071..1073: `fn_check_nan_canon` on `xOutOff` (`xDecBytes`)
    have hDescTail := llmChunkDesc_tail_read64s h1mem (P.L.decChunkTable_at ci (P.decChunksLen.symm ▸ hci))
    have hRdXOut : (P.L.decChunks[ci]'(P.decChunksLen.symm ▸ hci)).xOutBssOff = xOutOff := by
      rw [B.hRodata.2.2.2.2.1, B.hXOut]
    have hRdStart : (P.L.decChunks[ci]'(P.decChunksLen.symm ▸ hci)).startIdx = c.layerStart := by
      rw [B.hRodata.2.2.2.2.2.1, B.hStart]
    have hRdCnt : (P.L.decChunks[ci]'(P.decChunksLen.symm ▸ hci)).count = c.layerCount := by
      rw [B.hRodata.2.2.2.2.2.2.1, B.hCount]
    have hCfg44 := llmCfg_at h1mem 44 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    have hXDecMod2 : P.L.bundle.bss.xDecBytes % 2 = 0 := by
      have h64 := llmSurfSpan_mod64 spec.hiddenSize 1 1
      rw [P.hBssFields.2.2.2.2.2.1]; omega
    have hXDecFit : xOutOff + P.L.bundle.bss.xDecBytes ≤ P.L.seg1MemSz := by
      have hLe := P.L.bssBounds.xDec_le_xBuf
      dsimp only [xOutOff]; split <;> omega
    refine ls_ldr64 1071 .x0 (.gpr 17#5) 32#64 (llmRodataAddr (P.L.decTableOff + 64 * ci) + 32#64)
      (llmBssAddr P.L xOutOff) h1r h1pc h1code
      (by rw [h1_reg_eq 17#5 (by decide) (by decide), hx17])
      hDescTail.1.1 (by rw [hDescTail.1.2.1, hRdXOut]) ?_
    refine ls_ldr64 1072 .x1 (.gpr 19#5) 0x160#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x160#64)
      (BitVec.ofNat 64 P.L.bundle.bss.xDecBytes) (by simp [h1r]) rfl h1code
      (by simp [readReg64_writeReg64_gpr, h1_reg_eq 19#5 (by decide) (by decide), hx19])
      hCfg44.1 hCfg44.2.1 ?_
    refine ls_bl 1073 589 0xfffffffffffff870#64 (by simp [h1r]) rfl h1code ?_
    refine fn_check_nan_canon_spec (ptr := llmBssAddr P.L xOutOff) (retPc := pcAt 1074)
      (n := P.L.bundle.bss.xDecBytes / 2) (by omega)
      (by simp [h1r]) rfl h1code
      (by simp [readReg64_writeReg64_gpr])
      (by simp [readReg64_writeReg64_gpr, show 2 * (P.L.bundle.bss.xDecBytes / 2) = P.L.bundle.bss.xDecBytes by omega])
      (by simp [readReg64_writeReg64_gpr])
      (llmBss_canRead h1mem (by omega)) (llmBss_canWrite h1mem (by omega)) ?_
    intro s2 h2r h2pc hf2 hOutUnch2 hos2 hdev2 h2reg hNanX
    have h2mem := llmMemOk_of_frame h1mem hf2
    have h2code := h2mem.codeLoaded
    have h2wt := weightsMappedOk_of_frame h1wt hf2
    have h2_reg_eq : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
        s2.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => by
      have hne : ∀ k, k < 15 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
        subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
      rw [h2reg r (hne 0 (by omega) (by omega)) (hne 1 (by omega) (by omega)) (hne 3 (by omega) (by omega))
        (hne 4 (by omega) (by omega)) (hne 9 (by omega) (by omega)) (hne 10 (by omega) (by omega))
        (hne 11 (by omega) (by omega)) (hne 12 (by omega) (by omega)) (hne 13 (by omega) (by omega))
        (hne 14 (by omega) (by omega))]
      have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
      have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
      simp only [setPC_readReg64, readReg64_writeReg64_gpr,
        beq_false_of_ne hne31, beq_false_of_ne hne30,
        beq_false_of_ne (hne 1 (by omega) (by omega)), beq_false_of_ne (hne 0 (by omega) (by omega)),
        Bool.false_eq_true, ↓reduceIte]
      exact h1_reg_eq r hr1 hr2
    have h2_unch : ∀ a,
        (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
        s2.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a haLA haScr => by
      rw [hOutUnch2 a fun j hj => by
        rw [llmBssAddr_add]
        have hLe := P.L.bssBounds.xDec_le_xBuf
        exact haScr (xOutOff + j) (by dsimp only [xOutOff]; split <;> omega) (by dsimp only [xOutOff]; split <;> omega)]
      exact h1_unch a haLA haScr
    -- Connect `firstNaNInSurface` of `memReadU16Surface` to `outSurfs[0]`
    have hOut0Sz : (outSurfs[0]'(by omega)).size = P.L.bundle.bss.xDecBytes / 2 := by
      rw [surfaceHasDims_size hOut0Dim]; dsimp only
      rw [← P.hBssFields.2.2.2.2.2.1]
    have hXOutBytesEq : s1.cpu.mem.readBytes (llmBssAddr P.L xOutOff) (2 * (P.L.bundle.bss.xDecBytes / 2)) =
        surfaceToBytes (outSurfs[0]'(by omega)) := by
      rwa [show 2 * (P.L.bundle.bss.xDecBytes / 2) = P.L.bundle.bss.xDecBytes by omega]
    have hNanXEq : firstNaNInSurface (memReadU16Surface s1.cpu.mem (llmBssAddr P.L xOutOff) (P.L.bundle.bss.xDecBytes / 2)) =
        firstNaNInSurface (outSurfs[0]'(by omega)) := by
      rw [← hOut0Sz]
      exact firstNaNInSurface_memRead_eq (hOut0Sz ▸ hXOutBytesEq)
    have hRunUnfold : runDecodeChunksAux spec srv.execCounts cos sin mask pos ci xCur kCache vCache execsAcc =
        match firstNaNInSurfaces outSurfs with
        | some elemOff =>
          some (DecodeChunksOutcome.nanFault ci.toUInt32 elemOff.toUInt32 (execsAcc + srv.execCounts.decodeSteps.getD ci 0))
        | none =>
          let xNext := canonicalizeNegZeroSurface (outSurfs.getD 0 #[])
          let (kCache', vCache') :=
            applyDecodeKVUpdatesAux spec outSurfs pos c.layerStart 0 c.layerCount kCache vCache
          runDecodeChunksAux spec srv.execCounts cos sin mask pos (ci + 1) xNext kCache' vCache'
            (execsAcc + srv.execCounts.decodeSteps.getD ci 0) := by
      conv => lhs; unfold runDecodeChunksAux
      simp only [hci, ↓reduceDIte]
      change (match evalOnnxBytes c.rawOnnx spec.compileOpts frame with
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
      rw [hEvalOk]
      simp [hOutSz]
    have hExecStepEq : srv.execCounts.decodeSteps.getD ci 0 = B.plan.stages.size := P.decStepsEq ci hci
    change (match firstNaNInSurface (memReadU16Surface s1.cpu.mem (llmBssAddr P.L xOutOff) (P.L.bundle.bss.xDecBytes / 2)) with
      | none => s2.cpu.readReg64 .x0 = 0#64 ∧
          s2.cpu.readReg64 .x1 = BitVec.ofNat 64 (P.L.bundle.bss.xDecBytes / 2) ∧
          memReadU16Surface s2.cpu.mem (llmBssAddr P.L xOutOff) (P.L.bundle.bss.xDecBytes / 2) =
            canonicalizeNegZeroSurface (memReadU16Surface s1.cpu.mem (llmBssAddr P.L xOutOff) (P.L.bundle.bss.xDecBytes / 2))
      | some badIdx => s2.cpu.readReg64 .x0 = 1#64 ∧ s2.cpu.readReg64 .x1 = BitVec.ofNat 64 badIdx) at hNanX
    cases hFX : firstNaNInSurface (outSurfs[0]'(by omega)) with
    | some badX =>
      rw [hNanXEq, hFX] at hNanX
      rcases hNanX with ⟨h2_x0, h2_x1⟩
      have hNanTot : firstNaNInSurfaces outSurfs = some badX := by
        unfold firstNaNInSurfaces
        have hCons : outSurfs.toList = (outSurfs[0]'(by omega)) :: outSurfs.toList.drop 1 := by
          cases hl : outSurfs.toList with
          | nil =>
            have hLenOut : outSurfs.toList.length = outSurfs.size := Array.length_toList
            rw [hl] at hLenOut; simp at hLenOut; omega
          | cons a rest =>
            simp only [List.drop_succ_cons, List.drop_zero, List.cons.injEq, and_true]
            have : outSurfs[0]'(by omega) = outSurfs.toList[0]'(by rw [Array.length_toList]; omega) := rfl
            rw [this]; simp [hl]
        rw [hCons]; unfold firstNaNInSurfacesAux; rw [hFX]; simp
      have hRunFin : runDecodeChunksAux spec srv.execCounts cos sin mask pos ci xCur kCache vCache execsAcc =
          some (.nanFault ci.toUInt32 badX.toUInt32 (execsAcc + B.plan.stages.size)) := by
        rw [hRunUnfold, hNanTot, hExecStepEq]
      -- Steps 1074 (cbnz true -> 1090), 1090..1094 (`dec_core_nan_x`)
      refine ls_cbnz_true 1074 1090 .x0 0x40#64 h2r h2pc h2code (by rw [h2_x0]; decide) ?_
      refine ls_movReg 1090 .x2 .x1 (BitVec.ofNat 64 badX) (by simp [h2r]) rfl h2code (by simp [h2_x1]) ?_
      refine ls_movReg 1091 .x1 (.gpr 16#5) (BitVec.ofNat 64 ci) (by simp [h2r]) rfl h2code
        (by simp [readReg64_writeReg64_gpr, h2_reg_eq 16#5 (by decide) (by decide), hx16]) ?_
      refine ls_movz 1092 .x0 1#16 0 1#64 (by simp [h2r]) rfl h2code ?_
      refine ls_movReg 1093 (.gpr 30#5) (.gpr 27#5) retPc (by simp [h2r]) rfl h2code
        (by simp [readReg64_writeReg64_gpr, h2_reg_eq 27#5 (by decide) (by decide), hx27]) ?_
      refine ls_ret 1094 retPc (by simp [h2r]) rfl h2code (by simp [readReg64_writeReg64_gpr]) ?_
      refine hcont (.nanFault ci.toUInt32 badX.toUInt32 (execsAcc + B.plan.stages.size)) _ tr1 hRunFin
        (by simp [h2r]) rfl (hf1.trans hf2)
        (fun a haLA haScr _ => h2_unch a haLA haScr)
        (hos2.trans hos1) (hdev2.trans hdev1) hOp1 hLd1 hCl1 ?_ ?_
      · intro r hr1 hr2 _
        have hne : ∀ k, k < 16 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
          subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
        have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
        have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
        simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          beq_false_of_ne hne31, beq_false_of_ne hne30,
          beq_false_of_ne (hne 0 (by omega) (by omega)), beq_false_of_ne (hne 1 (by omega) (by omega)),
          beq_false_of_ne (hne 2 (by omega) (by omega)), Bool.false_eq_true, ↓reduceIte]
        exact h2_reg_eq r (by omega) hr2
      · refine ⟨by simp [readReg64_writeReg64_gpr], ?_, ?_, by omega⟩
        · simp [readReg64_writeReg64_gpr]; rfl
        · simp [readReg64_writeReg64_gpr]; rfl
    | none =>
      rw [hNanXEq, hFX] at hNanX
      rcases hNanX with ⟨h2_x0, h2_x1, h2_xCanon⟩
      have h2_xNextMem : s2.cpu.mem.readBytes (llmBssAddr P.L xOutOff) P.L.bundle.bss.xDecBytes =
          surfaceToBytes (canonicalizeNegZeroSurface (outSurfs[0]'(by omega))) := by
        have h1 := readBytes_canonicalize_of_memRead (hOut0Sz ▸ hXOutBytesEq) (hOut0Sz ▸ h2_xCanon)
        rwa [hOut0Sz, show 2 * (P.L.bundle.bss.xDecBytes / 2) = P.L.bundle.bss.xDecBytes by omega] at h1
      -- Steps 1074 (cbnz false) .. 1081 (`fn_check_nan_canon` on `kvNewScratch`)
      have hCfg34 := llmCfg_bss_at h2mem 34 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
      have hCfg41 := llmCfg_at h2mem 41 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
      have hDescTail2 := hDescTail.2.2.of_frame hf2
      have hKvNewMod2 : P.L.bundle.bss.kvNewDecBytes % 2 = 0 := by
        have h64 := llmSurfSpan_mod64 spec.numKVHeads 1 spec.headDim
        rw [P.hBssFields.2.2.2.1]; omega
      have hKvNewTotLe : 2 * c.layerCount * P.L.bundle.bss.kvNewDecBytes ≤ P.L.bssBounds.kvNewScratchBytes :=
        P.hMaxDecLayers ci hci
      have hKvNewFit : P.L.bundle.bss.kvNewScratchOff + 2 * c.layerCount * P.L.bundle.bss.kvNewDecBytes ≤ P.L.seg1MemSz := by
        omega
      have hKvNewN : 2 * (2 * c.layerCount * (P.L.bundle.bss.kvNewDecBytes / 2)) =
          2 * c.layerCount * P.L.bundle.bss.kvNewDecBytes := by
        rw [← Nat.mul_assoc, Nat.mul_comm 2 (2 * c.layerCount), Nat.mul_assoc]; congr 1; omega
      have hOutKvMem2 : ∀ si (hsi : si < 2 * c.layerCount),
          s2.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewDecBytes))
            P.L.bundle.bss.kvNewDecBytes = surfaceToBytes (outSurfs[1 + si]'(by omega)) := by
        intro si hsi
        rw [← hOutKvMem1 si hsi]
        apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
        intro k hk1 _
        have hk : k < P.L.bundle.bss.kvNewDecBytes := by rw [readBytes_len] at hk1; exact hk1
        rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
        refine hOutUnch2 _ fun j hj => ?_
        rw [llmBssAddr_add]
        have hLe := P.L.bssBounds.xDec_le_xBuf
        have hSiEnd : (si + 1) * P.L.bundle.bss.kvNewDecBytes ≤ 2 * c.layerCount * P.L.bundle.bss.kvNewDecBytes :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hSiEnd
        exact llmBss_addr_ne_of_lt P.L (by omega) (by dsimp only [xOutOff]; split <;> omega)
          (by dsimp only [xOutOff]; split <;> omega)
      refine ls_cbnz_false 1074 .x0 0x40#64 h2r h2pc h2code h2_x0 ?_
      refine ls_movReg 1075 (.gpr 15#5) .x1 (BitVec.ofNat 64 (P.L.bundle.bss.xDecBytes / 2))
        (by simp [h2r]) rfl h2code (by simp [h2_x1]) ?_
      refine ls_ldr64 1076 .x0 (.gpr 19#5) 0x110#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x110#64)
        (llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff) (by simp [h2r]) rfl h2code
        (by simp [readReg64_writeReg64_gpr, h2_reg_eq 19#5 (by decide) (by decide), hx19])
        hCfg34.1 hCfg34.2.1 ?_
      refine ls_ldr64 1077 .x1 (.gpr 17#5) 48#64 (llmRodataAddr (P.L.decTableOff + 64 * ci) + 48#64)
        (BitVec.ofNat 64 c.layerCount) (by simp [h2r]) rfl h2code
        (by simp [readReg64_writeReg64_gpr, h2_reg_eq 17#5 (by decide) (by decide), hx17])
        hDescTail2.1 (by change s2.cpu.mem.read64 _ = _; rw [hDescTail2.2.1, hRdCnt]) ?_
      refine ls_addRegLsl 1078 .x1 .x1 .x1 0 (BitVec.ofNat 64 (2 * c.layerCount)) (by simp [h2r]) rfl h2code
        (by simp [readReg64_writeReg64_gpr, bv64_add_self_ofNat]) ?_
      refine ls_ldr64 1079 .x2 (.gpr 19#5) 0x148#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x148#64)
        (BitVec.ofNat 64 P.L.bundle.bss.kvNewDecBytes) (by simp [h2r]) rfl h2code
        (by simp [readReg64_writeReg64_gpr, h2_reg_eq 19#5 (by decide) (by decide), hx19])
        hCfg41.1 hCfg41.2.1 ?_
      refine ls_mul 1080 .x1 .x1 .x2 (BitVec.ofNat 64 (2 * c.layerCount * P.L.bundle.bss.kvNewDecBytes))
        (by simp [h2r]) rfl h2code
        (by simp [readReg64_writeReg64_gpr, bv64_mul_nat (a := 2 * c.layerCount) (b := P.L.bundle.bss.kvNewDecBytes) (by omega)]) ?_
      refine ls_bl 1081 589 0xfffffffffffff850#64 (by simp [h2r]) rfl h2code ?_
      apply srv_with_state; intro s2b hs2b
      have h2b_mem : s2b.cpu.mem = s2.cpu.mem := by rw [hs2b]; rfl
      have h2b_os : s2b.cpu.os = s2.cpu.os := by rw [hs2b]; rfl
      have h2b_dev : s2b.dev = s2.dev := by rw [hs2b]
      refine fn_check_nan_canon_spec (ptr := llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff)
        (retPc := pcAt 1082) (n := 2 * c.layerCount * (P.L.bundle.bss.kvNewDecBytes / 2))
        (by omega) (by rw [hs2b]; simp [h2r]) (by rw [hs2b]; rfl) (h2b_mem ▸ h2code)
        (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
        (by rw [hs2b]; simp [readReg64_writeReg64_gpr, hKvNewN])
        (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
        (h2b_mem ▸ llmBss_canRead h2mem (by rw [hKvNewN]; exact hKvNewFit))
        (h2b_mem ▸ llmBss_canWrite h2mem (by rw [hKvNewN]; exact hKvNewFit)) ?_
      intro s3 h3r h3pc hf3' hOutUnch3' hos3' hdev3' h3reg hNanKv
      have hf3 : MemFramePreserved s2.cpu.mem s3.cpu.mem := h2b_mem ▸ hf3'
      have hOutUnch3 : ∀ a, (∀ j < 2 * (2 * c.layerCount * (P.L.bundle.bss.kvNewDecBytes / 2)),
          a ≠ llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff + BitVec.ofNat 64 j) →
          s3.cpu.mem.read8 a = s2.cpu.mem.read8 a := fun a ha => (hOutUnch3' a ha).trans (by rw [h2b_mem])
      have hos3 : s3.cpu.os = s2.cpu.os := hos3'.trans h2b_os
      have hdev3 : s3.dev = s2.dev := hdev3'.trans h2b_dev
      have h3mem := llmMemOk_of_frame h2mem hf3
      have h3code := h3mem.codeLoaded
      have h3wt := weightsMappedOk_of_frame h2wt hf3
      have h3_x15 : s3.cpu.readReg64 (.gpr 15#5) = BitVec.ofNat 64 (P.L.bundle.bss.xDecBytes / 2) := by
        rw [h3reg 15#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2b]
        simp [readReg64_writeReg64_gpr]
      have h3_reg_eq : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
          s3.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => by
        have hne : ∀ k, k < 16 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
          subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
        rw [h3reg r (hne 0 (by omega) (by omega)) (hne 1 (by omega) (by omega)) (hne 3 (by omega) (by omega))
          (hne 4 (by omega) (by omega)) (hne 9 (by omega) (by omega)) (hne 10 (by omega) (by omega))
          (hne 11 (by omega) (by omega)) (hne 12 (by omega) (by omega)) (hne 13 (by omega) (by omega))
          (hne 14 (by omega) (by omega)), hs2b]
        have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
        have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
        simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          beq_false_of_ne hne31, beq_false_of_ne hne30,
          beq_false_of_ne (hne 15 (by omega) (by omega)), beq_false_of_ne (hne 2 (by omega) (by omega)),
          beq_false_of_ne (hne 1 (by omega) (by omega)), beq_false_of_ne (hne 0 (by omega) (by omega)),
          Bool.false_eq_true, ↓reduceIte]
        exact h2_reg_eq r hr1 hr2
      have h3_unch : ∀ a,
          (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
          (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
          s3.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a haLA haScr => by
        rw [hOutUnch3 a fun j hj => by
          rw [llmBssAddr_add]
          exact haScr (P.L.bundle.bss.kvNewScratchOff + j) (by omega) (by omega)]
        exact h2_unch a haLA haScr
      -- Connect `firstNaNInSurface` of `kvNewScratch` to `firstNaNInSurfacesAux (outSurfs.toList.drop 1) 0`
      have hTailLen : (outSurfs.toList.drop 1).length = 2 * c.layerCount := by
        simp [hOutSz]
      have hKvHalfEq : ∀ si (hsi : si < 2 * c.layerCount),
          (outSurfs[1 + si]'(by omega)).size = P.L.bundle.bss.kvNewDecBytes / 2 := fun si hsi => by
        rw [surfaceHasDims_size (hOutKvDim si hsi)]; dsimp only; rw [← P.hBssFields.2.2.2.1]
      have hNanKvEq : firstNaNInSurface
            (memReadU16Surface s2.cpu.mem (llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff)
              (2 * c.layerCount * (P.L.bundle.bss.kvNewDecBytes / 2))) =
          firstNaNInSurfacesAux (outSurfs.toList.drop 1) 0 := by
        have h1 := firstNaNInSurfacesAux_eq_memRead s2.cpu.mem
          (llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff)
          (P.L.bundle.bss.kvNewDecBytes / 2) 0 (outSurfs.toList.drop 1)
          (fun sf hsf => by
            obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hsf
            have hj' : j < 2 * c.layerCount := hTailLen ▸ hj
            simpa [List.getElem_drop, Nat.add_comm] using hKvHalfEq j hj')
          (fun j hj => by
            have hj' : j < 2 * c.layerCount := hTailLen ▸ hj
            rw [llmBssAddr_add, show 2 * (P.L.bundle.bss.kvNewDecBytes / 2) = P.L.bundle.bss.kvNewDecBytes by omega]
            simpa [List.getElem_drop, Nat.add_comm] using hOutKvMem2 j hj')
        rw [hTailLen] at h1
        simpa using h1.symm
      have hSurfsSplit : firstNaNInSurfaces outSurfs =
          (firstNaNInSurfacesAux (outSurfs.toList.drop 1) 0).map (fun k => P.L.bundle.bss.xDecBytes / 2 + k) := by
        unfold firstNaNInSurfaces
        have hCons : outSurfs.toList = (outSurfs[0]'(by omega)) :: outSurfs.toList.drop 1 := by
          cases hl : outSurfs.toList with
          | nil =>
            have hLenOut : outSurfs.toList.length = outSurfs.size := Array.length_toList
            rw [hl] at hLenOut; simp at hLenOut; omega
          | cons a rest =>
            simp only [List.drop_succ_cons, List.drop_zero, List.cons.injEq, and_true]
            have : outSurfs[0]'(by omega) = outSurfs.toList[0]'(by rw [Array.length_toList]; omega) := rfl
            rw [this]; simp [hl]
        rw [hCons]
        conv => lhs; unfold firstNaNInSurfacesAux
        rw [hFX, hOut0Sz, Nat.zero_add]
        have hShift : ∀ (xs : List (Machine.Surface UInt16)) (a b : Nat),
            firstNaNInSurfacesAux xs (a + b) = (firstNaNInSurfacesAux xs b).map (fun k => a + k) := by
          intro xs; induction xs with
          | nil => intro a b; rfl
          | cons sf rest ihx =>
            intro a b; unfold firstNaNInSurfacesAux
            cases firstNaNInSurface sf with
            | some idx => simp [Nat.add_assoc]
            | none => rw [show a + b + sf.size = a + (b + sf.size) by omega, ihx a (b + sf.size)]
        simpa using hShift (outSurfs.toList.drop 1) (P.L.bundle.bss.xDecBytes / 2) 0
      rw [h2b_mem] at hNanKv
      dsimp only at hNanKv
      cases hFKv : firstNaNInSurfacesAux (outSurfs.toList.drop 1) 0 with
      | some badKv =>
        rw [hNanKvEq, hFKv] at hNanKv
        rcases hNanKv with ⟨h3_x0, h3_x1⟩
        have hNanTot : firstNaNInSurfaces outSurfs = some (P.L.bundle.bss.xDecBytes / 2 + badKv) := by
          rw [hSurfsSplit, hFKv]; rfl
        have hRunFin : runDecodeChunksAux spec srv.execCounts cos sin mask pos ci xCur kCache vCache execsAcc =
            some (.nanFault ci.toUInt32 (P.L.bundle.bss.xDecBytes / 2 + badKv).toUInt32 (execsAcc + B.plan.stages.size)) := by
          rw [hRunUnfold, hNanTot, hExecStepEq]
        -- Steps 1082 (cbnz true -> 1095), 1095..1099 (`dec_core_nan_kv`)
        refine ls_cbnz_true 1082 1095 .x0 0x34#64 h3r h3pc h3code (by rw [h3_x0]; decide) ?_
        refine ls_addRegLsl 1095 .x2 (.gpr 15#5) .x1 0 (BitVec.ofNat 64 (P.L.bundle.bss.xDecBytes / 2 + badKv))
          (by simp [h3r]) rfl h3code (by simp [h3_x15, h3_x1, bv64_add_ofNat_pack]) ?_
        refine ls_movReg 1096 .x1 (.gpr 16#5) (BitVec.ofNat 64 ci) (by simp [h3r]) rfl h3code
          (by simp [readReg64_writeReg64_gpr, h3_reg_eq 16#5 (by decide) (by decide), hx16]) ?_
        refine ls_movz 1097 .x0 1#16 0 1#64 (by simp [h3r]) rfl h3code ?_
        refine ls_movReg 1098 (.gpr 30#5) (.gpr 27#5) retPc (by simp [h3r]) rfl h3code
          (by simp [readReg64_writeReg64_gpr, h3_reg_eq 27#5 (by decide) (by decide), hx27]) ?_
        refine ls_ret 1099 retPc (by simp [h3r]) rfl h3code (by simp [readReg64_writeReg64_gpr]) ?_
        refine hcont (.nanFault ci.toUInt32 (P.L.bundle.bss.xDecBytes / 2 + badKv).toUInt32 (execsAcc + B.plan.stages.size))
          _ tr1 hRunFin (by simp [h3r]) rfl (hf1.trans (hf2.trans hf3))
          (fun a haLA haScr _ => h3_unch a haLA haScr)
          (hos3.trans (hos2.trans hos1)) (hdev3.trans (hdev2.trans hdev1)) hOp1 hLd1 hCl1 ?_ ?_
        · intro r hr1 hr2 _
          have hne : ∀ k, k < 16 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
            subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
          have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
          have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
          simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            beq_false_of_ne hne31, beq_false_of_ne hne30,
            beq_false_of_ne (hne 0 (by omega) (by omega)), beq_false_of_ne (hne 1 (by omega) (by omega)),
            beq_false_of_ne (hne 2 (by omega) (by omega)), Bool.false_eq_true, ↓reduceIte]
          exact h3_reg_eq r (by omega) hr2
        · refine ⟨by simp [readReg64_writeReg64_gpr], ?_, ?_, by omega⟩
          · simp [readReg64_writeReg64_gpr]; rfl
          · simp only [setPC_readReg64, readReg64_writeReg64_gpr,
              show (2#5 == 31#5) = false by decide, show (2#5 == 30#5) = false by decide,
              show (2#5 == 0#5) = false by decide, show (2#5 == 1#5) = false by decide,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
      | none =>
        rw [hNanKvEq, hFKv] at hNanKv
        rcases hNanKv with ⟨h3_x0, _, h3_kvCanon⟩
        have hNanTot : firstNaNInSurfaces outSurfs = none := by rw [hSurfsSplit, hFKv]; rfl
        have hOutKvNN : ∀ si (hsi : si < 2 * c.layerCount), firstNaNInSurface (outSurfs[1 + si]'(by omega)) = none := by
          have hAllNone : ∀ (xs : List (Machine.Surface UInt16)) (b : Nat),
              firstNaNInSurfacesAux xs b = none → ∀ sf ∈ xs, firstNaNInSurface sf = none := by
            intro xs; induction xs with
            | nil => intro _ _ _ hm; cases hm
            | cons sf rest ihx =>
              intro b hnone x hx
              unfold firstNaNInSurfacesAux at hnone
              cases hsf : firstNaNInSurface sf with
              | some _ => rw [hsf] at hnone; cases hnone
              | none =>
                rw [hsf] at hnone
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact hsf
                · exact ihx (b + sf.size) hnone x hx'
          intro si hsi
          have hMem : outSurfs[1 + si]'(by omega) ∈ outSurfs.toList.drop 1 := by
            have hGet := List.getElem_mem (l := outSurfs.toList.drop 1) (n := si) (by rw [hTailLen]; exact hsi)
            simpa [List.getElem_drop, Nat.add_comm] using hGet
          exact hAllNone _ 0 hFKv _ hMem
        have h3_kvCanonSlice : ∀ si (hsi : si < 2 * c.layerCount),
            s3.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewDecBytes))
              P.L.bundle.bss.kvNewDecBytes =
              surfaceToBytes (canonicalizeNegZeroSurface (outSurfs[1 + si]'(by omega))) := by
          intro si hsi
          have h1 := readBytes_canonicalize_slice (m := s2.cpu.mem) (m' := s3.cpu.mem)
            (kvBase := llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff)
            (kvHalf := P.L.bundle.bss.kvNewDecBytes / 2) (cnt := 2 * c.layerCount)
            (j := si) (sf := outSurfs[1 + si]'(by omega))
            hsi (hKvHalfEq si hsi)
            (by rw [llmBssAddr_add, show 2 * (P.L.bundle.bss.kvNewDecBytes / 2) = P.L.bundle.bss.kvNewDecBytes by omega]
                exact hOutKvMem2 si hsi)
            h3_kvCanon
          rwa [llmBssAddr_add, show 2 * (P.L.bundle.bss.kvNewDecBytes / 2) = P.L.bundle.bss.kvNewDecBytes by omega] at h1
        -- Steps 1082 (cbnz false) .. 1086 (`fn_write_kv_decode`)
        have hDescMid3 := hDescTail.2.1.of_frame (hf2.trans hf3)
        have hDescCnt3 := hDescTail.2.2.of_frame (hf2.trans hf3)
        have hCfg18 := llmCfg_at h3mem 18 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
        have hCfg43 := llmCfg_at h3mem 43 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
        have hCfg60 := llmCfg_at h3mem 60 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
        have hCfg34_3 := llmCfg_bss_at h3mem 34 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
        have hCfg39 := llmCfg_at h3mem 39 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
        have hCfg41_3 := llmCfg_at h3mem 41 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
        have hCfg23 := llmCfg_at h3mem 23 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
        have hRowMod8 : P.L.bundle.bss.kvRowBytes % 8 = 0 := by
          rw [P.hBssFields.1]; unfold llmSurfRow; have h := alignUp64_mod (2 * spec.headDim); omega
        have hPersPlaneLe : P.L.bundle.bss.kvRowBytes ≤ (spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes :=
          Nat.le_mul_of_pos_left _ (by omega)
        have hHeadsPersLe : spec.numKVHeads * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) ≤ P.L.bundle.bss.kvPersistBytes := by
          rw [P.hBssFields.2.1, P.hBssFields.1]; exact Nat.le_refl _
        have hMulDstLt : (2 * c.layerStart + 2 * c.layerCount) * P.L.bundle.bss.kvPersistBytes < 2 ^ 64 := by
          have h1 : (2 * c.layerStart + 2 * c.layerCount) * P.L.bundle.bss.kvPersistBytes ≤ P.L.bundle.bss.kvSlotStride := by
            rw [P.L.bssBounds.kvSlotStride_eq]
            have hM : (2 * c.layerStart + 2 * c.layerCount) ≤ spec.numLayers * 2 := by omega
            exact Nat.mul_le_mul_right _ hM
          omega
        refine ls_cbnz_false 1082 .x0 0x34#64 h3r h3pc h3code h3_x0 ?_
        refine ls_ldr64 1083 .x0 (.gpr 17#5) 40#64 (llmRodataAddr (P.L.decTableOff + 64 * ci) + 40#64)
          (BitVec.ofNat 64 c.layerStart) (by simp [h3r]) rfl h3code
          (by simp [h3_reg_eq 17#5 (by decide) (by decide), hx17])
          hDescMid3.1 (by change s3.cpu.mem.read64 _ = _; rw [hDescMid3.2.1, hRdStart]) ?_
        refine ls_ldr64 1084 .x1 (.gpr 17#5) 48#64 (llmRodataAddr (P.L.decTableOff + 64 * ci) + 48#64)
          (BitVec.ofNat 64 c.layerCount) (by simp [h3r]) rfl h3code
          (by simp [readReg64_writeReg64_gpr, h3_reg_eq 17#5 (by decide) (by decide), hx17])
          hDescCnt3.1 (by change s3.cpu.mem.read64 _ = _; rw [hDescCnt3.2.1, hRdCnt]) ?_
        refine ls_movReg 1085 .x2 (.gpr 18#5) (BitVec.ofNat 64 pos) (by simp [h3r]) rfl h3code
          (by simp [readReg64_writeReg64_gpr, h3_reg_eq 18#5 (by decide) (by decide), hx18]) ?_
        refine ls_bl 1086 935 0xfffffffffffffda4#64 (by simp [h3r]) rfl h3code ?_
        apply srv_with_state; intro s3b hs3b
        have h3b_mem : s3b.cpu.mem = s3.cpu.mem := by rw [hs3b]; rfl
        have h3b_os : s3b.cpu.os = s3.cpu.os := by rw [hs3b]; rfl
        have h3b_dev : s3b.dev = s3.dev := by rw [hs3b]
        have hPersPosFit : ∀ (hPLt : pos < spec.ctxLen - 1),
            pos * P.L.bundle.bss.kvRowBytes + P.L.bundle.bss.kvRowBytes ≤ (spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes := fun hPLt => by
          have h1 : (pos + 1) * P.L.bundle.bss.kvRowBytes ≤ (spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; exact h1
        have hKvCellInSlot : ∀ (hPLt : pos < spec.ctxLen - 1) (si : Nat) (_hsi : si < 2 * c.layerCount)
            (h : Nat) (hh : h < spec.numKVHeads),
            2 * c.layerStart * P.L.bundle.bss.kvPersistBytes +
              (si * P.L.bundle.bss.kvPersistBytes + pos * P.L.bundle.bss.kvRowBytes +
                h * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes)) + P.L.bundle.bss.kvRowBytes ≤
              P.L.bundle.bss.kvSlotStride := by
          intro hPLt si hsi h hh
          have hPf := hPersPosFit hPLt
          have hH1 : (h + 1) * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) ≤ P.L.bundle.bss.kvPersistBytes := by
            have hM := Nat.mul_le_mul_right ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) (by omega : h + 1 ≤ spec.numKVHeads)
            exact Nat.le_trans hM hHeadsPersLe
          rw [Nat.add_mul, Nat.one_mul] at hH1
          have hS1 : (2 * c.layerStart + si + 1) * P.L.bundle.bss.kvPersistBytes ≤ P.L.bundle.bss.kvSlotStride := by
            rw [P.L.bssBounds.kvSlotStride_eq]
            exact Nat.mul_le_mul_right _ (by omega : 2 * c.layerStart + si + 1 ≤ spec.numLayers * 2)
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at hS1
          omega
        have hSrcCellInNew : ∀ (si : Nat) (hsi : si < 2 * c.layerCount) (h : Nat) (hh : h < spec.numKVHeads),
            si * P.L.bundle.bss.kvNewDecBytes + h * P.L.bundle.bss.kvRowBytes + P.L.bundle.bss.kvRowBytes ≤
              2 * c.layerCount * P.L.bundle.bss.kvNewDecBytes := by
          intro si hsi h hh
          have hH1 : (h + 1) * P.L.bundle.bss.kvRowBytes ≤ P.L.bundle.bss.kvNewDecBytes := by
            rw [P.hBssFields.2.2.2.1, P.hBssFields.1]; unfold llmSurfSpan llmSurfPlane
            rw [Nat.one_mul]; exact Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hH1
          have hS1 : (si + 1) * P.L.bundle.bss.kvNewDecBytes ≤ 2 * c.layerCount * P.L.bundle.bss.kvNewDecBytes :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at hS1
          omega
        have hPosPoisV : POS_POISONED.toNat = 2 ^ 32 - 1 := rfl
        have hRowPos : 0 < P.L.bundle.bss.kvRowBytes := by
          rw [P.hBssFields.1]; unfold llmSurfRow
          exact Nat.lt_of_lt_of_le (by have hH := specValid_headDimPos P.specValid; omega) (alignUp64_ge (2 * spec.headDim))
        have hPersPos : 0 < P.L.bundle.bss.kvPersistBytes :=
          Nat.lt_of_lt_of_le (Nat.mul_pos (specValid_numKVHeadsPos P.specValid) (Nat.mul_pos (by omega) hRowPos)) hHeadsPersLe
        refine fn_write_kv_decode_spec
          (cfgPtr := BitVec.ofNat 64 LLM_CFG_VADDR)
          (kvSlotBase := llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride))
          (kvNewScratch := llmBssAddr P.L P.L.bundle.bss.kvNewScratchOff)
          (retPc := pcAt 1087)
          (layerStart := c.layerStart) (layerCount := c.layerCount) (pos := pos)
          (ctxLen := spec.ctxLen) (kvRowBytes := P.L.bundle.bss.kvRowBytes)
          (persistPlaneBytes := (spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes)
          (kvPersistBytes := P.L.bundle.bss.kvPersistBytes)
          (kvNewDecBytes := P.L.bundle.bss.kvNewDecBytes)
          (numKVHeads := spec.numKVHeads)
          (by omega) (by omega) (by omega)
          (by have hP : P.L.bundle.bss.kvPersistBytes < 2 ^ 64 := by
                have h1 : 1 * P.L.bundle.bss.kvPersistBytes ≤ P.L.bundle.bss.kvSlotStride := by
                  rw [P.L.bssBounds.kvSlotStride_eq]; exact Nat.mul_le_mul_right _ (by have := specValid_numLayersPos P.specValid; omega)
                omega
              have h1 : spec.numKVHeads ≤ spec.numKVHeads * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) :=
                Nat.le_mul_of_pos_right _ (Nat.mul_pos (by omega) hRowPos)
              omega)
          (by have h1 : 2 * c.layerCount ≤ (2 * c.layerStart + 2 * c.layerCount) * P.L.bundle.bss.kvPersistBytes :=
                Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ hPersPos)
              omega) hRowMod8 hPersPlaneLe
          (by have h1 : (spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes ≤ P.L.bundle.bss.kvPersistBytes :=
                Nat.le_trans (Nat.le_mul_of_pos_left _ (specValid_numKVHeadsPos P.specValid)) hHeadsPersLe
              have h2 : P.L.bundle.bss.kvPersistBytes ≤ P.L.bundle.bss.kvSlotStride := by
                rw [P.L.bssBounds.kvSlotStride_eq]; exact Nat.le_mul_of_pos_left _ (by have := specValid_numLayersPos P.specValid; omega)
              omega)
          hPersPosFit hHeadsPersLe hMulDstLt
          (fun hPLt s1' hs1' h1' hh1' i hi s2' hs2' h2' hh2' j hj => by
            rw [llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]
            have hIn1 := hKvCellInSlot hPLt s1' hs1' h1' hh1'
            have hIn2 := hSrcCellInNew s2' hs2' h2' hh2'
            exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (by rw [hs3b]; simp [h3r]) (by rw [hs3b]; rfl) (h3b_mem ▸ h3code)
          (by rw [hs3b]; simp [readReg64_writeReg64_gpr])
          (by rw [hs3b]; simp [readReg64_writeReg64_gpr])
          (by rw [hs3b]; simp [readReg64_writeReg64_gpr])
          (by rw [hs3b]; simp [readReg64_writeReg64_gpr, h3_reg_eq 19#5 (by decide) (by decide), hx19])
          (by rw [hs3b]; simp [readReg64_writeReg64_gpr, h3_reg_eq 26#5 (by decide) (by decide), hx26])
          (by rw [hs3b]; simp [readReg64_writeReg64_gpr])
          (h3b_mem ▸ hCfg18) (h3b_mem ▸ hCfg43) (h3b_mem ▸ hCfg60) (h3b_mem ▸ hCfg34_3)
          (h3b_mem ▸ hCfg39) (h3b_mem ▸ hCfg41_3) (h3b_mem ▸ hCfg23)
          (fun _ si hsi h hh => by
            rw [h3b_mem, llmBssAddr_add]; have hIn := hSrcCellInNew si hsi h hh
            exact llmBss_canRead h3mem (by omega))
          (fun hPLt si hsi h hh => by
            rw [h3b_mem, llmBssAddr_add, llmBssAddr_add]; have hIn := hKvCellInSlot hPLt si hsi h hh
            exact llmBss_canWrite h3mem (by omega)) ?_
        intro s4 h4r h4pc hf4' hWriteKv hos4' hdev4' h4reg
        have hf4 : MemFramePreserved s3.cpu.mem s4.cpu.mem := h3b_mem ▸ hf4'
        rw [h3b_mem] at hWriteKv
        have hos4 : s4.cpu.os = s3.cpu.os := hos4'.trans h3b_os
        have hdev4 : s4.dev = s3.dev := hdev4'.trans h3b_dev
        have h4mem := llmMemOk_of_frame h3mem hf4
        have h4code := h4mem.codeLoaded
        have h4wt := weightsMappedOk_of_frame h3wt hf4
        have h4_reg_eq : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
            s4.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => by
          rw [h4reg r hr1 hr2, hs3b]
          have hne : ∀ k, k < 16 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
            subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
          have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
          have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
          simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            beq_false_of_ne hne31, beq_false_of_ne hne30,
            beq_false_of_ne (hne 2 (by omega) (by omega)), beq_false_of_ne (hne 1 (by omega) (by omega)),
            beq_false_of_ne (hne 0 (by omega) (by omega)), Bool.false_eq_true, ↓reduceIte]
          exact h3_reg_eq r hr1 hr2
        -- Memory unchanged outside `kvSlot[slotIdx]` from `s3` to `s4`
        have h4_unch_not_kv : ∀ a,
            (∀ off < P.L.bundle.bss.kvSlotStride,
              a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off)) →
            s4.cpu.mem.read8 a = s3.cpu.mem.read8 a := by
          intro a haKv
          by_cases hPLt : pos < spec.ctxLen - 1
          · simp only [hPLt, ↓reduceIte] at hWriteKv
            refine hWriteKv.2 a fun si hsi h hh b hb => ?_
            rw [llmBssAddr_add, llmBssAddr_add]
            have hIn := hKvCellInSlot hPLt si hsi h hh
            have hEq : P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
                2 * c.layerStart * P.L.bundle.bss.kvPersistBytes +
                (si * P.L.bundle.bss.kvPersistBytes + pos * P.L.bundle.bss.kvRowBytes +
                  h * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) + b) =
                P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
                (2 * c.layerStart * P.L.bundle.bss.kvPersistBytes +
                 si * P.L.bundle.bss.kvPersistBytes + pos * P.L.bundle.bss.kvRowBytes +
                 h * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) + b) := by omega
            rw [hEq]; exact haKv _ (by omega)
          · simp only [hPLt, ↓reduceIte] at hWriteKv; rw [hWriteKv]
        have h4_unch_bss_lt_kv : ∀ off < P.L.bundle.bss.kvBaseOff,
            s4.cpu.mem.read8 (llmBssAddr P.L off) = s3.cpu.mem.read8 (llmBssAddr P.L off) := fun off hoff =>
          h4_unch_not_kv _ fun off' hoff' => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
        -- Updated `kCache'`, `vCache'` invariant via `llmSlotMatchesMem_after_writeKVDecode`
        have hkMem3 : ∀ l (hl : l < spec.numLayers),
            s3.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
              (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
              surfaceToBytes (kCache[l]'(hkSz.symm ▸ hl)) := by
          intro l hl; rw [← hkMem l hl]
          apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
          intro k hk1 _; have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
          rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
          have hIn := P.L.bssBounds.kvLayerSurface_in_slot slotIdx l hl false
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hIn
          exact h3_unch _ (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            (fun off ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
        have hvMem3 : ∀ l (hl : l < spec.numLayers),
            s3.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
              (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
              surfaceToBytes (vCache[l]'(hvSz.symm ▸ hl)) := by
          intro l hl; rw [← hvMem l hl]
          apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
          intro k hk1 _; have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
          rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
          have hIn := P.L.bssBounds.kvLayerSurface_in_slot slotIdx l hl true
          simp only [↓reduceIte] at hIn
          exact h3_unch _ (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            (fun off ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
        have hKvUpd := llmSlotMatchesMem_after_writeKVDecode P hs hPosLt hCBnd.2 hkSz hvSz
          hkD hvD hkC hvC hkMem3 hvMem3 hOutSz hOutKvDim hOutKvNN h3_kvCanonSlice hWriteKv
        let xNext := canonicalizeNegZeroSurface (outSurfs.getD 0 #[])
        have hXNextEq : xNext = canonicalizeNegZeroSurface (outSurfs[0]'(by omega)) := by
          dsimp only [xNext]; simp [Array.getD, show 0 < outSurfs.size by omega]
        have hXNextD : SurfaceHasDims { c := spec.hiddenSize, h := 1, w := 1 } xNext := by
          rw [hXNextEq]; exact surfaceHasDims_canonicalize hOut0Dim
        have hXNextC : SurfaceClean xNext := by
          rw [hXNextEq]; exact surfaceClean_canonicalizeNegZeroSurface hFX
        have hXOutNextEq : (if (ci + 1) % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff) = xOutOff := by
          dsimp only [xOutOff]
          by_cases he : ci % 2 = 0
          · simp [he, show (ci + 1) % 2 = 1 by omega]
          · simp [show ci % 2 = 1 by omega, show (ci + 1) % 2 = 0 by omega]
        have h4_xNextMem : s4.cpu.mem.readBytes (llmBssAddr P.L (if (ci + 1) % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff))
            P.L.bundle.bss.xDecBytes = surfaceToBytes xNext := by
          rw [hXOutNextEq, hXNextEq, ← h2_xNextMem]
          apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
          intro k hk1 _; have hk : k < P.L.bundle.bss.xDecBytes := by rw [readBytes_len] at hk1; exact hk1
          rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
          have hLe := P.L.bssBounds.xDec_le_xBuf
          have hLtKv : xOutOff + k < P.L.bundle.bss.kvBaseOff := by dsimp only [xOutOff]; split <;> omega
          exact (h4_unch_bss_lt_kv _ hLtKv).trans <|
            hOutUnch3 _ fun j hj => by
              rw [llmBssAddr_add]
              exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by dsimp only [xOutOff]; split <;> omega)
        have h4_unch_mid : ∀ off, P.L.bundle.bss.cosScratchOff ≤ off → off < P.L.bundle.bss.kvNewScratchOff →
            s4.cpu.mem.read8 (llmBssAddr P.L off) = s.cpu.mem.read8 (llmBssAddr P.L off) := by
          intro off ho1 ho2
          clear hKvUpd hWriteKv hkMem3 hvMem3 h3_kvCanonSlice hOutKvMem2 hOutKvMem1 h2_xNextMem h4_xNextMem hNanKvEq hSurfsSplit hRunUnfold hInputsMem hAllClean hDimsIn
          have hXLe := P.L.bssBounds.xDec_le_xBuf
          have hScrLe := B.hScratchLe
          have hKvTot := hKvNewTotLe
          have hXEnd : xOutOff + P.L.bundle.bss.xDecBytes ≤ P.L.bundle.bss.cosScratchOff := by
            dsimp only [xOutOff]; split <;> omega
          have hXDecFit' : xOutOff + 2 * (P.L.bundle.bss.xDecBytes / 2) ≤ P.L.seg1MemSz := by omega
          have hOffLtSeg : off < P.L.seg1MemSz := by omega
          have hOffLtKvBase : off < P.L.bundle.bss.kvBaseOff := by omega
          have hLaEnd : P.L.bundle.bss.loadArgsOff + 320 + 80 ≤ P.L.bundle.bss.cosScratchOff := by omega
          have hKvNewEnd : P.L.bundle.bss.kvNewScratchOff + 2 * (2 * c.layerCount * (P.L.bundle.bss.kvNewDecBytes / 2)) ≤ P.L.seg1MemSz := by
            rw [hKvNewN]; exact hKvNewFit
          have hScrEnd : P.L.bundle.bss.stageScratchOff + P.L.bssBounds.stageScratchBytes ≤ P.L.seg1MemSz := by omega
          have hKvNewLeScr : P.L.bundle.bss.kvNewScratchOff ≤ P.L.bundle.bss.stageScratchOff := by omega
          have h43 : s4.cpu.mem.read8 (llmBssAddr P.L off) = s3.cpu.mem.read8 (llmBssAddr P.L off) :=
            h4_unch_bss_lt_kv off hOffLtKvBase
          have h32 : s3.cpu.mem.read8 (llmBssAddr P.L off) = s2.cpu.mem.read8 (llmBssAddr P.L off) :=
            hOutUnch3 _ fun j hj => by
              rw [llmBssAddr_add]
              exact llmBss_addr_ne_of_lt P.L hOffLtSeg (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hKvNewEnd)
                (Nat.ne_of_lt (Nat.lt_of_lt_of_le ho2 (Nat.le_add_right _ _)))
          have h21 : s2.cpu.mem.read8 (llmBssAddr P.L off) = s1.cpu.mem.read8 (llmBssAddr P.L off) :=
            hOutUnch2 _ fun j hj => by
              rw [llmBssAddr_add]
              exact (llmBss_addr_ne_of_lt P.L (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hXDecFit') hOffLtSeg
                (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by omega : j < P.L.bundle.bss.xDecBytes) _) (Nat.le_trans hXEnd ho1)))).symm
          have h10 : s1.cpu.mem.read8 (llmBssAddr P.L off) = s.cpu.mem.read8 (llmBssAddr P.L off) :=
            hOutUnch1 _
              (fun j hj => (llmBss_addr_ne_of_lt P.L (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (Nat.le_trans hLaEnd (Nat.le_trans ho1 (Nat.le_of_lt hOffLtSeg)))) hOffLtSeg
                (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (Nat.le_trans hLaEnd ho1)))).symm)
              (fun j hj => llmBss_addr_ne_of_lt P.L hOffLtSeg
                (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hj hScrLe) _) hScrEnd)
                (Nat.ne_of_lt (Nat.lt_of_lt_of_le ho2 (Nat.le_trans hKvNewLeScr (Nat.le_add_right _ _)))))
              (fun p hp j hj => by
                simp only [llmDecodeDstOffs, List.mem_cons] at hp
                rcases hp with rfl | hp'
                · exact (llmBss_addr_ne_of_lt P.L (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (Nat.le_trans hXEnd (Nat.le_trans ho1 (Nat.le_of_lt hOffLtSeg)))) hOffLtSeg
                    (Nat.ne_of_lt (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) (Nat.le_trans hXEnd ho1)))).symm
                · rcases List.getElem_of_mem hp' with ⟨idx', hidx', rfl⟩
                  have hLoc := llmLayerKvDsts_getElem P.L.bundle.bss.kvNewScratchOff P.L.bundle.bss.kvNewDecBytes c.layerCount idx' (by simpa [llmLayerKvDsts_length] using hidx')
                  rw [hLoc] at hj ⊢; dsimp only at hj ⊢
                  have hS1 : (idx' + 1) * P.L.bundle.bss.kvNewDecBytes ≤ 2 * c.layerCount * P.L.bundle.bss.kvNewDecBytes :=
                    Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (by simpa [llmLayerKvDsts_length] using hidx'))
                  rw [Nat.add_mul, Nat.one_mul] at hS1
                  have hInSeg : P.L.bundle.bss.kvNewScratchOff + idx' * P.L.bundle.bss.kvNewDecBytes + j < P.L.seg1MemSz :=
                    Nat.lt_of_lt_of_le (by rw [Nat.add_assoc]; exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hS1) _) hKvNewFit
                  exact llmBss_addr_ne_of_lt P.L hOffLtSeg hInSeg
                    (Nat.ne_of_lt (Nat.lt_of_lt_of_le ho2 (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))))
          exact h43.trans (h32.trans (h21.trans h10))
        have h4_cosMem : s4.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.cosScratchOff)
            P.L.bundle.bss.ropeDecBytes = surfaceToBytes cos := by
          rw [← hCosMem]
          apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
          intro k hk1 _; have hk : k < P.L.bundle.bss.ropeDecBytes := by rw [readBytes_len] at hk1; exact hk1
          rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
          have hLe := P.L.bssBounds.ropeDec_le_ropeBuf
          exact h4_unch_mid _ (by omega) (by omega)
        have h4_sinMem : s4.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.sinScratchOff)
            P.L.bundle.bss.ropeDecBytes = surfaceToBytes sin := by
          rw [← hSinMem]
          apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
          intro k hk1 _; have hk : k < P.L.bundle.bss.ropeDecBytes := by rw [readBytes_len] at hk1; exact hk1
          rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
          have hLe := P.L.bssBounds.ropeDec_le_ropeBuf
          exact h4_unch_mid _ (by omega) (by omega)
        have h4_maskMem : s4.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.maskScratchOff)
            P.L.bundle.bss.maskDecBytes = surfaceToBytes mask := by
          rw [← hMaskMem]
          apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
          intro k hk1 _; have hk : k < P.L.bundle.bss.maskDecBytes := by rw [readBytes_len] at hk1; exact hk1
          rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
          have hLe := P.L.bssBounds.maskDec_le_maskBuf
          exact h4_unch_mid _ (by omega) (by omega)
        have h4_slotFds : ∀ j < P.L.bundle.numProgs,
            s4.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) = BitVec.ofNat 64 (5 + j) := by
          intro j hj; rw [← hSlotFds j hj]
          refine read64_eq_of_read8 fun k hk => ?_
          rw [llmBssAddr_add, h4_unch_bss_lt_kv _ (by omega)]
          exact h3_unch _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            (fun off ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
        -- Steps 1087..1089: `add x16, x16, #1; add x17, x17, #64; b 1066`
        refine ls_addImm 1087 (.gpr 16#5) (.gpr 16#5) 1#12 false (BitVec.ofNat 64 (ci + 1)) h4r h4pc h4code
          (by simp [h4_reg_eq 16#5 (by decide) (by decide), hx16, show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_pack]) ?_
        refine ls_addImm 1088 (.gpr 17#5) (.gpr 17#5) 64#12 false (llmRodataAddr (P.L.decTableOff + 64 * (ci + 1)))
          (by simp [h4r]) rfl h4code
          (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
                show (17#5 == 31#5) = false by decide, show (17#5 == 16#5) = false by decide,
                Bool.false_eq_true, ↓reduceIte, h4_reg_eq 17#5 (by decide) (by decide), hx17,
                show BitVec.zeroExtend 64 64#12 = BitVec.ofNat 64 64 from rfl]
              rw [llmRodataAddr_add, show P.L.decTableOff + 64 * ci + 64 = P.L.decTableOff + 64 * (ci + 1) by omega]) ?_
        refine ls_b 1089 1066 0xffffffffffffffa4#64 (by simp [h4r]) rfl h4code ?_
        apply srv_with_state; intro s5 hs5
        have h5_mem : s5.cpu.mem = s4.cpu.mem := by rw [hs5]; rfl
        have h5_os : s5.cpu.os = s.cpu.os := by rw [hs5]; exact hos4.trans (hos3.trans (hos2.trans hos1))
        have h5_dev : s5.dev = s.dev := by rw [hs5]; exact hdev4.trans (hdev3.trans (hdev2.trans hdev1))
        have h5_reg_hi : ∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat ≤ 28 →
            s5.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => by
          rw [hs5]
          have hne16 : r ≠ 16#5 := by intro h; subst h; simp at hr1
          have hne17 : r ≠ 17#5 := by intro h; subst h; simp at hr1
          have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
          simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            beq_false_of_ne hne31, beq_false_of_ne hne17, beq_false_of_ne hne16, Bool.false_eq_true, ↓reduceIte]
          exact h4_reg_eq r (by omega) hr2
        let kvUpd := applyDecodeKVUpdatesAux spec outSurfs pos c.layerStart 0 c.layerCount kCache vCache
        refine ih (ci := ci + 1) (xCur := xNext) (kCache := kvUpd.1) (vCache := kvUpd.2)
          (s := s5) (tr := tr1) (retPc := retPc) (execsAcc := execsAcc + B.plan.stages.size)
          (by omega) (by omega) hXNextD hXNextC hKvUpd.1 hKvUpd.2.1
          (fun l hl => (hKvUpd.2.2 l hl).1) (fun l hl => (hKvUpd.2.2 l hl).2.1)
          (fun l hl => (hKvUpd.2.2 l hl).2.2.1) (fun l hl => (hKvUpd.2.2 l hl).2.2.2.1)
          (by rw [hs5]; simp [h4r]) (by rw [hs5]; rfl) (h5_mem ▸ h4mem) (h5_mem ▸ h4wt)
          (by rw [h5_os]; exact hAneOpen) (by rw [h5_mem]; exact h4_slotFds) (by rw [h5_dev]; exact hAneSlots)
          (by rw [h5_mem]; exact h4_xNextMem) (by rw [h5_mem]; exact h4_cosMem)
          (by rw [h5_mem]; exact h4_sinMem) (by rw [h5_mem]; exact h4_maskMem)
          (fun l hl => by rw [h5_mem]; exact (hKvUpd.2.2 l hl).2.2.2.2.1)
          (fun l hl => by rw [h5_mem]; exact (hKvUpd.2.2 l hl).2.2.2.2.2)
          (by rw [hs5]; simp [readReg64_writeReg64_gpr])
          (by rw [hs5]; simp [readReg64_writeReg64_gpr])
          (by rw [h5_reg_hi 18#5 (by decide) (by decide), hx18])
          (by rw [h5_reg_hi 19#5 (by decide) (by decide), hx19])
          (by rw [h5_reg_hi 20#5 (by decide) (by decide), hx20])
          (by rw [h5_reg_hi 22#5 (by decide) (by decide), hx22])
          (by rw [h5_reg_hi 23#5 (by decide) (by decide), hx23])
          (by rw [h5_reg_hi 26#5 (by decide) (by decide), hx26])
          (by rw [h5_reg_hi 27#5 (by decide) (by decide), hx27]) ?_
        intro outcome s' tr' hRunNext hrun' hpc' hf' hUnch' hos' hdev' hOp' hLd' hCl' hreg' hOut'
        have hRunCur : runDecodeChunksAux spec srv.execCounts cos sin mask pos ci xCur kCache vCache execsAcc = some outcome := by
          rw [hRunUnfold, hNanTot, hExecStepEq]
          exact hRunNext
        refine hcont outcome s' tr' hRunCur hrun' hpc' (hf1.trans (hf2.trans (hf3.trans (hf4.trans (h5_mem ▸ hf')))))
          (fun a haLA haScr haKv => by
            rw [hUnch' a haLA haScr haKv, h5_mem, h4_unch_not_kv a haKv, h3_unch a haLA haScr])
          (hos'.trans h5_os) (hdev'.trans h5_dev) (hOp'.trans hOp1) (hLd'.trans hLd1) (hCl'.trans hCl1)
          (fun r hr1 hr2 hr27 => (hreg' r hr1 hr2 hr27).trans (h5_reg_hi r (by omega) hr2)) ?_
        cases outcome with
        | ok xOut kFin vFin execsFin =>
          rcases hOut' with ⟨hx0', hEx', h1, h2, h3, h4, h5, h6⟩
          exact ⟨hx0', by omega, h1, h2, h3, h4, h5, h6⟩
        | nanFault stage off execsFin =>
          rcases hOut' with ⟨hx0', hx1', hx2', hEx'⟩
          exact ⟨hx0', hx1', hx2', by omega⟩

end Vane.Proofs.Elf.LlmDecodeCore
