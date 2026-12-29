module


import all Vane.Proofs.Elf.LlmStepRules
import Vane.Proofs.Elf.LlmPrefillChunkPost
import Vane.Proofs.Elf.LlmHostOps
import Vane.Proofs.Elf.LlmExecBridge
import Vane.Proofs.Elf.LlmSurfaceBridge
import Vane.Proofs.Elf.LlmDecodeCore
import Vane.Proofs.Elf.ServerInv
public import Vane.Proofs.Elf.LlmLoader
public import Vane.Proofs.Elf.LlmTopKProps
public import Vane.Proofs.Elf.LlmLeafLoopsMem
public import Vane.Proofs.Elf.LlmPlanRodata
import Vane.Proofs.Elf.LlmDecodeCoreHelpers
import Vane.Proofs.Elf.LlmSurfaceBridgeBase
import Vane.Proofs.Elf.LlmSurfaceBridgeKv

public section

/-!
# Prefill Chunk and Decode-Fallback Loops (`Vane.Proofs.Elf.LlmPrefill`)

The prefill chunk loop and the decode-fallback loop, matching
`runPrefillChunksAux` and `runPrefillDecodeFallbackAux` bit-for-bit:
`prefill_chunk_loop_run`, `runPrefillDecodeFallbackAux_cons`, and
`prefill_fallback_loop_run`.
-/

namespace Vane.Proofs.Elf.LlmPrefill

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
open Vane.Proofs.Elf.LlmInv
open Vane.Proofs.Elf.LlmExecBridge
open Vane.Proofs.Elf.LlmSurfaceBridge
open Vane.Proofs.Elf.LlmDecodeCore

set_option maxHeartbeats 3200000 in
theorem prefill_chunk_loop_run {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {wBase : BitVec 64} {slotIdx p0 : Nat} {cos sin mask : Machine.Surface UInt16}
    (hs : slotIdx < spec.maxSlots)
    (hHasPre : (!spec.prefillChunks.isEmpty) = true)
    (hP0Fit : p0 + spec.prefillLen ≤ spec.ctxLen)
    (hCosD : SurfaceHasDims { c := 1, h := spec.headDim / 2, w := spec.prefillLen } cos)
    (hSinD : SurfaceHasDims { c := 1, h := spec.headDim / 2, w := spec.prefillLen } sin)
    (hMaskD : SurfaceHasDims { c := 1, h := spec.prefillLen, w := spec.ctxLen } mask)
    (hCosC : SurfaceClean cos) (hSinC : SurfaceClean sin) (hMaskC : SurfaceClean mask)
    (rem : Nat) :
    ∀ {ci : Nat} {xCur : Machine.Surface UInt16}
      {kCache vCache : Array (Machine.Surface UInt16)}
      {s : VaneState} {tr : List VaneEffect} {execsAcc : Nat},
      ci ≤ spec.prefillChunks.size →
      spec.prefillChunks.size - ci = rem →
      SurfaceHasDims { c := spec.hiddenSize, h := 1, w := spec.prefillLen } xCur →
      SurfaceClean xCur →
      (hkSz : kCache.size = spec.numLayers) →
      (hvSz : vCache.size = spec.numLayers) →
      (∀ l (hl : l < spec.numLayers),
        SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (kCache[l]'(hkSz.symm ▸ hl))) →
      (∀ l (hl : l < spec.numLayers),
        SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (vCache[l]'(hvSz.symm ▸ hl))) →
      (∀ l (hl : l < spec.numLayers), SurfaceClean (kCache[l]'(hkSz.symm ▸ hl))) →
      (∀ l (hl : l < spec.numLayers), SurfaceClean (vCache[l]'(hvSz.symm ▸ hl))) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 204 →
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
      s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) = BitVec.ofNat 32 p0 →
      s.cpu.mem.readBytes (llmBssAddr P.L (if ci % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff))
        P.L.bundle.bss.xPreBytes = surfaceToBytes xCur →
      s.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.cosScratchOff) P.L.bundle.bss.ropePreBytes = surfaceToBytes cos →
      s.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.sinScratchOff) P.L.bundle.bss.ropePreBytes = surfaceToBytes sin →
      s.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.maskScratchOff) P.L.bundle.bss.maskPreBytes = surfaceToBytes mask →
      (∀ l (hl : l < spec.numLayers),
        s.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
          (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
          surfaceToBytes (kCache[l]'(hkSz.symm ▸ hl))) →
      (∀ l (hl : l < spec.numLayers),
        s.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
          (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
          surfaceToBytes (vCache[l]'(hvSz.symm ▸ hl))) →
      s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR →
      s.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff →
      s.cpu.readReg64 (.gpr 22#5) = wBase →
      s.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff →
      s.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ci →
      s.cpu.readReg64 (.gpr 25#5) = llmRodataAddr (P.L.preTableOff + 64 * ci) →
      s.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride) →
      (∀ outcome s' tr',
        runPrefillChunksAux spec srv.execCounts cos sin mask p0 ci xCur kCache vCache execsAcc = some outcome →
        s'.cpu.status = .Running →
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
        (∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        (match outcome with
         | .ok kFin vFin execsFin =>
           s'.cpu.pc = pcAt 256 ∧
           accelExecCount tr' + execsAcc = accelExecCount tr + execsFin ∧
           ∃ (hkFin : kFin.size = spec.numLayers) (hvFin : vFin.size = spec.numLayers),
           (∀ l (hl : l < spec.numLayers),
             SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (kFin[l]'(hkFin.symm ▸ hl)) ∧
             SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (vFin[l]'(hvFin.symm ▸ hl)) ∧
             SurfaceClean (kFin[l]'(hkFin.symm ▸ hl)) ∧ SurfaceClean (vFin[l]'(hvFin.symm ▸ hl)) ∧
             s'.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
               (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
               surfaceToBytes (kFin[l]'(hkFin.symm ▸ hl)) ∧
             s'.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
               (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
               surfaceToBytes (vFin[l]'(hvFin.symm ▸ hl)))
         | .nanFault execsFin =>
           s'.cpu.pc = pcAt 247 ∧
           accelExecCount tr' + execsAcc = accelExecCount tr + execsFin) →
        VaneServerStepReachesTrace .h17 done s' tr') →
      VaneServerStepReachesTrace .h17 done s tr := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hCtxGe2 := specValid_ctxGe2 P.specValid
  have hCtxLt32 := specValid_ctxLt P.specValid
  have hPreCond : 0 < spec.prefillLen ∧ spec.prefillLen < spec.ctxLen := by
    have hPre := specValid_prefillCond P.specValid
    have hEmp : spec.prefillChunks.isEmpty = false := by revert hHasPre; cases spec.prefillChunks.isEmpty <;> decide
    simp only [hEmp, Bool.false_eq_true, ↓reduceIte] at hPre; exact ⟨by omega, hPre.2.1⟩
  have hPreSzPos : 0 < spec.prefillChunks.size := by
    cases hz : spec.prefillChunks.size with
    | zero =>
      have he := Array.eq_empty_of_size_eq_zero hz
      rw [he] at hHasPre; simp at hHasPre
    | succ _ => exact Nat.succ_pos _
  have hPreSzLt : spec.prefillChunks.size < 2 ^ 32 := by
    have hL := P.preChunksLen
    have hAt := (P.L.preChunkTable_at (spec.prefillChunks.size - 1) (by omega)).1
    rw [P.L.elfBytes_eq, baBytes_length, P.L.buf_size, llmChunkDescBytes_length] at hAt
    have hS1 : SEG0_VADDR + P.L.seg0Len ≤ P.L.seg1Vaddr := by rw [P.L.seg1Vaddr_eq]; exact alignUp_ge _ _
    omega
  have hSlotFit := llmBss_kvSlot_fit P.L hs
  have hRowEq : P.L.bundle.bss.kvRowBytes = llmSurfRow spec.headDim := P.hBssFields.1
  have hPersEq : P.L.bundle.bss.kvPersistBytes = llmSurfSpan spec.numKVHeads (spec.ctxLen - 1) spec.headDim := P.hBssFields.2.1
  have hPreCacheEq : P.L.bundle.bss.kvPrefillCacheBytes = llmSurfSpan spec.numKVHeads (spec.ctxLen - spec.prefillLen) spec.headDim := by
    rw [P.hBssFields.2.2.1, hHasPre]; rfl
  have hNewPreEq : P.L.bundle.bss.kvNewPreBytes = llmSurfSpan spec.numKVHeads spec.prefillLen spec.headDim := by
    rw [P.hBssFields.2.2.2.2.1, hHasPre]; rfl
  have hXPreEq : P.L.bundle.bss.xPreBytes = llmSurfSpan spec.hiddenSize 1 spec.prefillLen := by
    rw [P.hBssFields.2.2.2.2.2.2.1, hHasPre]; rfl
  induction rem with
  | zero =>
    intro ci xCur kCache vCache s tr execsAcc hciLe hrem hXD hXC hkSz hvSz hkD hvD hkC hvC
      hrun hpc hmem _ _ _ _ _ _ _ _ _ hkMem hvMem hx19 _ _ _ hx24 _ _ hcont
    have hciEq : ci = spec.prefillChunks.size := by omega
    subst hciEq
    have hcode := hmem.codeLoaded
    have hCfg46 := llmCfg_at hmem 46 (by decide) (by rw [P.L.cfg_fields_eq, P.preChunksLen]; rfl)
    have hCondT : ConditionHolds .CS
        (AddWithCarry64 (BitVec.ofNat 64 spec.prefillChunks.size) (~~~(BitVec.ofNat 64 spec.prefillChunks.size)) true).2 = true := by
      rw [condHolds_hs_after_cmp64, decide_eq_true_eq]; exact Nat.le_refl _
    refine ls_ldr64 204 .x0 (.gpr 19#5) 0x170#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x170#64)
      (BitVec.ofNat 64 spec.prefillChunks.size) hrun hpc hcode (by simp [hx19]) hCfg46.1 hCfg46.2.1 ?_
    refine ls_cmpReg 205 (.gpr 24#5) .x0 (by simp [hrun]) rfl hcode ?_
    refine ls_bCond_true 206 256 .CS 0xc8#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
            show (24#5 == 31#5) = false by decide, show (24#5 == 0#5) = false by decide,
            show (0#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx24]
          exact hCondT) ?_
    have hRunEq : runPrefillChunksAux spec srv.execCounts cos sin mask p0 spec.prefillChunks.size xCur kCache vCache execsAcc =
        some (.ok kCache vCache execsAcc) := by unfold runPrefillChunksAux; simp
    refine hcont (.ok kCache vCache execsAcc) _ tr hRunEq (by simp [hrun]) (MemFramePreserved.refl _)
      (fun _ _ _ _ => rfl) rfl rfl rfl rfl rfl ?_ ?_
    · intro r hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr]
    · exact ⟨rfl, rfl, hkSz, hvSz, fun l hl => ⟨hkD l hl, hvD l hl, hkC l hl, hvC l hl, hkMem l hl, hvMem l hl⟩⟩
  | succ rem' ih =>
    intro ci xCur kCache vCache s tr execsAcc hciLe hrem hXD hXC hkSz hvSz hkD hvD hkC hvC
      hrun hpc hmem hwt hAneOpen hSlotFds hAneSlots hReqPos hXMem hCosMem hSinMem hMaskMem hkMem hvMem
      hx19 hx20 hx22 hx23 hx24 hx25 hx26 hcont
    have hci : ci < spec.prefillChunks.size := by omega
    have hcode := hmem.codeLoaded
    let c := spec.prefillChunks[ci]'hci
    let B := P.preChunksBound ci hci
    have hCBnd : 0 < c.layerCount ∧ c.layerStart + c.layerCount ≤ spec.numLayers :=
      specValid_prefillChunk_bounds P.specValid ci hci
    have hMaxP : 2 * c.layerCount * P.L.bundle.bss.kvNewPreBytes ≤ P.L.bssBounds.kvNewScratchBytes ∧
        2 * c.layerCount * P.L.bundle.bss.kvPrefillCacheBytes ≤ P.L.bssBounds.prefillKvScratchBytes :=
      P.hMaxPreLayers ci hci
    have hCfg46 := llmCfg_at hmem 46 (by decide) (by rw [P.L.cfg_fields_eq, P.preChunksLen]; rfl)
    have hCfg6 := llmCfg_bss_at hmem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    have hDescTail := llmChunkDesc_tail_read64s hmem (P.L.preChunkTable_at ci (P.preChunksLen.symm ▸ hci))
    have hRdXOut : (P.L.preChunks[ci]'(P.preChunksLen.symm ▸ hci)).xOutBssOff =
        if ci % 2 == 0 then P.L.bundle.bss.xBufBOff else P.L.bundle.bss.xBufAOff := by
      rw [B.hRodata.2.2.2.2.1, B.hXOut]
    have hRdStart : (P.L.preChunks[ci]'(P.preChunksLen.symm ▸ hci)).startIdx = c.layerStart := by
      rw [B.hRodata.2.2.2.2.2.1, B.hStart]
    have hRdCnt : (P.L.preChunks[ci]'(P.preChunksLen.symm ▸ hci)).count = c.layerCount := by
      rw [B.hRodata.2.2.2.2.2.2.1, B.hCount]
    have hCondF : ConditionHolds .CS
        (AddWithCarry64 (BitVec.ofNat 64 ci) (~~~(BitVec.ofNat 64 spec.prefillChunks.size)) true).2 = false := by
      rw [condHolds_hs_after_cmp64, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hReqGe := P.L.bssBounds.reqBuf_ge_prefill
    have hP0ZE : (BitVec.ofNat 32 p0).zeroExtend 64 = BitVec.ofNat 64 p0 := by
      apply BitVec.eq_of_toNat_eq
      have : POS_POISONED.toNat = 2 ^ 32 - 1 := rfl
      simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : p0 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : p0 < 2 ^ 64)]
    -- Steps 204..211: check loop bound & call `fn_copy_kv_to_prefill`
    refine ls_ldr64 204 .x0 (.gpr 19#5) 0x170#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x170#64)
      (BitVec.ofNat 64 spec.prefillChunks.size) hrun hpc hcode (by simp [hx19]) hCfg46.1 hCfg46.2.1 ?_
    refine ls_cmpReg 205 (.gpr 24#5) .x0 (by simp [hrun]) rfl hcode ?_
    refine ls_bCond_false 206 .CS 0xc8#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
            show (24#5 == 31#5) = false by decide, show (24#5 == 0#5) = false by decide,
            show (0#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx24]
          exact hCondF) ?_
    refine ls_ldr64 207 .x0 (.gpr 25#5) 40#64 (llmRodataAddr (P.L.preTableOff + 64 * ci) + 40#64)
      (BitVec.ofNat 64 c.layerStart) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx25]) hDescTail.2.1.1 (by change s.cpu.mem.read64 _ = _; rw [hDescTail.2.1.2.1, hRdStart]) ?_
    refine ls_ldr64 208 .x1 (.gpr 25#5) 48#64 (llmRodataAddr (P.L.preTableOff + 64 * ci) + 48#64)
      (BitVec.ofNat 64 c.layerCount) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx25]) hDescTail.2.2.1 (by change s.cpu.mem.read64 _ = _; rw [hDescTail.2.2.2.1, hRdCnt]) ?_
    refine ls_ldr64 209 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
      (llmBssAddr P.L P.L.bundle.bss.reqBufOff) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx19]) hCfg6.1 hCfg6.2.1 ?_
    refine ls_ldr32 210 .x2 .x9 0x14#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) (BitVec.ofNat 32 p0)
      (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, llmBssAddr_add])
      (llmBss_canRead hmem (by omega)) hReqPos ?_
    refine ls_bl 211 1012 0xc84#64 (by simp [hrun]) rfl hcode ?_
    -- Invoke `fn_copy_kv_to_prefill_spec`
    have hRowMod8 : P.L.bundle.bss.kvRowBytes % 8 = 0 := by
      rw [hRowEq]; have := alignUp64_mod (2 * spec.headDim); unfold llmSurfRow; omega
    have hPreCacheMod8 : P.L.bundle.bss.kvPrefillCacheBytes % 8 = 0 := by
      rw [hPreCacheEq]; have := llmSurfSpan_mod64 spec.numKVHeads (spec.ctxLen - spec.prefillLen) spec.headDim; omega
    have hPreCachePlaneLe : spec.numKVHeads * ((spec.ctxLen - spec.prefillLen) * P.L.bundle.bss.kvRowBytes) ≤
        P.L.bundle.bss.kvPrefillCacheBytes := by
      rw [hPreCacheEq, hRowEq]; unfold llmSurfSpan llmSurfPlane; exact Nat.le_refl _
    have hPersPlaneLe : spec.numKVHeads * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) ≤
        P.L.bundle.bss.kvPersistBytes := by
      rw [hPersEq, hRowEq]; unfold llmSurfSpan llmSurfPlane; exact Nat.le_refl _
    have hCopyFitPl : min p0 (spec.ctxLen - spec.prefillLen) * P.L.bundle.bss.kvRowBytes ≤
        (spec.ctxLen - spec.prefillLen) * P.L.bundle.bss.kvRowBytes :=
      Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
    have hCfg40 := llmCfg_at hmem 40 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    have hCfg35 := llmCfg_bss_at hmem 35 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    have hCfg18 := llmCfg_at hmem 18 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    have hCfg19 := llmCfg_at hmem 19 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    have hCfg43 := llmCfg_at hmem 43 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    have hCfg39 := llmCfg_at hmem 39 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    have hCfg60 := llmCfg_at hmem 60 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    have hCfg61 := llmCfg_at hmem 61 (by decide) (by rw [P.L.cfg_fields_eq, hHasPre]; rfl)
    have hCfg23 := llmCfg_at hmem 23 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    have hNumHLt : spec.numKVHeads < 2 ^ 64 := by
      have h1 : 0 < llmSurfPlane (spec.ctxLen - 1) spec.headDim := by
        have hA := alignUp64_ge (2 * spec.headDim); have hH := specValid_headDimPos P.specValid
        unfold llmSurfPlane llmSurfRow; exact Nat.mul_pos (by omega) (Nat.lt_of_lt_of_le (by omega) hA)
      have h2 : spec.numKVHeads ≤ P.L.bundle.bss.kvPersistBytes := by
        rw [hPersEq]; unfold llmSurfSpan; exact Nat.le_mul_of_pos_right _ h1
      have h3 := P.L.bssBounds.kvLayerSurface_in_slot slotIdx 0 (specValid_numLayersPos P.specValid) false
      dsimp only at h3; omega
    have hLayersFitSlot : (2 * c.layerStart + 2 * c.layerCount) * P.L.bundle.bss.kvPersistBytes ≤ P.L.bundle.bss.kvSlotStride := by
      rw [P.L.bssBounds.kvSlotStride_eq]; exact Nat.mul_le_mul_right _ (by omega)
    have h2LsFit : 2 * c.layerStart * P.L.bundle.bss.kvPersistBytes ≤ P.L.bundle.bss.kvSlotStride := by
      rw [Nat.add_mul] at hLayersFitSlot; omega
    apply srv_with_state; intro s0p hs0p
    have h0p_mem : s0p.cpu.mem = s.cpu.mem := by rw [hs0p]; rfl
    have h0p_os : s0p.cpu.os = s.cpu.os := by rw [hs0p]; rfl
    have h0p_dev : s0p.dev = s.dev := by rw [hs0p]
    refine fn_copy_kv_to_prefill_spec
      (cfgPtr := BitVec.ofNat 64 LLM_CFG_VADDR)
      (kvSlotBase := llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride))
      (prefillKvScratch := llmBssAddr P.L P.L.bundle.bss.prefillKvScratchOff)
      (retPc := pcAt 212) (layerStart := c.layerStart) (layerCount := c.layerCount) (p0 := p0)
      (ctxLen := spec.ctxLen) (prefillLen := spec.prefillLen)
      (kvRowBytes := P.L.bundle.bss.kvRowBytes)
      (persistPlaneBytes := (spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes)
      (prefillCachePlaneBytes := (spec.ctxLen - spec.prefillLen) * P.L.bundle.bss.kvRowBytes)
      (kvPersistBytes := P.L.bundle.bss.kvPersistBytes)
      (kvPrefillCacheBytes := P.L.bundle.bss.kvPrefillCacheBytes)
      (numKVHeads := spec.numKVHeads)
      (by omega) (by have : POS_POISONED.toNat = 2 ^ 32 - 1 := rfl; omega)
      (by have : POS_POISONED.toNat = 2 ^ 32 - 1 := rfl; omega)
      hNumHLt
      (by have := specValid_numLayersPos P.specValid
          have h1 : 0 < P.L.bundle.bss.kvPersistBytes := by
            rw [hPersEq]; unfold llmSurfSpan llmSurfPlane llmSurfRow
            have hK := specValid_numKVHeadsPos P.specValid; have hH := specValid_headDimPos P.specValid
            have hA := alignUp64_ge (2 * spec.headDim); exact Nat.mul_pos hK (Nat.mul_pos (by omega) (Nat.lt_of_lt_of_le (by omega) hA))
          have h2 : 2 * c.layerCount ≤ (2 * c.layerStart + 2 * c.layerCount) * P.L.bundle.bss.kvPersistBytes :=
            Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ h1)
          omega)
      hRowMod8 hPreCacheMod8 hCopyFitPl
      (by have hK := specValid_numKVHeadsPos P.specValid
          have h1 : (spec.ctxLen - spec.prefillLen) * P.L.bundle.bss.kvRowBytes ≤ P.L.bundle.bss.kvPrefillCacheBytes :=
            Nat.le_trans (Nat.le_mul_of_pos_left _ hK) hPreCachePlaneLe
          have h2 : P.L.bundle.bss.kvPrefillCacheBytes ≤ 2 * c.layerCount * P.L.bundle.bss.kvPrefillCacheBytes :=
            Nat.le_mul_of_pos_left _ (by omega)
          omega)
      hPreCachePlaneLe (by omega) (by omega)
      (fun j hj si hsi h hh b hb => by
        rw [llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]
        have h1 : (h + 1) * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) ≤ P.L.bundle.bss.kvPersistBytes :=
          Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hPersPlaneLe
        rw [Nat.add_mul, Nat.one_mul] at h1
        have hCopyLePers : min p0 (spec.ctxLen - spec.prefillLen) * P.L.bundle.bss.kvRowBytes ≤
            (spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes := Nat.mul_le_mul_right _ (by omega)
        have h2 : (2 * c.layerStart + si + 1) * P.L.bundle.bss.kvPersistBytes ≤ P.L.bundle.bss.kvSlotStride := by
          rw [P.L.bssBounds.kvSlotStride_eq]; exact Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at h2
        exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (by rw [hs0p]; simp [hrun]) (by rw [hs0p]; rfl) (h0p_mem ▸ hcode)
      (by rw [hs0p]; simp [readReg64_writeReg64_gpr])
      (by rw [hs0p]; simp [readReg64_writeReg64_gpr])
      (by rw [hs0p]; simp [readReg64_writeReg64_gpr, hP0ZE])
      (by rw [hs0p]; simp [readReg64_writeReg64_gpr, hx19])
      (by rw [hs0p]; simp [readReg64_writeReg64_gpr, hx26])
      (by rw [hs0p]; simp [readReg64_writeReg64_gpr])
      (h0p_mem ▸ hCfg40) (h0p_mem ▸ hCfg35) (h0p_mem ▸ hCfg18) (h0p_mem ▸ hCfg19)
      (h0p_mem ▸ hCfg43) (h0p_mem ▸ hCfg39) (h0p_mem ▸ hCfg60) (h0p_mem ▸ hCfg61) (h0p_mem ▸ hCfg23)
      (h0p_mem ▸ llmBss_canWrite hmem (by omega))
      (fun _ si hsi h hh => by
        rw [h0p_mem, llmBssAddr_add, llmBssAddr_add]
        have h1 : (h + 1) * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) ≤ P.L.bundle.bss.kvPersistBytes :=
          Nat.le_trans (Nat.mul_le_mul_right _ (by omega)) hPersPlaneLe
        rw [Nat.add_mul, Nat.one_mul] at h1
        have hCopyLePers : min p0 (spec.ctxLen - spec.prefillLen) * P.L.bundle.bss.kvRowBytes ≤
            (spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes := Nat.mul_le_mul_right _ (by omega)
        have h2 : (2 * c.layerStart + si + 1) * P.L.bundle.bss.kvPersistBytes ≤ P.L.bundle.bss.kvSlotStride := by
          rw [P.L.bssBounds.kvSlotStride_eq]; exact Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul] at h2
        exact llmBss_canRead hmem (by omega)) ?_
    intro s0 h0r h0pc hf0' hCopyRes' h0os' h0dev' h0reg
    have hf0 : MemFramePreserved s.cpu.mem s0.cpu.mem := h0p_mem ▸ hf0'
    have h0os : s0.cpu.os = s.cpu.os := h0os'.trans h0p_os
    have h0dev : s0.dev = s.dev := h0dev'.trans h0p_dev
    have h0mem := llmMemOk_of_frame hmem hf0
    have h0code := h0mem.codeLoaded
    have h0wt := weightsMappedOk_of_frame hwt hf0
    rw [h0p_mem] at hCopyRes'
    rcases hCopyRes' with ⟨hCopyEq, hCopyZero, hCopyOut⟩
    have h0_reg : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s0.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => by
      rw [h0reg r hr1 hr2, hs0p]
      have hne := reg_ne_of_range hr1 hr2
      simp [readReg64_writeReg64_gpr,
        beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 9 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 2 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 1 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 0 (Or.inl (by omega)) (by omega))]
    have h0_unch : ∀ a,
        (∀ off, P.L.bundle.bss.prefillKvScratchOff ≤ off →
          off < P.L.bundle.bss.prefillKvScratchOff + P.L.bssBounds.prefillKvScratchBytes → a ≠ llmBssAddr P.L off) →
        s0.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a ha =>
      hCopyOut a fun j hj => by rw [llmBssAddr_add]; exact ha (P.L.bundle.bss.prefillKvScratchOff + j) (by omega) (by omega)
    -- Show `prefillKvScratch` matches `copyKVCacheToPrefill` for every `si < 2 * c.layerCount`
    have hPreKvMem0 : ∀ si (hsi : si < 2 * c.layerCount),
        s0.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.prefillKvScratchOff + si * P.L.bundle.bss.kvPrefillCacheBytes))
          P.L.bundle.bss.kvPrefillCacheBytes =
          surfaceToBytes (copyKVCacheToPrefill
            (if si % 2 = 0 then kCache.getD (c.layerStart + si / 2) #[] else vCache.getD (c.layerStart + si / 2) #[])
            p0 spec.numKVHeads (spec.ctxLen - 1) (spec.ctxLen - spec.prefillLen) spec.headDim) := by
      intro si hsi
      let layer := c.layerStart + si / 2
      have hLayerLt : layer < spec.numLayers := by dsimp only [layer]; omega
      have hSiPair : 2 * c.layerStart + si = 2 * layer + si % 2 := by dsimp only [layer]; omega
      let persSf := if si % 2 = 0 then kCache.getD layer #[] else vCache.getD layer #[]
      have hPersD : SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } persSf := by
        dsimp only [persSf]; by_cases hev : si % 2 = 0
        · simp only [hev, ↓reduceIte, Array.getD, show layer < kCache.size by omega, ↓reduceDIte]; exact hkD layer hLayerLt
        · simp only [hev, ↓reduceIte, Array.getD, show layer < vCache.size by omega, ↓reduceDIte]; exact hvD layer hLayerLt
      have hPersM : s.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
            (2 * c.layerStart + si) * P.L.bundle.bss.kvPersistBytes)) (llmSurfSpan spec.numKVHeads (spec.ctxLen - 1) spec.headDim) =
            surfaceToBytes persSf := by
        rw [← hPersEq, hSiPair]; dsimp only [persSf]
        by_cases hev : si % 2 = 0
        · simp only [hev, Nat.add_zero, ↓reduceIte, Array.getD, show layer < kCache.size by omega, ↓reduceDIte]
          exact hkMem layer hLayerLt
        · have hodd : si % 2 = 1 := by omega
          simp [hodd, Array.getD, show layer < vCache.size by omega]
          exact hvMem layer hLayerLt
      conv => lhs; arg 3; rw [hPreCacheEq]
      refine copyKVCacheToPrefill_mem_eq (specValid_numKVHeadsPos P.specValid) (by omega)
        (specValid_headDimPos P.specValid) (by omega) hPersD hPersM (fun h hh r hr b hb => ?_) (fun h hh r hr1 hr2 b hb => ?_)
      · have hEqDst : llmBssAddr P.L (P.L.bundle.bss.prefillKvScratchOff + si * P.L.bundle.bss.kvPrefillCacheBytes) +
            BitVec.ofNat 64 (h * llmSurfPlane (spec.ctxLen - spec.prefillLen) spec.headDim + (r * llmSurfRow spec.headDim + b)) =
            llmBssAddr P.L P.L.bundle.bss.prefillKvScratchOff +
            BitVec.ofNat 64 (si * P.L.bundle.bss.kvPrefillCacheBytes + h * ((spec.ctxLen - spec.prefillLen) * P.L.bundle.bss.kvRowBytes) +
              (r * P.L.bundle.bss.kvRowBytes + b)) := by
          rw [llmBssAddr_add, llmBssAddr_add]; congr 1; unfold llmSurfPlane; rw [hRowEq]; omega
        have hEqSrc : llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
              (2 * c.layerStart + si) * P.L.bundle.bss.kvPersistBytes) +
            BitVec.ofNat 64 (h * llmSurfPlane (spec.ctxLen - 1) spec.headDim + (r * llmSurfRow spec.headDim + b)) =
            llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride) +
            BitVec.ofNat 64 (2 * c.layerStart * P.L.bundle.bss.kvPersistBytes) +
            BitVec.ofNat 64 (si * P.L.bundle.bss.kvPersistBytes + h * ((spec.ctxLen - 1) * P.L.bundle.bss.kvRowBytes) +
              (r * P.L.bundle.bss.kvRowBytes + b)) := by
          rw [llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; congr 1; unfold llmSurfPlane; rw [hRowEq, Nat.add_mul]; omega
        rw [hEqDst, hEqSrc]
        have hRbLt : r * P.L.bundle.bss.kvRowBytes + b < min p0 (spec.ctxLen - spec.prefillLen) * P.L.bundle.bss.kvRowBytes := by
          have h1 : (r + 1) * P.L.bundle.bss.kvRowBytes ≤ min p0 (spec.ctxLen - spec.prefillLen) * P.L.bundle.bss.kvRowBytes :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; rw [hRowEq] at h1 ⊢; omega
        exact hCopyEq si hsi h hh (r * P.L.bundle.bss.kvRowBytes + b) hRbLt
      · have hEqDst : llmBssAddr P.L (P.L.bundle.bss.prefillKvScratchOff + si * P.L.bundle.bss.kvPrefillCacheBytes) +
            BitVec.ofNat 64 (h * llmSurfPlane (spec.ctxLen - spec.prefillLen) spec.headDim + r * llmSurfRow spec.headDim + b) =
            llmBssAddr P.L P.L.bundle.bss.prefillKvScratchOff +
            BitVec.ofNat 64 (si * P.L.bundle.bss.kvPrefillCacheBytes +
              h * llmSurfPlane (spec.ctxLen - spec.prefillLen) spec.headDim + r * llmSurfRow spec.headDim + b) := by
          rw [llmBssAddr_add, llmBssAddr_add]; congr 1; omega
        rw [hEqDst]
        have hInPl : r * llmSurfRow spec.headDim + b < llmSurfPlane (spec.ctxLen - spec.prefillLen) spec.headDim := by
          unfold llmSurfPlane
          have h1 : (r + 1) * llmSurfRow spec.headDim ≤ (spec.ctxLen - spec.prefillLen) * llmSurfRow spec.headDim :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hInSf : h * llmSurfPlane (spec.ctxLen - spec.prefillLen) spec.headDim + r * llmSurfRow spec.headDim + b <
            P.L.bundle.bss.kvPrefillCacheBytes := by
          rw [hPreCacheEq]; unfold llmSurfSpan
          have h1 : (h + 1) * llmSurfPlane (spec.ctxLen - spec.prefillLen) spec.headDim ≤
              spec.numKVHeads * llmSurfPlane (spec.ctxLen - spec.prefillLen) spec.headDim :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hJLt : si * P.L.bundle.bss.kvPrefillCacheBytes +
            h * llmSurfPlane (spec.ctxLen - spec.prefillLen) spec.headDim + r * llmSurfRow spec.headDim + b <
            2 * c.layerCount * P.L.bundle.bss.kvPrefillCacheBytes := by
          have h1 : (si + 1) * P.L.bundle.bss.kvPrefillCacheBytes ≤ 2 * c.layerCount * P.L.bundle.bss.kvPrefillCacheBytes :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        refine hCopyZero _ hJLt fun si' hsi' h' hh' b' hb' heq => ?_
        have hInPl' : b' < llmSurfPlane (spec.ctxLen - spec.prefillLen) spec.headDim := by
          unfold llmSurfPlane; rw [hRowEq] at hb'
          have h1 : min p0 (spec.ctxLen - spec.prefillLen) * llmSurfRow spec.headDim ≤
              (spec.ctxLen - spec.prefillLen) * llmSurfRow spec.headDim := Nat.mul_le_mul_right _ (Nat.min_le_right _ _)
          omega
        have hInSf' : h' * llmSurfPlane (spec.ctxLen - spec.prefillLen) spec.headDim + b' < P.L.bundle.bss.kvPrefillCacheBytes := by
          rw [hPreCacheEq]; unfold llmSurfSpan
          have h1 : (h' + 1) * llmSurfPlane (spec.ctxLen - spec.prefillLen) spec.headDim ≤
              spec.numKVHeads * llmSurfPlane (spec.ctxLen - spec.prefillLen) spec.headDim :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hPlEq' : (spec.ctxLen - spec.prefillLen) * P.L.bundle.bss.kvRowBytes =
            llmSurfPlane (spec.ctxLen - spec.prefillLen) spec.headDim := by rw [hRowEq]; rfl
        rw [hPlEq'] at heq
        have hSiEq : si = si' := by
          by_cases hS : si = si'
          · exact hS
          · rcases Nat.lt_or_gt_of_ne hS with hlt | hgt
            · have hM : (si + 1) * P.L.bundle.bss.kvPrefillCacheBytes ≤ si' * P.L.bundle.bss.kvPrefillCacheBytes :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at hM; omega
            · have hM : (si' + 1) * P.L.bundle.bss.kvPrefillCacheBytes ≤ si * P.L.bundle.bss.kvPrefillCacheBytes :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at hM; omega
        have hHEq : h = h' := by
          rw [hSiEq] at heq
          by_cases hH : h = h'
          · exact hH
          · rcases Nat.lt_or_gt_of_ne hH with hlt | hgt
            · have hM : (h + 1) * llmSurfPlane (spec.ctxLen - spec.prefillLen) spec.headDim ≤
                  h' * llmSurfPlane (spec.ctxLen - spec.prefillLen) spec.headDim := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at hM; omega
            · have hM : (h' + 1) * llmSurfPlane (spec.ctxLen - spec.prefillLen) spec.headDim ≤
                  h * llmSurfPlane (spec.ctxLen - spec.prefillLen) spec.headDim := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at hM; omega
        rw [hSiEq, hHEq] at heq; rw [hRowEq] at hb'
        have hEqB : r * llmSurfRow spec.headDim + b = b' := by
          simpa [Nat.add_assoc] using heq
        have hMinEq : min p0 (spec.ctxLen - spec.prefillLen) = min p0 (spec.ctxLen - 1) := by
          rw [Nat.min_eq_left (Nat.le_sub_of_add_le hP0Fit),
              Nat.min_eq_left (Nat.le_sub_of_add_le (Nat.le_trans (Nat.add_le_add_left hPreCond.1 p0) hP0Fit))]
        have hM : min p0 (spec.ctxLen - spec.prefillLen) * llmSurfRow spec.headDim ≤ r * llmSurfRow spec.headDim :=
          Nat.mul_le_mul_right _ (hMinEq ▸ hr1)
        exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hEqB ▸ hb') (Nat.le_trans hM (Nat.le_add_right _ b)))
    -- Steps 212..213: `mov x0, x25; bl fn_run_chunk_chain`
    refine ls_movReg 212 .x0 (.gpr 25#5) (llmRodataAddr (P.L.preTableOff + 64 * ci))
      h0r h0pc h0code (by rw [h0_reg 25#5 (by decide) (by decide), hx25]) ?_
    refine ls_bl 213 673 0x730#64 (by simp [h0r]) rfl h0code ?_
    let frame := buildPrefillChunkInputsAux spec kCache vCache p0 c.layerStart 0 c.layerCount #[xCur, cos, sin, mask]
    have hInDimsEq := expectedInDims_map_eq_inDims spec spec.prefillLen c.layerCount
    have hOutDimsEq := expectedOutDims_map_eq_outDims spec spec.prefillLen c.layerCount
    have hFrameSz : frame.size = 4 + 2 * c.layerCount := by
      dsimp only [frame]; rw [buildPrefillChunkInputsAux_size]; rfl
    have hDimsIn : SurfacesHaveDims
        ((llmLayerChunkExpectedInDims spec spec.prefillLen c.layerCount).toList.map fun t => { c := t.1, h := t.2.1, w := t.2.2 }) frame := by
      rw [hInDimsEq]
      have hLen : (llmLayerChunkInDims spec spec.prefillLen c.layerCount).length = 4 + 2 * c.layerCount := by
        simp [llmLayerChunkInDims]; omega
      refine ⟨by rw [hFrameSz, hLen], fun ⟨i, hi⟩ => ?_⟩
      dsimp only
      by_cases hi4 : i < 4
      · have hEqF := buildPrefillChunkInputsAux_getElem_lt spec kCache vCache p0 c.layerStart 0 c.layerCount #[xCur, cos, sin, mask] i hi4
        rw [hEqF]
        match i with
        | 0 => simpa [llmLayerChunkInDims] using hXD
        | 1 => simpa [llmLayerChunkInDims] using hCosD
        | 2 => simpa [llmLayerChunkInDims] using hSinD
        | 3 => simpa [llmLayerChunkInDims] using hMaskD
        | _ + 4 => omega
      · have hEqF := buildPrefillChunkInputsAux_getElem_kv spec kCache vCache p0 c.layerStart 0 c.layerCount #[xCur, cos, sin, mask] (i - 4) (by omega)
        have hEqF' : frame[i]'(by rw [hFrameSz]; omega) =
            copyKVCacheToPrefill
              (if (i - 4) % 2 = 0 then kCache.getD (c.layerStart + (i - 4) / 2) #[]
               else vCache.getD (c.layerStart + (i - 4) / 2) #[])
              p0 spec.numKVHeads (spec.ctxLen - 1) (spec.ctxLen - spec.prefillLen) spec.headDim := by
          have h1 : frame[4 + (i - 4)]'(by rw [hFrameSz]; omega) = _ := hEqF
          have h2 : frame[i]'(by rw [hFrameSz]; omega) = frame[4 + (i - 4)]'(by rw [hFrameSz]; omega) := by congr 1; omega
          rw [h2, h1]; simp only [Nat.add_zero, beq_iff_eq]
        have hDimEq : (llmLayerChunkInDims spec spec.prefillLen c.layerCount)[i]'hi =
            { c := spec.numKVHeads, h := spec.ctxLen - spec.prefillLen, w := spec.headDim } := by
          have hi' : i < (([{ c := spec.hiddenSize, h := 1, w := spec.prefillLen },
                 { c := 1, h := spec.headDim / 2, w := spec.prefillLen },
                 { c := 1, h := spec.headDim / 2, w := spec.prefillLen },
                 { c := 1, h := spec.prefillLen, w := spec.ctxLen }] : List Vane.Pe.TensorDims) ++
               (List.replicate c.layerCount
                 ([{ c := spec.numKVHeads, h := spec.ctxLen - spec.prefillLen, w := spec.headDim },
                   { c := spec.numKVHeads, h := spec.ctxLen - spec.prefillLen, w := spec.headDim }] : List Vane.Pe.TensorDims)).flatten).length := hi
          have hEq0 : (llmLayerChunkInDims spec spec.prefillLen c.layerCount)[i]'hi =
              (([{ c := spec.hiddenSize, h := 1, w := spec.prefillLen },
                 { c := 1, h := spec.headDim / 2, w := spec.prefillLen },
                 { c := 1, h := spec.headDim / 2, w := spec.prefillLen },
                 { c := 1, h := spec.prefillLen, w := spec.ctxLen }] : List Vane.Pe.TensorDims) ++
               (List.replicate c.layerCount
                 ([{ c := spec.numKVHeads, h := spec.ctxLen - spec.prefillLen, w := spec.headDim },
                   { c := spec.numKVHeads, h := spec.ctxLen - spec.prefillLen, w := spec.headDim }] : List Vane.Pe.TensorDims)).flatten)[i]'hi' := rfl
          rw [hEq0, List.getElem_append_right (by simp; omega)]
          have hSub : i - 4 < (List.replicate c.layerCount
              ([{ c := spec.numKVHeads, h := spec.ctxLen - spec.prefillLen, w := spec.headDim },
                { c := spec.numKVHeads, h := spec.ctxLen - spec.prefillLen, w := spec.headDim }] : List Vane.Pe.TensorDims)).flatten.length := by
            simp; omega
          have hMem := List.getElem_mem hSub
          simp only [List.mem_flatten, List.mem_replicate] at hMem
          rcases hMem with ⟨_, ⟨_, rfl⟩, hm2⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
          rcases hm2 with heq | heq <;> exact heq
        change SurfaceHasDims ((llmLayerChunkInDims spec spec.prefillLen c.layerCount)[i]'_) _
        rw [hEqF', hDimEq]; unfold copyKVCacheToPrefill; exact ⟨_, rfl⟩
    have hAllClean : ∀ i (hi : i < frame.size), SurfaceClean (frame[i]'hi) := by
      intro i hi
      by_cases hi4 : i < 4
      · have hEqF := buildPrefillChunkInputsAux_getElem_lt spec kCache vCache p0 c.layerStart 0 c.layerCount #[xCur, cos, sin, mask] i hi4
        rw [hEqF]
        match i with
        | 0 => exact hXC
        | 1 => exact hCosC
        | 2 => exact hSinC
        | 3 => exact hMaskC
        | _ + 4 => omega
      · have hEqF := buildPrefillChunkInputsAux_getElem_kv spec kCache vCache p0 c.layerStart 0 c.layerCount #[xCur, cos, sin, mask] (i - 4) (by omega)
        have hEqF' : frame[i]'hi = _ :=
          (by congr 1; omega : frame[i]'hi = frame[4 + (i - 4)]'(by rw [hFrameSz]; omega)).trans hEqF
        rw [hEqF']; simp only [Nat.add_zero]
        have hlLt : c.layerStart + (i - 4) / 2 < spec.numLayers := by omega
        split
        · refine LlmTopKProps.surfaceClean_copyKVCacheToPrefill ?_ _ _ _ _ _
          simp only [Array.getD, show c.layerStart + (i - 4) / 2 < kCache.size by omega, ↓reduceDIte]
          exact hkC _ hlLt
        · refine LlmTopKProps.surfaceClean_copyKVCacheToPrefill ?_ _ _ _ _ _
          simp only [Array.getD, show c.layerStart + (i - 4) / 2 < vCache.size by omega, ↓reduceDIte]
          exact hvC _ hlLt
    obtain ⟨hNN, hNorm⟩ := inputsClean_of_all_surfaceClean frame hAllClean
    have hInLocs := llmPrefillGraphInLocs_valid P (slotIdx := slotIdx) hci
    have hDstValid := llmPrefillDstOffs_valid P hci
    have hInLocsSz : (llmPrefillGraphInLocs P.L.bundle.bss ci c.layerCount).size = B.compiled.vc.part.inputs.size := by
      have h1 := B.compiled.hPartInSz
      have h2 : (llmLayerChunkExpectedInDims spec spec.prefillLen c.layerCount).size = 4 + 2 * c.layerCount := by
        rw [← Array.length_toList, ← List.length_map (f := fun t : Nat × Nat × Nat => ({ c := t.1, h := t.2.1, w := t.2.2 } : Vane.Pe.TensorDims)),
            hInDimsEq]; simp [llmLayerChunkInDims]; omega
      have h3 : (llmPrefillGraphInLocs P.L.bundle.bss ci c.layerCount).size = 4 + 2 * c.layerCount := by
        unfold llmPrefillGraphInLocs; simp [llmPrefillKvIns_length]; omega
      dsimp only [c] at h2 h3 ⊢; omega
    have h0_slotFds : ∀ j < P.L.bundle.numProgs,
        s0.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) = BitVec.ofNat 64 (5 + j) := by
      intro j hj; rw [← hSlotFds j hj]
      refine read64_eq_of_read8 fun k hk => ?_
      rw [llmBssAddr_add]; exact h0_unch _ fun off ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
    have hInputsMem : ∀ gi (hgi : gi < B.compiled.vc.part.inputs.size),
        let (bk, off, sz) := (llmPrefillGraphInLocs P.L.bundle.bss ci c.layerCount)[gi]'(hInLocsSz.symm ▸ hgi)
        s0.cpu.mem.readBytes (llmBaseAddr P.L wBase
          (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride)) bk off) sz =
          surfaceToBytes (frame[gi]'(by rw [hFrameSz]; have := hInLocsSz; unfold llmPrefillGraphInLocs at this; simp [llmPrefillKvIns_length] at this; omega)) := by
      intro gi hgi
      have hgi4 : gi < 4 + 2 * c.layerCount := by
        have := hInLocsSz; unfold llmPrefillGraphInLocs at this; simp [llmPrefillKvIns_length] at this; omega
      by_cases h4 : gi < 4
      · have hEqF := buildPrefillChunkInputsAux_getElem_lt spec kCache vCache p0 c.layerStart 0 c.layerCount #[xCur, cos, sin, mask] gi h4
        rw [hEqF]
        have hLoc : (llmPrefillGraphInLocs P.L.bundle.bss ci c.layerCount)[gi]'(hInLocsSz.symm ▸ hgi) =
            ([(LLM_BASE_BSS, if ci % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff, P.L.bundle.bss.xPreBytes),
              (LLM_BASE_BSS, P.L.bundle.bss.cosScratchOff, P.L.bundle.bss.ropePreBytes),
              (LLM_BASE_BSS, P.L.bundle.bss.sinScratchOff, P.L.bundle.bss.ropePreBytes),
              (LLM_BASE_BSS, P.L.bundle.bss.maskScratchOff, P.L.bundle.bss.maskPreBytes)] : List (Nat × Nat × Nat))[gi]'h4 := by
          simp only [llmPrefillGraphInLocs, List.getElem_toArray]; exact List.getElem_append_left h4
        rw [hLoc]
        have hPres0 : ∀ off len, P.L.bundle.bss.xBufAOff ≤ off → off + len ≤ P.L.bundle.bss.prefillKvScratchOff →
            s0.cpu.mem.readBytes (llmBssAddr P.L off) len = s.cpu.mem.readBytes (llmBssAddr P.L off) len := fun off len h1 h2 => by
          apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
          intro k hk1 _; have hk : k < len := by rw [readBytes_len] at hk1; exact hk1
          rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
          exact h0_unch _ fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
        have hXP := P.L.bssBounds.xPre_le_xBuf; have hRP := P.L.bssBounds.ropePre_le_ropeBuf; have hMP := P.L.bssBounds.maskPre_le_maskBuf
        match gi with
        | 0 =>
          dsimp only [List.getElem_cons_zero, llmBaseAddr]
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [hPres0 _ _ (by split <;> omega) (by split <;> omega)]; exact hXMem
        | 1 =>
          dsimp only [List.getElem_cons_succ, List.getElem_cons_zero, llmBaseAddr]
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [hPres0 _ _ (by omega) (by omega)]; exact hCosMem
        | 2 =>
          dsimp only [List.getElem_cons_succ, List.getElem_cons_zero, llmBaseAddr]
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [hPres0 _ _ (by omega) (by omega)]; exact hSinMem
        | 3 =>
          dsimp only [List.getElem_cons_succ, List.getElem_cons_zero, llmBaseAddr]
          simp only [beq_self_eq_true, ↓reduceIte]
          rw [hPres0 _ _ (by omega) (by omega)]; exact hMaskMem
        | _ + 4 => omega
      · have hEqF := buildPrefillChunkInputsAux_getElem_kv spec kCache vCache p0 c.layerStart 0 c.layerCount #[xCur, cos, sin, mask] (gi - 4) (by omega)
        have hEqF' : frame[gi]'(by rw [hFrameSz]; omega) =
            copyKVCacheToPrefill
              (if (gi - 4) % 2 = 0 then kCache.getD (c.layerStart + (gi - 4) / 2) #[]
               else vCache.getD (c.layerStart + (gi - 4) / 2) #[])
              p0 spec.numKVHeads (spec.ctxLen - 1) (spec.ctxLen - spec.prefillLen) spec.headDim := by
          have h1 : frame[4 + (gi - 4)]'(by rw [hFrameSz]; omega) = _ := hEqF
          have h2 : frame[gi]'(by rw [hFrameSz]; omega) = frame[4 + (gi - 4)]'(by rw [hFrameSz]; omega) := by congr 1; omega
          rw [h2, h1]; simp only [Nat.add_zero, beq_iff_eq]
        have hLoc : (llmPrefillGraphInLocs P.L.bundle.bss ci c.layerCount)[gi]'(hInLocsSz.symm ▸ hgi) =
            (LLM_BASE_BSS, P.L.bundle.bss.prefillKvScratchOff + (gi - 4) * P.L.bundle.bss.kvPrefillCacheBytes,
              P.L.bundle.bss.kvPrefillCacheBytes) := by
          simp only [llmPrefillGraphInLocs, List.getElem_toArray]
          rw [List.getElem_append_right (by simp; omega)]
          have hKv := llmPrefillKvIns_getElem P.L.bundle.bss.prefillKvScratchOff P.L.bundle.bss.kvPrefillCacheBytes c.layerCount (gi - 4) (by omega)
          simpa using hKv
        rw [hLoc, hEqF']
        simpa [llmBaseAddr] using hPreKvMem0 (gi - 4) (by omega)
    apply srv_with_state; intro s0b hs0b
    have h0b_mem : s0b.cpu.mem = s0.cpu.mem := by rw [hs0b]; rfl
    have h0b_os : s0b.cpu.os = s0.cpu.os := by rw [hs0b]; rfl
    have h0b_dev : s0b.dev = s0.dev := by rw [hs0b]
    refine fn_run_chunk_chain_spec (P := P) (ctx := ctx) (B := B)
      (chunkDescOff := P.L.preTableOff + 64 * ci)
      (wBase := wBase) (kvSlotOff := P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride)
      (retPc := pcAt 214) (frame := frame)
      (P.L.preChunkTable_at ci (P.preChunksLen.symm ▸ hci))
      hInLocs hInLocsSz hDstValid hDimsIn hNN hNorm (h0b_mem ▸ hInputsMem)
      (by rw [hs0b]; simp [h0r]) (by rw [hs0b]; rfl) (h0b_mem ▸ h0mem) (h0b_mem ▸ h0wt)
      (by rw [h0b_os, h0os]; exact hAneOpen)
      (h0b_mem ▸ h0_slotFds)
      (by rw [h0b_dev, h0dev]; exact hAneSlots)
      (by rw [hs0b]; simp [readReg64_writeReg64_gpr])
      (by rw [hs0b]; simp [readReg64_writeReg64_gpr, h0_reg 20#5 (by decide) (by decide), hx20])
      (by rw [hs0b]; simp [readReg64_writeReg64_gpr, h0_reg 22#5 (by decide) (by decide), hx22])
      (by rw [hs0b]; simp [readReg64_writeReg64_gpr, h0_reg 23#5 (by decide) (by decide), hx23])
      (by rw [hs0b]; simp [readReg64_writeReg64_gpr, h0_reg 26#5 (by decide) (by decide), hx26])
      (by rw [hs0b]; simp [readReg64_writeReg64_gpr]) ?_
    intro outSurfs s1 tr1 hEvalOk h1r h1pc hf1' hOutMem1 hOutUnch1' h1os' h1dev' hEx1 hOp1 hLd1 hCl1 h1reg
    have hf1 : MemFramePreserved s0.cpu.mem s1.cpu.mem := h0b_mem ▸ hf1'
    have hOutUnch1 : ∀ a,
        (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        (∀ k < B.scratchBytes, a ≠ llmBssAddr P.L (P.L.bundle.bss.stageScratchOff + k)) →
        (∀ p ∈ ((if ci % 2 == 0 then P.L.bundle.bss.xBufBOff else P.L.bundle.bss.xBufAOff), P.L.bundle.bss.xPreBytes) ::
            llmLayerKvDsts P.L.bundle.bss.kvNewScratchOff P.L.bundle.bss.kvNewPreBytes c.layerCount,
          ∀ k < p.2, a ≠ llmBssAddr P.L (p.1 + k)) →
        s1.cpu.mem.read8 a = s0.cpu.mem.read8 a := fun a ha1 ha2 ha3 =>
      (hOutUnch1' a ha1 ha2 ha3).trans (by rw [h0b_mem])
    have h1os : s1.cpu.os = s0.cpu.os := h1os'.trans h0b_os
    have h1dev : s1.dev = s0.dev := h1dev'.trans h0b_dev
    have h1mem := llmMemOk_of_frame h0mem hf1
    have h1code := h1mem.codeLoaded
    have h1wt := weightsMappedOk_of_frame h0wt hf1
    have h1_reg : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => by
      rw [h1reg r hr1 hr2, hs0b]
      have hne := reg_ne_of_range hr1 hr2
      simp only [setPC_readReg64, readReg64_writeReg64_gpr,
        beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 0 (Or.inl (by omega)) (by omega)), Bool.false_eq_true, ↓reduceIte]
      exact h0_reg r hr1 hr2
    have h1_unch : ∀ a,
        (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
        s1.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a haLA haScr => by
      rw [hOutUnch1 a haLA (fun k hk => by have := B.hScratchLe; exact haScr (P.L.bundle.bss.stageScratchOff + k) (by omega) (by omega))
            (fun p hp k hk => by have := hDstValid.1 p hp; exact haScr (p.1 + k) (by omega) (by omega))]
      exact h0_unch a fun off ho1 ho2 => haScr off (by omega) (by omega)
    -- Output dimensions from `P.chunksTotal.1`
    have hDimsOut : SurfacesHaveDims (llmLayerChunkOutDims spec spec.prefillLen c.layerCount) outSurfs := by
      have hInD' : SurfacesHaveDims (llmLayerChunkInDims spec spec.prefillLen c.layerCount) frame := hInDimsEq ▸ hDimsIn
      have hTot := P.chunksTotal.1 ⟨ci, hci⟩ frame hInD' hNN hNorm
      rcases hTot.2 with ⟨outs', hEv', hD'⟩
      have hEq : outs' = outSurfs := Except.ok.inj (hEv'.symm.trans hEvalOk)
      exact hEq ▸ hD'
    rcases hDimsOut with ⟨hOutSz0, hOutDimAt⟩
    have hOutSz : outSurfs.size = 1 + 2 * c.layerCount := by simp [llmLayerChunkOutDims] at hOutSz0; omega
    have hOut0Dim : SurfaceHasDims { c := spec.hiddenSize, h := 1, w := spec.prefillLen } (outSurfs[0]'(by omega)) := by
      simpa [llmLayerChunkOutDims] using hOutDimAt ⟨0, by simp [llmLayerChunkOutDims]⟩
    have hOutKvDim : ∀ si (hsi : si < 2 * c.layerCount),
        SurfaceHasDims { c := spec.numKVHeads, h := spec.prefillLen, w := spec.headDim } (outSurfs[1 + si]'(by omega)) := by
      intro si hsi
      have h1 : SurfaceHasDims ((llmLayerChunkOutDims spec spec.prefillLen c.layerCount)[1 + si]'(by simp [llmLayerChunkOutDims]; omega))
          (outSurfs[1 + si]'(by omega)) := hOutDimAt ⟨1 + si, by simp [llmLayerChunkOutDims]; omega⟩
      have hDimEq : (llmLayerChunkOutDims spec spec.prefillLen c.layerCount)[1 + si]'(by simp [llmLayerChunkOutDims]; omega) =
          { c := spec.numKVHeads, h := spec.prefillLen, w := spec.headDim } := by
        unfold llmLayerChunkOutDims
        have hSub : si < (List.replicate c.layerCount
            ([{ c := spec.numKVHeads, h := spec.prefillLen, w := spec.headDim },
              { c := spec.numKVHeads, h := spec.prefillLen, w := spec.headDim }] : List Vane.Pe.TensorDims)).flatten.length := by simp; omega
        have hMem := List.getElem_mem hSub
        simp only [List.mem_flatten, List.mem_replicate] at hMem
        rcases hMem with ⟨_, ⟨_, rfl⟩, hm2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm2
        have hShift : ({ c := spec.hiddenSize, h := 1, w := spec.prefillLen } ::
            (List.replicate c.layerCount
              ([{ c := spec.numKVHeads, h := spec.prefillLen, w := spec.headDim },
                { c := spec.numKVHeads, h := spec.prefillLen, w := spec.headDim }] : List Vane.Pe.TensorDims)).flatten)[1 + si]'(by simp; omega) =
            (List.replicate c.layerCount
              ([{ c := spec.numKVHeads, h := spec.prefillLen, w := spec.headDim },
                { c := spec.numKVHeads, h := spec.prefillLen, w := spec.headDim }] : List Vane.Pe.TensorDims)).flatten[si]'hSub := by
          have : 1 + si = si + 1 := by omega
          simp [this]
        rw [hShift]
        rcases hm2 with heq | heq <;> exact heq
      rwa [hDimEq] at h1
    rcases hOutMem1 with ⟨_, hDstAt⟩
    let xOutOff := if ci % 2 == 0 then P.L.bundle.bss.xBufBOff else P.L.bundle.bss.xBufAOff
    have hOut0Mem1 : s1.cpu.mem.readBytes (llmBssAddr P.L xOutOff) P.L.bundle.bss.xPreBytes =
        surfaceToBytes (outSurfs[0]'(by omega)) := by
      have h0 := hDstAt 0 (by simp [llmPrefillDstOffs])
      simpa [llmPrefillDstOffs, xOutOff] using h0
    have hOutKvMem1 : ∀ si (hsi : si < 2 * c.layerCount),
        s1.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewPreBytes))
          P.L.bundle.bss.kvNewPreBytes = surfaceToBytes (outSurfs[1 + si]'(by omega)) := by
      intro si hsi
      have hDstLen : (llmPrefillDstOffs P.L.bundle.bss ci c.layerCount).length = 1 + 2 * c.layerCount := by
        unfold llmPrefillDstOffs; simp [llmLayerKvDsts_length]; omega
      have h1 := hDstAt (1 + si) (by rw [hDstLen]; omega)
      have hEqLoc : (llmPrefillDstOffs P.L.bundle.bss ci c.layerCount)[1 + si]'(by rw [hDstLen]; omega) =
          (P.L.bundle.bss.kvNewScratchOff + si * P.L.bundle.bss.kvNewPreBytes, P.L.bundle.bss.kvNewPreBytes) := by
        have hIdxS : (llmPrefillDstOffs P.L.bundle.bss ci c.layerCount)[1 + si]'(by rw [hDstLen]; omega) =
            (llmPrefillDstOffs P.L.bundle.bss ci c.layerCount)[si + 1]'(by rw [hDstLen]; omega) := by
          congr 1; omega
        rw [hIdxS]; unfold llmPrefillDstOffs; rw [List.getElem_cons_succ]
        exact llmLayerKvDsts_getElem _ _ _ si hsi
      dsimp only [c] at hEqLoc
      simpa [hEqLoc] using h1
    -- Unfold `runPrefillChunksAux`
    have hExecStepEq : srv.execCounts.prefillSteps.getD ci 0 = B.plan.stages.size := P.preStepsEq ci hci
    have hRunUnfold : runPrefillChunksAux spec srv.execCounts cos sin mask p0 ci xCur kCache vCache execsAcc =
        match firstNaNInSurfaces outSurfs with
        | some _ => some (.nanFault (execsAcc + B.plan.stages.size))
        | none =>
          let xNext := canonicalizeNegZeroSurface (outSurfs.getD 0 #[])
          let (kCache', vCache') := applyPrefillKVUpdatesAux spec outSurfs p0 c.layerStart 0 c.layerCount kCache vCache
          runPrefillChunksAux spec srv.execCounts cos sin mask p0 (ci + 1) xNext kCache' vCache' (execsAcc + B.plan.stages.size) := by
      conv => lhs; unfold runPrefillChunksAux
      simp only [hci, ↓reduceDIte]
      change (match evalOnnxBytes c.rawOnnx spec.compileOpts frame with
        | .error _ => none
        | .ok outs =>
          if outs.size != 1 + 2 * c.layerCount then none
          else match firstNaNInSurfaces outs with
            | some _ => some (PrefillChunksOutcome.nanFault (execsAcc + srv.execCounts.prefillSteps.getD ci 0))
            | none =>
              let xNext := canonicalizeNegZeroSurface (outs.getD 0 #[])
              let (kCache', vCache') := applyPrefillKVUpdatesAux spec outs p0 c.layerStart 0 c.layerCount kCache vCache
              runPrefillChunksAux spec srv.execCounts cos sin mask p0 (ci + 1) xNext kCache' vCache'
                (execsAcc + srv.execCounts.prefillSteps.getD ci 0)) = _
      rw [hEvalOk, hExecStepEq]; simp [hOutSz]
    have h1_presRM : ∀ off, P.L.bundle.bss.cosScratchOff ≤ off → off < P.L.bundle.bss.kvNewScratchOff →
        s1.cpu.mem.read8 (llmBssAddr P.L off) = s.cpu.mem.read8 (llmBssAddr P.L off) := fun off ho1 ho2 => by
      rw [hOutUnch1 _ (fun b hb => (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm)
            (fun b hb => by have := B.hScratchLe; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            (fun p hp b hb => by
              rcases List.mem_cons.mp hp with rfl | hmemKv
              · have := P.L.bssBounds.xPre_le_xBuf; exact (llmBss_addr_ne_of_lt P.L (by split <;> omega) (by omega) (by split <;> omega)).symm
              · rcases List.getElem_of_mem hmemKv with ⟨j, hj, rfl⟩
                have hj' : j < 2 * c.layerCount := by rw [llmLayerKvDsts_length] at hj; exact hj
                rw [llmLayerKvDsts_getElem _ _ _ j hj'] at hb ⊢
                have hm : (j + 1) * P.L.bundle.bss.kvNewPreBytes ≤ 2 * c.layerCount * P.L.bundle.bss.kvNewPreBytes :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, Nat.one_mul] at hm; have hmp1 := hMaxP.1; dsimp only [c] at hm hmp1
                exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
      exact h0_unch _ fun o ho1' ho2' => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
    exact prefill_chunk_post_214 hs hHasPre hP0Fit hci hkSz hvSz hkD hvD hkC hvC
      hmem hwt hAneOpen hSlotFds hAneSlots hReqPos hCosMem hSinMem hMaskMem hkMem hvMem
      hx19 hx20 hx22 hx23 hx24 hx25 hx26 h1r h1pc (hf0.trans hf1) h1_unch h1_presRM
      (h1os.trans h0os) (h1dev.trans h0dev) hEx1 hOp1 hLd1 hCl1 h1_reg
      hOutSz hOut0Dim hOutKvDim hOut0Mem1 hOutKvMem1 hRunUnfold hcont
      (fun hxD hxC hkSz5 hvSz5 hkD5 hvD5 hkC5 hvC5 =>
        ih (ci := ci + 1) (execsAcc := execsAcc + B.plan.stages.size) (by omega) (by omega)
          hxD hxC hkSz5 hvSz5 hkD5 hvD5 hkC5 hvC5)

set_option maxHeartbeats 600000 in
theorem runPrefillDecodeFallbackAux_cons (spec : LlmModelSpec) (counts : LlmExecPlanCounts)
    (origLastTopK : Option SlotTopKOut) (slot : LlmKvSlotState) (pos execsAcc : Nat)
    (tok : UInt32) (rest : List UInt32) :
    runPrefillDecodeFallbackAux spec counts origLastTopK slot pos execsAcc (tok :: rest) =
      match runDecodeOneToken spec counts slot pos tok.toNat true with
      | none => none
      | some (slot', outTok, stepExecs) =>
        if outTok == TOKEN_INVALID then
          some ({ initLlmKvSlotState spec with lastTopK := origLastTopK }, POS_POISONED, execsAcc + stepExecs)
        else
          runPrefillDecodeFallbackAux spec counts origLastTopK slot' (pos + 1) (execsAcc + stepExecs) rest := rfl

set_option maxHeartbeats 800000 in
theorem prefill_fallback_loop_run {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {wBase : BitVec 64} {slotIdx p0 count : Nat} {tokens : List UInt32}
    {origLastTopK : Option SlotTopKOut}
    (hs : slotIdx < spec.maxSlots)
    (hLen : tokens.length = count)
    (hCountLe : count ≤ spec.maxPrefillTokens)
    (hPosFit : p0 + count ≤ spec.ctxLen)
    (hToks : ∀ i (hi : i < count), (tokens[i]'(hLen.symm ▸ hi)).toNat < spec.vocabSize)
    (rem : Nat) :
    ∀ {idx : Nat} {slot : LlmKvSlotState} {s : VaneState} {tr : List VaneEffect} {execsAcc : Nat},
      idx ≤ count →
      count - idx = rem →
      slot.pos = p0 + idx →
      slot.lastTopK = origLastTopK →
      (hkSz : slot.kCache.size = spec.numLayers) →
      (hvSz : slot.vCache.size = spec.numLayers) →
      (∀ l (hl : l < spec.numLayers),
        SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (slot.kCache[l]'(hkSz.symm ▸ hl))) →
      (∀ l (hl : l < spec.numLayers),
        SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (slot.vCache[l]'(hvSz.symm ▸ hl))) →
      (∀ l (hl : l < spec.numLayers), SurfaceClean (slot.kCache[l]'(hkSz.symm ▸ hl))) →
      (∀ l (hl : l < spec.numLayers), SurfaceClean (slot.vCache[l]'(hvSz.symm ▸ hl))) →
      (∀ l (hl : l < spec.numLayers),
        s.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
          (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
          surfaceToBytes (slot.kCache[l]'(hkSz.symm ▸ hl))) →
      (∀ l (hl : l < spec.numLayers),
        s.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
          (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
          surfaceToBytes (slot.vCache[l]'(hvSz.symm ▸ hl))) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 235 →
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
      s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) = BitVec.ofNat 32 p0 →
      (∀ i (hi : i < count),
        s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28 + 4 * i)) = (tokens[i]'(hLen.symm ▸ hi)).toBitVec) →
      s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR →
      s.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff →
      s.cpu.readReg64 (.gpr 22#5) = wBase →
      s.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff →
      s.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 idx →
      s.cpu.readReg64 (.gpr 25#5) = BitVec.ofNat 64 count →
      s.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride) →
      (∀ slotFin newPos execsFin s' tr',
        runPrefillDecodeFallbackAux spec srv.execCounts origLastTopK slot (p0 + idx) execsAcc (tokens.drop idx) =
          some (slotFin, newPos, execsFin) →
        s'.cpu.status = .Running →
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
        accelExecCount tr' + execsAcc = accelExecCount tr + execsFin →
        (∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        (if newPos = POS_POISONED then
          s'.cpu.pc = pcAt 247 ∧
          slotFin = { initLlmKvSlotState spec with lastTopK := origLastTopK }
         else
          s'.cpu.pc = pcAt 256 ∧
          newPos = (p0 + count).toUInt32 ∧
          slotFin.pos = p0 + count ∧
          slotFin.lastTopK = origLastTopK ∧
          ∃ (hkFin : slotFin.kCache.size = spec.numLayers) (hvFin : slotFin.vCache.size = spec.numLayers),
          (∀ l (hl : l < spec.numLayers),
            SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (slotFin.kCache[l]'(hkFin.symm ▸ hl)) ∧
            SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (slotFin.vCache[l]'(hvFin.symm ▸ hl)) ∧
            SurfaceClean (slotFin.kCache[l]'(hkFin.symm ▸ hl)) ∧ SurfaceClean (slotFin.vCache[l]'(hvFin.symm ▸ hl)) ∧
            s'.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
              (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
              surfaceToBytes (slotFin.kCache[l]'(hkFin.symm ▸ hl)) ∧
            s'.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
              (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
              surfaceToBytes (slotFin.vCache[l]'(hvFin.symm ▸ hl)))) →
        VaneServerStepReachesTrace .h17 done s' tr') →
      VaneServerStepReachesTrace .h17 done s tr := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hCtxLt32 := specValid_ctxLt P.specValid
  have hReqGe := P.L.bssBounds.reqBuf_ge_prefill
  have hPosPoisonV : POS_POISONED.toNat = 2 ^ 32 - 1 := rfl
  induction rem with
  | zero =>
    intro idx slot s tr execsAcc hIdxLe hrem hSlotPos hLast hkSz hvSz hkD hvD hkC hvC hkMem hvMem
      hrun hpc hmem _ _ _ _ _ _ _ _ _ _ hx24 hx25 _ hcont
    have hIdxEq : idx = count := by omega
    subst idx
    have hcode := hmem.codeLoaded
    have hCondT : ConditionHolds .CS
        (AddWithCarry64 (BitVec.ofNat 64 count) (~~~(BitVec.ofNat 64 count)) true).2 = true := by
      rw [condHolds_hs_after_cmp64, decide_eq_true_eq]; exact Nat.le_refl _
    refine ls_cmpReg 235 (.gpr 24#5) (.gpr 25#5) hrun hpc hcode ?_
    refine ls_bCond_true 236 256 .CS 0x50#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, hx24, hx25]; exact hCondT) ?_
    have hDropNil : tokens.drop count = [] := List.drop_eq_nil_iff.mpr (by omega)
    have hRunEq : runPrefillDecodeFallbackAux spec srv.execCounts origLastTopK slot (p0 + count) execsAcc (tokens.drop count) =
        some (slot, (p0 + count).toUInt32, execsAcc) := by rw [hDropNil]; rfl
    have hNePois : (p0 + count).toUInt32 ≠ POS_POISONED := by
      intro h; have h1 := congrArg UInt32.toNat h
      have h2 : (p0 + count).toUInt32.toNat = p0 + count := by
        rw [Nat.toUInt32]; simp [Nat.mod_eq_of_lt (by omega : p0 + count < 2 ^ 32)]
      omega
    refine hcont slot (p0 + count).toUInt32 execsAcc _ tr hRunEq (by simp [hrun]) (MemFramePreserved.refl _)
      (fun _ _ _ _ => rfl) rfl rfl rfl rfl rfl rfl (fun _ _ => rfl) ?_
    rw [ite_eq_right_iff.mpr fun h => absurd h hNePois]
    exact ⟨rfl, rfl, hSlotPos, hLast, hkSz, hvSz, fun l hl =>
      ⟨hkD l hl, hvD l hl, hkC l hl, hvC l hl, hkMem l hl, hvMem l hl⟩⟩
  | succ rem' ih =>
    intro idx slot s tr execsAcc hIdxLe hrem hSlotPos hLast hkSz hvSz hkD hvD hkC hvC hkMem hvMem
      hrun hpc hmem hwt hAneOpen hSlotFds hAneSlots
      hReqPos hReqToks hx19 hx20 hx22 hx23 hx24 hx25 hx26 hcont
    have hIdxLt : idx < count := by omega
    have hcode := hmem.codeLoaded
    let tok := tokens[idx]'(hLen.symm ▸ hIdxLt)
    have hTokLt : tok.toNat < spec.vocabSize := hToks idx hIdxLt
    have hCondF : ConditionHolds .CS
        (AddWithCarry64 (BitVec.ofNat 64 idx) (~~~(BitVec.ofNat 64 count)) true).2 = false := by
      rw [condHolds_hs_after_cmp64, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hCfg6 := llmCfg_bss_at hmem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    have hP0ZE : (BitVec.ofNat 32 p0).zeroExtend 64 = BitVec.ofNat 64 p0 := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : p0 < 2 ^ 32), Nat.mod_eq_of_lt (by omega : p0 < 2 ^ 64)]
    have hTokZE : tok.toBitVec.zeroExtend 64 = BitVec.ofNat 64 tok.toNat := by
      apply BitVec.eq_of_toNat_eq
      have hlt : tok.toNat < 2 ^ 32 := tok.toBitVec.isLt
      simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : tok.toNat < 2 ^ 64)]
    have hIdxShl2 : (BitVec.ofNat 64 idx) <<< 2 = BitVec.ofNat 64 (4 * idx) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
          show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_comm]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    -- Steps 235..243: check loop bound, load `pos + idx` and `tokens[idx]`, call `fn_decode_one_core`
    refine ls_cmpReg 235 (.gpr 24#5) (.gpr 25#5) hrun hpc hcode ?_
    refine ls_bCond_false 236 .CS 0x50#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, hx24, hx25]; exact hCondF) ?_
    refine ls_ldr64 237 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
      (llmBssAddr P.L P.L.bundle.bss.reqBufOff) (by simp [hrun]) rfl hcode
      (by simp [hx19]) hCfg6.1 hCfg6.2.1 ?_
    refine ls_ldr32 238 .x0 .x9 0x14#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) (BitVec.ofNat 32 p0)
      (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, llmBssAddr_add])
      (llmBss_canRead hmem (by omega)) hReqPos ?_
    refine ls_addRegLsl 239 .x0 .x0 (.gpr 24#5) 0 (BitVec.ofNat 64 (p0 + idx)) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hP0ZE, hx24, bv64_add_ofNat_pack]) ?_
    refine ls_addImm 240 .x10 .x9 0x1c#12 false (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28))
      (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, show BitVec.zeroExtend 64 0x1c#12 = BitVec.ofNat 64 28 from rfl, llmBssAddr_add]) ?_
    refine ls_addRegLsl 241 .x10 .x10 (.gpr 24#5) 2 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28 + 4 * idx))
      (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx24, hIdxShl2, llmBssAddr_add]) ?_
    refine ls_ldr32 242 .x1 .x10 0#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28 + 4 * idx)) tok.toBitVec
      (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr])
      (llmBss_canRead hmem (by omega)) (hReqToks idx hIdxLt) ?_
    refine ls_bl 243 1056 0xcb4#64 (by simp [hrun]) rfl hcode ?_
    apply srv_with_state; intro s0b hs0b
    have h0b_mem : s0b.cpu.mem = s.cpu.mem := by rw [hs0b]; rfl
    have h0b_os : s0b.cpu.os = s.cpu.os := by rw [hs0b]; rfl
    have h0b_dev : s0b.dev = s.dev := by rw [hs0b]
    refine fn_decode_one_core_kv_spec (P := P) (ctx := ctx) (wBase := wBase) (slotIdx := slotIdx)
      (pos := p0 + idx) (token := tok.toNat) (kCache := slot.kCache) (vCache := slot.vCache) (retPc := pcAt 244)
      hs (by omega) hTokLt hkSz hvSz hkD hvD hkC hvC
      (fun l hl => by rw [h0b_mem]; exact hkMem l hl) (fun l hl => by rw [h0b_mem]; exact hvMem l hl)
      (by rw [hs0b]; simp [hrun]) (by rw [hs0b]; rfl) (h0b_mem ▸ hmem) (h0b_mem ▸ hwt)
      (by rw [h0b_os]; exact hAneOpen) (fun j hj => by rw [h0b_mem]; exact hSlotFds j hj) (by rw [h0b_dev]; exact hAneSlots)
      (by rw [hs0b]; simp [readReg64_writeReg64_gpr])
      (by rw [hs0b]; simp [readReg64_writeReg64_gpr, hTokZE])
      (by rw [hs0b]; simp [readReg64_writeReg64_gpr, hx19])
      (by rw [hs0b]; simp [readReg64_writeReg64_gpr, hx20])
      (by rw [hs0b]; simp [readReg64_writeReg64_gpr, hx22])
      (by rw [hs0b]; simp [readReg64_writeReg64_gpr, hx23])
      (by rw [hs0b]; simp [readReg64_writeReg64_gpr, hx26])
      (by rw [hs0b]; simp [readReg64_writeReg64_gpr]) ?_
    intro outcome s1 tr1; dsimp only
    intro hDecRun h1r h1pc hf1' hUnch1' h1os' h1dev' hOp1 hLd1 hCl1 h1reg hOut1
    have hf1 : MemFramePreserved s.cpu.mem s1.cpu.mem := h0b_mem ▸ hf1'
    have hUnch1 : ∀ a,
        (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
        (∀ off < P.L.bundle.bss.kvSlotStride,
          a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off)) →
        s1.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a h1 h2 h3 => (hUnch1' a h1 h2 h3).trans (by rw [h0b_mem])
    have h1os : s1.cpu.os = s.cpu.os := h1os'.trans h0b_os
    have h1dev : s1.dev = s.dev := h1dev'.trans h0b_dev
    have h1mem := llmMemOk_of_frame hmem hf1
    have h1code := h1mem.codeLoaded
    have h1wt := weightsMappedOk_of_frame hwt hf1
    have h1_reg : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 27#5 →
        s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 hr27 => by
      rw [h1reg r hr1 hr2 hr27, hs0b]
      have hne := reg_ne_of_range (by omega) hr2
      simp [readReg64_writeReg64_gpr,
        beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 10 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 9 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 1 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 0 (Or.inl (by omega)) (by omega))]
    have hDropCons : tokens.drop idx = tok :: tokens.drop (idx + 1) := by
      rw [List.drop_eq_getElem_cons (by omega)]
    cases outcome with
    | nanFault stage off stepExecs =>
      rcases hOut1 with ⟨h1_x0, _, _, h1_ex⟩
      have hRunOne : runDecodeOneToken spec srv.execCounts slot (p0 + idx) tok.toNat true =
          some ({ initLlmKvSlotState spec with lastTopK := some (.nanReset stage off) }, TOKEN_INVALID, stepExecs) := by
        unfold runDecodeOneToken; dsimp only; rw [hDecRun]
      have hRunFin : runPrefillDecodeFallbackAux spec srv.execCounts origLastTopK slot (p0 + idx) execsAcc (tokens.drop idx) =
          some ({ initLlmKvSlotState spec with lastTopK := origLastTopK }, POS_POISONED, execsAcc + stepExecs) := by
        rw [hDropCons]; unfold runPrefillDecodeFallbackAux; rw [hRunOne]; simp
      refine ls_cbnz_true 244 247 .x0 0xc#64 h1r h1pc h1code (by rw [h1_x0]; decide) ?_
      refine hcont { initLlmKvSlotState spec with lastTopK := origLastTopK } POS_POISONED (execsAcc + stepExecs) _ tr1
        hRunFin (by simp [h1r]) hf1 hUnch1 h1os h1dev hOp1 hLd1 hCl1 (by omega)
        (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h1_reg _ (by decide) (by decide) (by decide))
        (by simp)
    | ok xHidden kCache' vCache' stepExecs =>
      rcases hOut1 with ⟨h1_x0, h1_ex, _, _, _, hkSz', hvSz', hKv'⟩
      let slot' : LlmKvSlotState := { pos := p0 + idx + 1, kCache := kCache', vCache := vCache', lastTopK := origLastTopK }
      have hRunOne : runDecodeOneToken spec srv.execCounts slot (p0 + idx) tok.toNat true =
          some (slot', (0 : UInt32), stepExecs) := by
        unfold runDecodeOneToken; dsimp only; rw [hDecRun, hLast]; rfl
      have h0NeTIV : ((0 : UInt32) == TOKEN_INVALID) = false := by decide
      have hRunStep : runPrefillDecodeFallbackAux spec srv.execCounts origLastTopK slot (p0 + idx) execsAcc (tokens.drop idx) =
          runPrefillDecodeFallbackAux spec srv.execCounts origLastTopK slot' (p0 + (idx + 1)) (execsAcc + stepExecs) (tokens.drop (idx + 1)) := by
        rw [hDropCons, runPrefillDecodeFallbackAux_cons, hRunOne]
        simp only [h0NeTIV, Bool.false_eq_true, ↓reduceIte, show p0 + idx + 1 = p0 + (idx + 1) by omega]
      refine ls_cbnz_false 244 .x0 0xc#64 h1r h1pc h1code h1_x0 ?_
      refine ls_addImm 245 (.gpr 24#5) (.gpr 24#5) 1#12 false (BitVec.ofNat 64 (idx + 1)) (by simp [h1r]) rfl h1code
        (by simp [h1_reg 24#5 (by decide) (by decide) (by decide), hx24, show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_pack]) ?_
      refine ls_b 246 235 0xffffffffffffffd4#64 (by simp [h1r]) rfl h1code ?_
      apply srv_with_state; intro s2 hs2
      have h2_mem : s2.cpu.mem = s1.cpu.mem := by rw [hs2]; rfl
      have h2_os : s2.cpu.os = s.cpu.os := by rw [hs2]; exact h1os
      have h2_dev : s2.dev = s.dev := by rw [hs2]; exact h1dev
      have h2_reg_hi : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 24#5 → r ≠ 27#5 →
          s2.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 hr24 hr27 => by
        rw [hs2]; have hne := reg_ne_of_range (by omega) hr2
        simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
          beq_false_of_ne hr24, Bool.false_eq_true, ↓reduceIte]
        exact h1_reg r hr1 hr2 hr27
      have hSlotMul : (slotIdx + 1) * P.L.bundle.bss.kvSlotStride ≤ spec.maxSlots * P.L.bundle.bss.kvSlotStride :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hSlotMul
      have h2_slotFds : ∀ j < P.L.bundle.numProgs,
          s2.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) = BitVec.ofNat 64 (5 + j) := by
        intro j hj; rw [h2_mem, ← hSlotFds j hj]
        refine read64_eq_of_read8 fun k hk => ?_
        rw [llmBssAddr_add]
        exact hUnch1 _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun o ho => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      have h2_reqPos : s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) = BitVec.ofNat 32 p0 := by
        rw [h2_mem, ← hReqPos]; refine read32_eq_of_read8 fun k hk => ?_
        rw [llmBssAddr_add]
        exact hUnch1 _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun o ho => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      have h2_reqToks : ∀ i (hi : i < count),
          s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28 + 4 * i)) = (tokens[i]'(hLen.symm ▸ hi)).toBitVec := by
        intro i hi; rw [h2_mem, ← hReqToks i hi]; refine read32_eq_of_read8 fun k hk => ?_
        rw [llmBssAddr_add]
        exact hUnch1 _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun o ho => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      refine ih (idx := idx + 1) (slot := slot') (s := s2) (tr := tr1) (execsAcc := execsAcc + stepExecs)
        (by omega) (by omega) (by dsimp only [slot']; omega) rfl hkSz' hvSz'
        (fun l hl => (hKv' l hl).1) (fun l hl => (hKv' l hl).2.1)
        (fun l hl => (hKv' l hl).2.2.1) (fun l hl => (hKv' l hl).2.2.2.1)
        (fun l hl => by rw [h2_mem]; exact (hKv' l hl).2.2.2.2.1)
        (fun l hl => by rw [h2_mem]; exact (hKv' l hl).2.2.2.2.2)
        (by rw [hs2]; simp [h1r]) (by rw [hs2]; rfl) (h2_mem ▸ h1mem) (h2_mem ▸ h1wt)
        (by rw [h2_os]; exact hAneOpen) h2_slotFds (by rw [h2_dev]; exact hAneSlots)
        h2_reqPos h2_reqToks
        (by rw [h2_reg_hi 19#5 (by decide) (by decide) (by decide) (by decide), hx19])
        (by rw [h2_reg_hi 20#5 (by decide) (by decide) (by decide) (by decide), hx20])
        (by rw [h2_reg_hi 22#5 (by decide) (by decide) (by decide) (by decide), hx22])
        (by rw [h2_reg_hi 23#5 (by decide) (by decide) (by decide) (by decide), hx23])
        (by rw [hs2]; simp [readReg64_writeReg64_gpr])
        (by rw [h2_reg_hi 25#5 (by decide) (by decide) (by decide) (by decide), hx25])
        (by rw [h2_reg_hi 26#5 (by decide) (by decide) (by decide) (by decide), hx26]) ?_
      intro slotFin newPos execsFin s' tr' hRun' hrun' hf' hUnch' hos' hdev' hOp' hLd' hCl' hEx' hreg' hOut'
      refine hcont slotFin newPos execsFin s' tr' (by rw [hRunStep]; exact hRun') hrun'
        (hf1.trans (h2_mem ▸ hf'))
        (fun a haLA haScr haKv => by rw [hUnch' a haLA haScr haKv, h2_mem, hUnch1 a haLA haScr haKv])
        (hos'.trans h2_os) (hdev'.trans h2_dev) (hOp'.trans hOp1) (hLd'.trans hLd1) (hCl'.trans hCl1)
        (by omega)
        (fun r hr => by
          rw [hreg' r hr]
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
            exact h2_reg_hi _ (by decide) (by decide) (by decide) (by decide))
        hOut'

end Vane.Proofs.Elf.LlmPrefill
