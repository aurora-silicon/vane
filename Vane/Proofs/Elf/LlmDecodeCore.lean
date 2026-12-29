module

import all Vane.Proofs.Elf.LlmStepRules
import all Vane.Elf.LlmServerEmit
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.LlmHostPack
import all Vane.Proofs.Elf.LlmTopKProps
import Vane.Proofs.Elf.LlmSurfaceBridge
public import Vane.Proofs.Elf.LlmInv
import Vane.Proofs.Elf.LlmDecodeCoreChunk
import Vane.Proofs.Elf.LlmDecodeCoreHelpers
import Vane.Proofs.Elf.LlmHostOpsMask
import Vane.Proofs.Elf.LlmHostPackEmbed
import Vane.Proofs.Elf.LlmSurfaceBridgeBase
import Vane.Proofs.Elf.LlmSurfaceBridgePack

public section

/-!
# Decode Core & Per-Item Decode Pipeline Proofs (`Vane.Proofs.Elf.LlmDecodeCore`)

Top-level decode-core specifications `fn_decode_one_core_kv_spec` and `fn_decode_one_core_spec`
(`pcAt 1056..1102`). Helpers and the chunk loop live in the `LlmDecodeCoreHelpers` and
`LlmDecodeCoreChunk` submodules, re-exported here.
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
open Vane.Proofs.Elf.LlmHostOps
open Vane.Proofs.Elf.LlmTopKLoop
open Vane.Proofs.Elf.LlmInv
open Vane.Proofs.Elf.LlmExecBridge
open Vane.Proofs.Elf.LlmSurfaceBridge

set_option maxHeartbeats 600000 in
/-- Exact specification of `fn_decode_one_core` (`pcAt 1056..1102`):
    runs `fn_pack_embed_decode`, `fn_pack_rope_decode`, `fn_fill_decode_mask`, and
    `dec_core_chunk_loop`, matching `runDecodeChunksAux` bit-for-bit on `.ok` and `.nanFault`. -/
theorem fn_decode_one_core_kv_spec {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {wBase : BitVec 64} {slotIdx pos token : Nat}
    {kCache vCache : Array (Machine.Surface UInt16)}
    {s : VaneState} {tr : List VaneEffect} {retPc : BitVec 64}
    (hs : slotIdx < spec.maxSlots)
    (hPosLt : pos < spec.ctxLen)
    (hTokLt : token < spec.vocabSize)
    (hkSz : kCache.size = spec.numLayers)
    (hvSz : vCache.size = spec.numLayers)
    (hkDims : ∀ l (hl : l < spec.numLayers),
      SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (kCache[l]'(hkSz.symm ▸ hl)))
    (hvDims : ∀ l (hl : l < spec.numLayers),
      SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (vCache[l]'(hvSz.symm ▸ hl)))
    (hkClean : ∀ l (hl : l < spec.numLayers), SurfaceClean (kCache[l]'(hkSz.symm ▸ hl)))
    (hvClean : ∀ l (hl : l < spec.numLayers), SurfaceClean (vCache[l]'(hvSz.symm ▸ hl)))
    (hkMem : ∀ l (hl : l < spec.numLayers),
      s.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
        surfaceToBytes (kCache[l]'(hkSz.symm ▸ hl)))
    (hvMem : ∀ l (hl : l < spec.numLayers),
      s.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
        surfaceToBytes (vCache[l]'(hvSz.symm ▸ hl)))
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 1056)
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
    (hx0 : s.cpu.readReg64 .x0 = BitVec.ofNat 64 pos)
    (hx1 : s.cpu.readReg64 .x1 = BitVec.ofNat 64 token)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (hx20 : s.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff)
    (hx22 : s.cpu.readReg64 (.gpr 22#5) = wBase)
    (hx23 : s.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff)
    (hx26 : s.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride))
    (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hcont : ∀ outcome s' tr',
      let x0 := packEmbedDecode spec.embedTable spec.hiddenSize token
      let (cos, sin) := packRoPEDecode spec.cosTable spec.sinTable pos spec.headDim
      let mask := fillDecodeMask pos spec.ctxLen spec.maskFP16
      runDecodeChunksAux spec srv.execCounts cos sin mask pos 0 x0 kCache vCache 0 = some outcome →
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
         accelExecCount tr' = accelExecCount tr + execsFin ∧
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
         accelExecCount tr' = accelExecCount tr + execsFin) →
      VaneServerStepReachesTrace .h17 done s' tr') :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hCode := hmem.codeLoaded
  have hHidPos := specValid_hiddenPos P.specValid
  have hHDimPos := specValid_headDimPos P.specValid
  have hHDimEven := specValid_headDimEven P.specValid
  have hCtxGe2 := specValid_ctxGe2 P.specValid
  have hCtxLt32 := specValid_ctxLt P.specValid
  have hEmbSz := specValid_embedSize P.specValid
  have hCosSz := specValid_cosSize P.specValid
  have hSinSz := specValid_sinSize P.specValid
  have hEmbAt := P.L.embed_at
  have hCosAt := P.L.cos_at
  have hSinAt := P.L.sin_at
  have hBunLe : srv.bundleBytes.size ≤ MAX_LLM_BUNDLE_BYTES := P.L.bundleSize_le
  have hMaxBunV : MAX_LLM_BUNDLE_BYTES = 4 * 1024 * 1024 * 1024 := rfl
  have hPosPoisV : POS_POISONED.toNat = 2 ^ 32 - 1 := rfl
  have hEmbFit : P.L.bundle.embedRelOff + spec.embedTable.size ≤ srv.bundleBytes.size := by
    have := hEmbAt.1; simp [baBytes_length] at this; exact this
  have hCosFit : P.L.bundle.cosRelOff + spec.cosTable.size ≤ srv.bundleBytes.size := by
    have := hCosAt.1; simp [baBytes_length] at this; exact this
  have hSinFit : P.L.bundle.sinRelOff + spec.sinTable.size ≤ srv.bundleBytes.size := by
    have := hSinAt.1; simp [baBytes_length] at this; exact this
  have hXDecEq : P.L.bundle.bss.xDecBytes = 64 * spec.hiddenSize := by
    rw [P.hBssFields.2.2.2.2.2.1]; unfold llmSurfSpan llmSurfPlane llmSurfRow
    have : alignUp64 2 = 64 := rfl
    rw [show 2 * 1 = 2 by rfl, this]; omega
  have hRopeDecEq : P.L.bundle.bss.ropeDecBytes = 64 * (spec.headDim / 2) := by
    rw [P.hBssFields.2.2.2.2.2.2.2.1]; unfold llmSurfSpan llmSurfPlane llmSurfRow
    have : alignUp64 2 = 64 := rfl
    rw [show 2 * 1 = 2 by rfl, this]; omega
  have hMaskDecMod8 : P.L.bundle.bss.maskDecBytes % 8 = 0 := by
    rw [P.hBssFields.2.2.2.2.2.2.2.2.2.1]; have := llmSurfSpan_mod64 1 1 spec.ctxLen; omega
  have h2CtxLeMask : 2 * spec.ctxLen ≤ P.L.bundle.bss.maskDecBytes := by
    rw [P.hBssFields.2.2.2.2.2.2.2.2.2.1]; unfold llmSurfSpan llmSurfPlane llmSurfRow
    rw [Nat.one_mul, Nat.one_mul]; exact alignUp64_ge _
  have hTokRowFit : token * (2 * spec.hiddenSize) + 2 * spec.hiddenSize ≤ spec.embedTable.size := by
    have h1 : (token + 1) * (2 * spec.hiddenSize) ≤ spec.vocabSize * (2 * spec.hiddenSize) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    rw [hEmbSz, Nat.mul_assoc, Nat.mul_comm spec.hiddenSize 2]; exact h1
  have hPosRopeFit : 2 * (pos * (spec.headDim / 2)) + 2 * (spec.headDim / 2) ≤ spec.cosTable.size := by
    have h1 : (pos + 1) * (spec.headDim / 2) ≤ spec.ctxLen * (spec.headDim / 2) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    rw [hCosSz]; omega
  -- Steps 1056..1059: `mov x27, x30; mov x18, x0; mov x0, x1; bl fn_pack_embed_decode`
  have hCfg29 := llmCfg_bss_at hmem 29 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg44 := llmCfg_at hmem 44 (by decide) (by rw [P.L.cfg_fields_eq, hXDecEq]; rfl)
  have hCfg21 := llmCfg_at hmem 21 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg26 := llmCfg_at hmem 26 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  refine ls_movReg 1056 (.gpr 27#5) (.gpr 30#5) retPc hrun hpc hCode hlr ?_
  refine ls_movReg 1057 (.gpr 18#5) .x0 (BitVec.ofNat 64 pos) (by simp [hrun]) rfl hCode
    (by simp [readReg64_writeReg64_gpr, hx0]) ?_
  refine ls_movReg 1058 .x0 .x1 (BitVec.ofNat 64 token) (by simp [hrun]) rfl hCode
    (by simp [readReg64_writeReg64_gpr, hx1]) ?_
  refine ls_bl 1059 756 0xfffffffffffffb44#64 (by simp [hrun]) rfl hCode ?_
  refine fn_pack_embed_decode_spec
    (cfgPtr := BitVec.ofNat 64 LLM_CFG_VADDR) (weightsBase := wBase)
    (xBufAAddr := llmBssAddr P.L P.L.bundle.bss.xBufAOff) (retPc := pcAt 1060)
    (tokenId := token) (hiddenSize := spec.hiddenSize) (embedRelOff := P.L.bundle.embedRelOff)
    (by have := P.L.bssBounds.xDec_le_xBuf; omega) (by omega)
    (fun i hi k hk j hj => by
      rw [llmBssAddr_add]
      exact (llmBss_addr_ne_weights hwt (by have := P.L.bssBounds.xDec_le_xBuf; omega) (by omega)).symm)
    (by simp [hrun]) rfl hCode
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, hx19])
    (by simp [readReg64_writeReg64_gpr, hx22])
    (by simp [readReg64_writeReg64_gpr])
    hCfg29 hCfg44 hCfg21 hCfg26
    (hwt.canRead (by omega))
    (llmBss_canWrite hmem (by have := P.L.bssBounds.xDec_le_xBuf; omega)) ?_
  intro s1 h1r h1pc hf1 hEmbVals1 hEmbPad1 hOut1 hos1 hdev1 h1reg
  have h1mem := llmMemOk_of_frame hmem hf1
  have h1code := h1mem.codeLoaded
  have h1wt := weightsMappedOk_of_frame hwt hf1
  have h1_reg_eq : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 27#5 →
      s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 hr27 => by
    rw [h1reg r (by omega) hr2]
    have hne0 : r ≠ 0#5 := by intro h; subst h; simp at hr1
    have hne18 : r ≠ 18#5 := by intro h; subst h; simp at hr1
    have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
    have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
    simp [readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hne30,
      beq_false_of_ne hne0, beq_false_of_ne hne18, beq_false_of_ne hr27]
  have h1_x18 : s1.cpu.readReg64 (.gpr 18#5) = BitVec.ofNat 64 pos := by
    rw [h1reg 18#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr]
  have h1_x27 : s1.cpu.readReg64 (.gpr 27#5) = retPc := by
    rw [h1reg 27#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr]
  have hX0Mem1 : s1.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.xBufAOff) P.L.bundle.bss.xDecBytes =
      surfaceToBytes (packEmbedDecode spec.embedTable spec.hiddenSize token) :=
    packEmbedDecode_mem_eq P hTokLt hwt
      (by intro d hd; simpa [BitVec.add_assoc, bv64_add_ofNat] using hEmbVals1 d hd)
      (by intro d hd b hb1 hb2; exact hEmbPad1 d hd b hb1 hb2)
  -- Steps 1060..1061: `mov x0, x18; bl fn_pack_rope_decode`
  have hCfg31 := llmCfg_bss_at h1mem 31 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg32 := llmCfg_bss_at h1mem 32 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg54 := llmCfg_at h1mem 54 (by decide) (by rw [P.L.cfg_fields_eq, hRopeDecEq]; rfl)
  have hCfg24 := llmCfg_at h1mem 24 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg27 := llmCfg_at h1mem 27 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg28 := llmCfg_at h1mem 28 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  refine ls_movReg 1060 .x0 (.gpr 18#5) (BitVec.ofNat 64 pos) h1r h1pc h1code h1_x18 ?_
  refine ls_bl 1061 809 0xfffffffffffffc10#64 (by simp [h1r]) rfl h1code ?_
  refine fn_pack_rope_decode_spec
    (cfgPtr := BitVec.ofNat 64 LLM_CFG_VADDR) (weightsBase := wBase)
    (cosScratch := llmBssAddr P.L P.L.bundle.bss.cosScratchOff)
    (sinScratch := llmBssAddr P.L P.L.bundle.bss.sinScratchOff)
    (retPc := pcAt 1062) (pos := pos) (halfHeadDim := spec.headDim / 2)
    (cosRelOff := P.L.bundle.cosRelOff) (sinRelOff := P.L.bundle.sinRelOff)
    (by have := P.L.bssBounds.ropeDec_le_ropeBuf; omega) (by omega)
    (fun i hi j hj => by
      rw [llmBssAddr_add, llmBssAddr_add]
      have := P.L.bssBounds.ropeDec_le_ropeBuf
      exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
    (fun i hi k hk j hj => by
      have := P.L.bssBounds.ropeDec_le_ropeBuf
      have hSinPosFit : 2 * (pos * (spec.headDim / 2)) + 2 * (spec.headDim / 2) ≤ spec.sinTable.size := by
        rw [hSinSz, ← hCosSz]; exact hPosRopeFit
      rw [llmBssAddr_add, llmBssAddr_add, bv64_add_ofNat_eq, bv64_add_ofNat_eq]
      exact ⟨(llmBss_addr_ne_weights h1wt (by omega) (by omega)).symm,
             (llmBss_addr_ne_weights h1wt (by omega) (by omega)).symm,
             (llmBss_addr_ne_weights h1wt (by omega) (by omega)).symm,
             (llmBss_addr_ne_weights h1wt (by omega) (by omega)).symm⟩)
    (by simp [h1r]) rfl h1code
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, h1_reg_eq 19#5 (by decide) (by decide) (by decide), hx19])
    (by simp [readReg64_writeReg64_gpr, h1_reg_eq 22#5 (by decide) (by decide) (by decide), hx22])
    (by simp [readReg64_writeReg64_gpr])
    hCfg31 hCfg32 hCfg54 hCfg24 hCfg27 hCfg28
    (by rw [bv64_add_ofNat_eq]; exact h1wt.canRead (by omega))
    (by rw [bv64_add_ofNat_eq]; exact h1wt.canRead (by rw [hSinSz, ← hCosSz] at hSinFit; omega))
    (llmBss_canWrite h1mem (by have := P.L.bssBounds.ropeDec_le_ropeBuf; omega))
    (llmBss_canWrite h1mem (by have := P.L.bssBounds.ropeDec_le_ropeBuf; omega)) ?_
  intro s2 h2r h2pc hf2 hRopeVals2 hRopePad2 hOut2 hos2 hdev2 h2reg
  have h2mem := llmMemOk_of_frame h1mem hf2
  have h2code := h2mem.codeLoaded
  have h2wt := weightsMappedOk_of_frame h1wt hf2
  have h2_reg_eq : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 27#5 →
      s2.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 hr27 => by
    rw [h2reg r (by omega) hr2]
    have hne0 : r ≠ 0#5 := by intro h; subst h; simp at hr1
    have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
    have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
    simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31,
      beq_false_of_ne hne30, beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte]
    exact h1_reg_eq r hr1 hr2 hr27
  have h2_x18 : s2.cpu.readReg64 (.gpr 18#5) = BitVec.ofNat 64 pos := by
    rw [h2reg 18#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, h1_x18]
  have h2_x27 : s2.cpu.readReg64 (.gpr 27#5) = retPc := by
    rw [h2reg 27#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, h1_x27]
  have hRopeMem2 := packRoPEDecode_mem_eq P hPosLt h1wt
    (fun j hj => hRopeVals2 j hj)
    (fun j hj b hb1 hb2 => hRopePad2 j hj b hb1 hb2)
  -- Steps 1062..1063: `mov x0, x18; bl fn_fill_decode_mask`
  have hCfg33 := llmCfg_bss_at h2mem 33 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg56 := llmCfg_at h2mem 56 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg18 := llmCfg_at h2mem 18 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg25 : FrozenRead64 s2.cpu.mem (BitVec.ofNat 64 LLM_CFG_VADDR + 0xc8#64)
      (spec.maskFP16.toBitVec.zeroExtend 64) := by
    have h := llmCfg_at h2mem 25 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    have hEq : BitVec.ofNat 64 spec.maskFP16.toNat = spec.maskFP16.toBitVec.zeroExtend 64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
    rwa [hEq] at h
  refine ls_movReg 1062 .x0 (.gpr 18#5) (BitVec.ofNat 64 pos) h2r h2pc h2code h2_x18 ?_
  refine ls_bl 1063 884 0xfffffffffffffd34#64 (by simp [h2r]) rfl h2code ?_
  refine fn_fill_decode_mask_spec
    (cfgPtr := BitVec.ofNat 64 LLM_CFG_VADDR)
    (maskAddr := llmBssAddr P.L P.L.bundle.bss.maskScratchOff) (retPc := pcAt 1064)
    (pos := pos) (ctxLen := spec.ctxLen) (maskDecBytes := P.L.bundle.bss.maskDecBytes)
    (maskFP16 := spec.maskFP16)
    (by omega) hMaskDecMod8 h2CtxLeMask
    (by have := P.L.bssBounds.maskDec_le_maskBuf; omega) (by omega)
    (by simp [h2r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, h2_reg_eq 19#5 (by decide) (by decide) (by decide), hx19])
    (by simp [readReg64_writeReg64_gpr])
    hCfg33 hCfg56 hCfg18 hCfg25
    (llmBss_canWrite h2mem (by have := P.L.bssBounds.maskDec_le_maskBuf; omega)) ?_
  intro s3 h3r h3pc hf3 hMaskVals3 hMaskPad3 hOut3 hos3 hdev3 h3reg
  have h3mem := llmMemOk_of_frame h2mem hf3
  have h3code := h3mem.codeLoaded
  have h3wt := weightsMappedOk_of_frame h2wt hf3
  have h3_reg_eq : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 27#5 →
      s3.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 hr27 => by
    rw [h3reg r (by omega) hr2]
    have hne0 : r ≠ 0#5 := by intro h; subst h; simp at hr1
    have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
    have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
    simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31,
      beq_false_of_ne hne30, beq_false_of_ne hne0, Bool.false_eq_true, ↓reduceIte]
    exact h2_reg_eq r hr1 hr2 hr27
  have h3_x18 : s3.cpu.readReg64 (.gpr 18#5) = BitVec.ofNat 64 pos := by
    rw [h3reg 18#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, h2_x18]
  have h3_x27 : s3.cpu.readReg64 (.gpr 27#5) = retPc := by
    rw [h3reg 27#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, h2_x27]
  -- Steps 1064..1065: `mov x16, #0; ldr x17, [x19, #0x188]`
  have hCfg49 := llmCfg_rodata_at h3mem 49 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  refine ls_movz 1064 (.gpr 16#5) 0#16 0 0#64 h3r h3pc h3code ?_
  refine ls_ldr64 1065 (.gpr 17#5) (.gpr 19#5) 0x188#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x188#64)
    (llmRodataAddr P.L.decTableOff) (by simp [h3r]) rfl h3code
    (by simp [readReg64_writeReg64_gpr, h3_reg_eq 19#5 (by decide) (by decide) (by decide), hx19])
    hCfg49.1 hCfg49.2.1 ?_
  apply srv_with_state; intro s4 hs4
  have h4_mem : s4.cpu.mem = s3.cpu.mem := by rw [hs4]; rfl
  have h4_os : s4.cpu.os = s.cpu.os := by rw [hs4]; exact hos3.trans (hos2.trans hos1)
  have h4_dev : s4.dev = s.dev := by rw [hs4]; exact hdev3.trans (hdev2.trans hdev1)
  have h4_reg_hi : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 27#5 →
      s4.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 hr27 => by
    rw [hs4]
    have hne16 : r ≠ 16#5 := by intro h; subst h; simp at hr1
    have hne17 : r ≠ 17#5 := by intro h; subst h; simp at hr1
    have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
    simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31,
      beq_false_of_ne hne17, beq_false_of_ne hne16, Bool.false_eq_true, ↓reduceIte]
    exact h3_reg_eq r hr1 hr2 hr27
  -- Unchanged outside `[xBufAOff, kvBaseOff)` from `s` to `s3`
  have h3_unch : ∀ a,
      (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
      s3.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a haScr =>
    (hOut3 a fun j hj => by
      rw [llmBssAddr_add]; have := P.L.bssBounds.maskDec_le_maskBuf
      exact haScr (P.L.bundle.bss.maskScratchOff + j) (by omega) (by omega)).trans <|
    (hOut2 a
      (fun j hj => by
        rw [llmBssAddr_add]; have := P.L.bssBounds.ropeDec_le_ropeBuf
        exact haScr (P.L.bundle.bss.cosScratchOff + j) (by omega) (by omega))
      (fun j hj => by
        rw [llmBssAddr_add]; have := P.L.bssBounds.ropeDec_le_ropeBuf
        exact haScr (P.L.bundle.bss.sinScratchOff + j) (by omega) (by omega))).trans <|
    hOut1 a fun j hj => by
      rw [llmBssAddr_add]; have := P.L.bssBounds.xDec_le_xBuf
      exact haScr (P.L.bundle.bss.xBufAOff + j) (by omega) (by omega)
  have h4_x0Mem : s4.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.xBufAOff) P.L.bundle.bss.xDecBytes =
      surfaceToBytes (packEmbedDecode spec.embedTable spec.hiddenSize token) := by
    rw [h4_mem, ← hX0Mem1]
    apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
    intro k hk1 _; have hk : k < P.L.bundle.bss.xDecBytes := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
    have hxB := P.L.bssBounds.xDec_le_xBuf
    have hrB := P.L.bssBounds.ropeDec_le_ropeBuf
    have hmB := P.L.bssBounds.maskDec_le_maskBuf
    exact (hOut3 _ fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).trans <|
      hOut2 _ (fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
              (fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
  have h4_cosMem : s4.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.cosScratchOff) P.L.bundle.bss.ropeDecBytes =
      surfaceToBytes (packRoPETableDecode spec.cosTable pos spec.headDim) := by
    have hCosM2 : s2.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.cosScratchOff) P.L.bundle.bss.ropeDecBytes =
        surfaceToBytes (packRoPETableDecode spec.cosTable pos spec.headDim) := hRopeMem2.1
    rw [h4_mem, ← hCosM2]
    apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
    intro k hk1 _; have hk : k < P.L.bundle.bss.ropeDecBytes := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
    have hrB := P.L.bssBounds.ropeDec_le_ropeBuf; have hmB := P.L.bssBounds.maskDec_le_maskBuf
    exact hOut3 _ fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
  have h4_sinMem : s4.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.sinScratchOff) P.L.bundle.bss.ropeDecBytes =
      surfaceToBytes (packRoPETableDecode spec.sinTable pos spec.headDim) := by
    have hSinM2 : s2.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.sinScratchOff) P.L.bundle.bss.ropeDecBytes =
        surfaceToBytes (packRoPETableDecode spec.sinTable pos spec.headDim) := hRopeMem2.2
    rw [h4_mem, ← hSinM2]
    apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
    intro k hk1 _; have hk : k < P.L.bundle.bss.ropeDecBytes := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
    have hrB := P.L.bssBounds.ropeDec_le_ropeBuf; have hmB := P.L.bssBounds.maskDec_le_maskBuf
    exact hOut3 _ fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
  have h4_maskMem : s4.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.maskScratchOff) P.L.bundle.bss.maskDecBytes =
      surfaceToBytes (fillDecodeMask pos spec.ctxLen spec.maskFP16) := by
    rw [h4_mem]
    exact fillDecodeMask_mem_eq P hMaskVals3 hMaskPad3
  have h4_slotFds : ∀ j < P.L.bundle.numProgs,
      s4.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) = BitVec.ofNat 64 (5 + j) := by
    intro j hj; rw [h4_mem, ← hSlotFds j hj]
    refine read64_eq_of_read8 fun k hk => ?_
    rw [llmBssAddr_add]
    exact h3_unch _ fun off ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
  have h4_kMem : ∀ l (hl : l < spec.numLayers),
      s4.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
        surfaceToBytes (kCache[l]'(hkSz.symm ▸ hl)) := by
    intro l hl; rw [h4_mem, ← hkMem l hl]
    apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
    intro k hk1 _; have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
    have hIn := P.L.bssBounds.kvLayerSurface_in_slot slotIdx l hl false
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hIn
    have hFit := llmBss_kvSlot_fit P.L hs
    exact h3_unch _ fun off ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
  have h4_vMem : ∀ l (hl : l < spec.numLayers),
      s4.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
        surfaceToBytes (vCache[l]'(hvSz.symm ▸ hl)) := by
    intro l hl; rw [h4_mem, ← hvMem l hl]
    apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
    intro k hk1 _; have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
    have hIn := P.L.bssBounds.kvLayerSurface_in_slot slotIdx l hl true
    simp only [↓reduceIte] at hIn
    have hFit := llmBss_kvSlot_fit P.L hs
    exact h3_unch _ fun off ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
  -- Run `dec_core_chunk_loop_run` from `ci = 0`
  refine dec_core_chunk_loop_run (P := P) (ctx := ctx) (wBase := wBase) (slotIdx := slotIdx) (pos := pos)
    (cos := packRoPETableDecode spec.cosTable pos spec.headDim)
    (sin := packRoPETableDecode spec.sinTable pos spec.headDim)
    (mask := fillDecodeMask pos spec.ctxLen spec.maskFP16)
    hs hPosLt ⟨_, by unfold packRoPETableDecode; rfl⟩ ⟨_, by unfold packRoPETableDecode; rfl⟩ ⟨_, by unfold fillDecodeMask; rfl⟩
    (surfaceClean_packRoPETable (specValid_cosClean P.specValid) pos spec.headDim)
    (surfaceClean_packRoPETable (specValid_sinClean P.specValid) pos spec.headDim)
    (surfaceClean_fillDecodeMask (specValid_maskClean P.specValid).1)
    spec.decodeChunks.size (ci := 0)
    (xCur := packEmbedDecode spec.embedTable spec.hiddenSize token)
    (kCache := kCache) (vCache := vCache)
    (s := s4) (tr := tr) (retPc := retPc) (execsAcc := 0)
    (Nat.zero_le _) (Nat.sub_zero _) ⟨_, by unfold packEmbedDecode; rfl⟩
    (surfaceClean_packEmbedDecode P.specValid token)
    hkSz hvSz hkDims hvDims hkClean hvClean
    (by rw [hs4]; simp [h3r]) (by rw [hs4]; rfl) (h4_mem ▸ h3mem) (h4_mem ▸ h3wt)
    (by rw [h4_os]; exact hAneOpen) h4_slotFds (by rw [h4_dev]; exact hAneSlots)
    (by simpa using h4_x0Mem) h4_cosMem h4_sinMem h4_maskMem h4_kMem h4_vMem
    (by rw [hs4]; simp [readReg64_writeReg64_gpr])
    (by rw [hs4]; simp [readReg64_writeReg64_gpr])
    (by rw [hs4]; simp [readReg64_writeReg64_gpr, h3_x18])
    (by rw [h4_reg_hi 19#5 (by decide) (by decide) (by decide), hx19])
    (by rw [h4_reg_hi 20#5 (by decide) (by decide) (by decide), hx20])
    (by rw [h4_reg_hi 22#5 (by decide) (by decide) (by decide), hx22])
    (by rw [h4_reg_hi 23#5 (by decide) (by decide) (by decide), hx23])
    (by rw [h4_reg_hi 26#5 (by decide) (by decide) (by decide), hx26])
    (by rw [hs4]; simp [readReg64_writeReg64_gpr, h3_x27]) ?_
  intro outcome s' tr' hRun hrun' hpc' hf' hUnch' hos' hdev' hOp' hLd' hCl' hreg' hOut'
  refine hcont outcome s' tr' hRun hrun' hpc' (hf1.trans (hf2.trans (hf3.trans (h4_mem ▸ hf'))))
    (fun a haLA haScr haKv => by rw [hUnch' a haLA haScr haKv, h4_mem, h3_unch a haScr])
    (hos'.trans h4_os) (hdev'.trans h4_dev) hOp' hLd' hCl'
    (fun r hr1 hr2 hr27 => (hreg' r hr1 hr2 hr27).trans (h4_reg_hi r hr1 hr2 hr27)) ?_
  cases outcome with
  | ok xOut kFin vFin execsFin =>
    rcases hOut' with ⟨hx0', hEx', h1, h2, h3, h4, h5, h6⟩
    exact ⟨hx0', by omega, h1, h2, h3, h4, h5, h6⟩
  | nanFault stage off execsFin =>
    rcases hOut' with ⟨hx0', hx1', hx2', hEx'⟩
    exact ⟨hx0', hx1', hx2', by omega⟩

/-- Exact specification of `fn_decode_one_core` (`pcAt 1056..1102`) for a full `LlmSlotMatchesMem`. -/
theorem fn_decode_one_core_spec {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {wBase : BitVec 64} {slotIdx pos token : Nat}
    {slot : LlmKvSlotState}
    {s : VaneState} {tr : List VaneEffect} {retPc : BitVec 64}
    (hs : slotIdx < spec.maxSlots)
    (hPosLt : pos < spec.ctxLen)
    (hTokLt : token < spec.vocabSize)
    (hSlot : LlmSlotMatchesMem P.L s.cpu.mem slotIdx slot)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 1056)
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
    (hx0 : s.cpu.readReg64 .x0 = BitVec.ofNat 64 pos)
    (hx1 : s.cpu.readReg64 .x1 = BitVec.ofNat 64 token)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (hx20 : s.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff)
    (hx22 : s.cpu.readReg64 (.gpr 22#5) = wBase)
    (hx23 : s.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff)
    (hx26 : s.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride))
    (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hcont : ∀ outcome s' tr',
      let x0 := packEmbedDecode spec.embedTable spec.hiddenSize token
      let (cos, sin) := packRoPEDecode spec.cosTable spec.sinTable pos spec.headDim
      let mask := fillDecodeMask pos spec.ctxLen spec.maskFP16
      runDecodeChunksAux spec srv.execCounts cos sin mask pos 0 x0 slot.kCache slot.vCache 0 = some outcome →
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
         accelExecCount tr' = accelExecCount tr + execsFin ∧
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
         accelExecCount tr' = accelExecCount tr + execsFin) →
      VaneServerStepReachesTrace .h17 done s' tr') :
    VaneServerStepReachesTrace .h17 done s tr :=
  fn_decode_one_core_kv_spec hs hPosLt hTokLt hSlot.kSize hSlot.vSize hSlot.kDims hSlot.vDims
    (fun l hl => hSlot.clean.2.2.1 l (hSlot.kSize.symm ▸ hl))
    (fun l hl => hSlot.clean.2.2.2 l (hSlot.vSize.symm ▸ hl))
    hSlot.kMem hSlot.vMem hrun hpc hmem hwt hAneOpen hSlotFds hAneSlots
    hx0 hx1 hx19 hx20 hx22 hx23 hx26 hlr hcont



end Vane.Proofs.Elf.LlmDecodeCore
