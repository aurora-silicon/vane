module


import all Vane.Proofs.Elf.Llm.StepRules
public import Vane.Proofs.Elf.Llm.Inv
import Vane.Proofs.Elf.Llm.Prefill.Chunk
import Vane.Proofs.Elf.Llm.Host.Pack
import all Vane.Proofs.Elf.Llm.TopK.Props
import Vane.Proofs.Elf.Llm.SurfaceBridge
import Vane.Proofs.Elf.Llm.Decode.CoreHelpers
import Vane.Proofs.Elf.Llm.Host.OpsMask
import Vane.Proofs.Elf.Llm.Host.PackEmbed
import Vane.Proofs.Elf.Llm.SurfaceBridge.Base
import Vane.Proofs.Elf.Llm.SurfaceBridge.Pack

public section

/-!
# Prefill Fast Path and Full Body Specification (`Vane.Proofs.Elf.LlmPrefill`)

The fast prefill path and the full `handle_prefill` body specification:
`prefill_fast_path_192` and `llm_handle_prefill_body_spec`.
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

private theorem zext_u32_64 (x : UInt32) : x.toBitVec.zeroExtend 64 = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  have hxLt : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]

/-- Phase 1 (`pcAt 192..195`): pack token embeddings via `fn_pack_embed_prefill`. -/
private theorem prefill_fast_embed_192 {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s sF : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {slotIdx : Nat} {tokens : List UInt32}
    (hHasPre : (!spec.prefillChunks.isEmpty) = true)
    (hPreCond : 0 < spec.prefillLen ∧ spec.prefillLen < spec.ctxLen)
    (hLenEq : tokens.length = spec.prefillLen)
    (hLenLe : tokens.length ≤ spec.maxPrefillTokens)
    (hToksValid : ∀ i (hi : i < tokens.length), (tokens[i]'hi).toNat < spec.vocabSize)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hReqToks : ∀ i (hi : i < tokens.length),
      s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28 + 4 * i)) = (tokens[i]'hi).toBitVec)
    (hFr : sF.cpu.status = .Running) (hFpc : sF.cpu.pc = pcAt 192)
    (hF_mem : sF.cpu.mem = s.cpu.mem) (hF_os : sF.cpu.os = s.cpu.os) (hF_dev : sF.dev = s.dev)
    (hF_x9 : sF.cpu.readReg64 .x9 = llmBssAddr P.L P.L.bundle.bss.reqBufOff)
    (hF_x12 : sF.cpu.readReg64 .x12 = BitVec.ofNat 64 tokens.length)
    (hF_x26 : sF.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride))
    (hF_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      sF.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hCont : ∀ s1,
      s1.cpu.status = .Running → s1.cpu.pc = pcAt 195 →
      MemFramePreserved s.cpu.mem s1.cpu.mem →
      (∀ a, (∀ j < spec.hiddenSize * llmSurfRow spec.prefillLen,
          a ≠ llmBssAddr P.L P.L.bundle.bss.xBufAOff + BitVec.ofNat 64 j) →
        s1.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s1.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.xBufAOff) P.L.bundle.bss.xPreBytes =
        surfaceToBytes (packEmbedPrefill spec.embedTable spec.hiddenSize tokens.toArray) →
      s1.cpu.os = s.cpu.os → s1.dev = s.dev →
      s1.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride) →
      (∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
        s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s1 tr) :
    VaneServerStepReachesTrace .h17 done sF tr := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hmem := hinv.memOk; have hcode := hmem.codeLoaded; have hwt := hinv.wtMapped
  have hReqGe := P.L.bssBounds.reqBuf_ge_prefill
  have hEmbSz := specValid_embedSize P.specValid
  have hBunLe : srv.bundleBytes.size ≤ MAX_LLM_BUNDLE_BYTES := P.L.bundleSize_le
  have hMaxBunV : MAX_LLM_BUNDLE_BYTES = 4 * 1024 * 1024 * 1024 := rfl
  have hEmbFit : P.L.bundle.embedRelOff + spec.embedTable.size ≤ srv.bundleBytes.size := by
    have := P.L.embed_at.1; simp [baBytes_length] at this; exact this
  have hXPreEq : P.L.bundle.bss.xPreBytes = spec.hiddenSize * llmSurfRow spec.prefillLen := by
    rw [P.hBssFields.2.2.2.2.2.2.1, hHasPre]; unfold llmSurfSpan llmSurfPlane; simp
  have hPreRowMod8 : llmSurfRow spec.prefillLen % 8 = 0 := by
    unfold llmSurfRow; have := alignUp64_mod (2 * spec.prefillLen); omega
  have h2PreLe : 2 * spec.prefillLen ≤ llmSurfRow spec.prefillLen := alignUp64_ge _
  have hXP := P.L.bssBounds.xPre_le_xBuf
  have hHidPos := specValid_hiddenPos P.specValid
  have hPreRowLt : llmSurfRow spec.prefillLen < 2 ^ 64 := by
    have h1 : llmSurfRow spec.prefillLen ≤ spec.hiddenSize * llmSurfRow spec.prefillLen :=
      Nat.le_mul_of_pos_left _ hHidPos
    omega
  have hCfg29 := llmCfg_bss_at (hF_mem ▸ hmem) 29 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg45 := llmCfg_at (hF_mem ▸ hmem) 45 (by decide) (by rw [P.L.cfg_fields_eq, hXPreEq]; rfl)
  have hCfg21 := llmCfg_at (hF_mem ▸ hmem) 21 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg26 := llmCfg_at (hF_mem ▸ hmem) 26 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg58 := llmCfg_at (hF_mem ▸ hmem) 58 (by decide) (by rw [P.L.cfg_fields_eq, hHasPre]; rfl)
  refine ls_addImm 192 .x0 .x9 0x1c#12 false (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28))
    hFr hFpc (hF_mem ▸ hcode)
    (by simp [hF_x9, show BitVec.zeroExtend 64 0x1c#12 = BitVec.ofNat 64 28 from rfl, llmBssAddr_add]) ?_
  refine ls_movReg 193 .x1 .x12 (BitVec.ofNat 64 spec.prefillLen) (by simp [hFr]) rfl (hF_mem ▸ hcode)
    (by simp [readReg64_writeReg64_gpr, hF_x12, hLenEq]) ?_
  refine ls_bl 194 777 0x91c#64 (by simp [hFr]) rfl (hF_mem ▸ hcode) ?_
  apply srv_with_state; intro s0b hs0b
  have h0b_mem : s0b.cpu.mem = s.cpu.mem := by rw [hs0b]; exact hF_mem
  have h0b_os : s0b.cpu.os = s.cpu.os := by rw [hs0b]; exact hF_os
  have h0b_dev : s0b.dev = s.dev := by rw [hs0b]; exact hF_dev
  have hTokRowFit : ∀ t (ht : t < spec.prefillLen),
      (tokens[t]'(hLenEq.symm ▸ ht)).toNat * (2 * spec.hiddenSize) + 2 * spec.hiddenSize ≤ spec.embedTable.size := fun t ht => by
    have hlt := hToksValid t (hLenEq.symm ▸ ht)
    have h1 : ((tokens[t]'(hLenEq.symm ▸ ht)).toNat + 1) * (2 * spec.hiddenSize) ≤ spec.vocabSize * (2 * spec.hiddenSize) :=
      Nat.mul_le_mul_right _ hlt
    rw [Nat.add_mul, Nat.one_mul] at h1
    rw [hEmbSz, Nat.mul_assoc, Nat.mul_comm spec.hiddenSize 2]; exact h1
  have hTokRdA : ∀ t (ht : t < spec.prefillLen),
      (s0b.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28) + BitVec.ofNat 64 (4 * t))).toNat =
        (tokens[t]'(hLenEq.symm ▸ ht)).toNat := fun t ht => by
    rw [h0b_mem, llmBssAddr_add, hReqToks t (hLenEq.symm ▸ ht)]; rfl
  refine fn_pack_embed_prefill_spec
    (cfgPtr := BitVec.ofNat 64 LLM_CFG_VADDR) (weightsBase := wBase)
    (tokensPtr := llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28))
    (xBufAAddr := llmBssAddr P.L P.L.bundle.bss.xBufAOff)
    (retPc := pcAt 195) (prefillLen := spec.prefillLen) (hiddenSize := spec.hiddenSize)
    (embedRelOff := P.L.bundle.embedRelOff) (rowBytes := llmSurfRow spec.prefillLen)
    (by rw [Nat.mul_mod, hPreRowMod8]; simp) h2PreLe hPreRowLt (by omega) (by omega)
    (fun t ht => by have := hTokRowFit t ht; rw [hTokRdA t ht]; omega)
    (fun t ht b hb j hj => by
      rw [llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
    (fun t ht d hd k hk j hj => by
      have := hTokRowFit t ht; have hRd := hTokRdA t ht
      rw [llmBssAddr_add] at hRd; rw [llmBssAddr_add, llmBssAddr_add, bv64_add_ofNat_eq]
      change wBase + BitVec.ofNat 64 (P.L.bundle.embedRelOff + ((s0b.cpu.mem.read32 _).toNat * (2 * spec.hiddenSize) + (2 * d + k))) ≠
        llmBssAddr P.L (P.L.bundle.bss.xBufAOff + j)
      rw [hRd]; exact (llmBss_addr_ne_weights (h0b_mem ▸ hwt) (by omega) (by omega)).symm)
    (by rw [hs0b]; simp [hFr]) (by rw [hs0b]; rfl) (h0b_mem ▸ hcode)
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr]) (by rw [hs0b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr, hF_regs 19#5 (Or.inl rfl), hinv.x19_eq])
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr, hF_regs 22#5 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hinv.x22_eq])
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr])
    (by rw [h0b_mem, ← hF_mem]; exact hCfg29) (by rw [h0b_mem, ← hF_mem]; exact hCfg45)
    (by rw [h0b_mem, ← hF_mem]; exact hCfg21) (by rw [h0b_mem, ← hF_mem]; exact hCfg26)
    (by rw [h0b_mem, ← hF_mem]; exact hCfg58)
    (fun t ht => by rw [h0b_mem, llmBssAddr_add]; exact llmBss_canRead hmem (by omega))
    (fun t ht => by
      have := hTokRowFit t ht; rw [bv64_add_ofNat_eq]
      change s0b.cpu.mem.canRead (wBase + BitVec.ofNat 64 (P.L.bundle.embedRelOff + (s0b.cpu.mem.read32 _).toNat * (2 * spec.hiddenSize))) (2 * spec.hiddenSize) = true
      rw [hTokRdA t ht, h0b_mem]; exact hwt.canRead (by omega))
    (by rw [h0b_mem]; exact llmBss_canWrite hmem (by omega)) ?_
  intro s1 h1r h1pc hf1' hEmbVals1 hEmbPad1 hOut1' h1os' h1dev' h1reg
  have hX0Mem1 : s1.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.xBufAOff) P.L.bundle.bss.xPreBytes =
      surfaceToBytes (packEmbedPrefill spec.embedTable spec.hiddenSize tokens.toArray) := by
    refine packEmbedPrefill_mem_eq P hHasPre hLenEq hToksValid hwt (fun t ht d hd => ?_) hEmbPad1
    have h1 := hEmbVals1 t ht d hd; have hRd := hTokRdA t ht
    rw [h1, bv64_add_ofNat_eq]
    change s0b.cpu.mem.read16 (wBase + BitVec.ofNat 64 (P.L.bundle.embedRelOff + ((s0b.cpu.mem.read32 _).toNat * (2 * spec.hiddenSize) + 2 * d))) = _
    rw [hRd, h0b_mem, ← Nat.add_assoc]
  refine hCont s1 h1r h1pc (h0b_mem ▸ hf1')
    (fun a ha => (hOut1' a ha).trans (by rw [h0b_mem])) hX0Mem1
    (h1os'.trans h0b_os) (h1dev'.trans h0b_dev)
    (by rw [h1reg 26#5 (by decide) (by decide), hs0b]; simp [readReg64_writeReg64_gpr, hF_x26]) ?_
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [h1reg _ (by decide) (by decide), hs0b]; simp [readReg64_writeReg64_gpr]; exact hF_regs _ (by simp)

/-- Phase 2 (`pcAt 195..199`): pack RoPE cos/sin via `fn_pack_rope_prefill`. -/
private theorem prefill_fast_rope_195 {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s s1 : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {slotIdx : Nat} {pos : UInt32} {tokens : List UInt32}
    (hHasPre : (!spec.prefillChunks.isEmpty) = true)
    (hPreCond : 0 < spec.prefillLen ∧ spec.prefillLen < spec.ctxLen)
    (hLenEq : tokens.length = spec.prefillLen)
    (hPosFit : pos.toNat + tokens.length ≤ spec.ctxLen)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hReqPos : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) = pos.toBitVec)
    (hReqCnt : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 24)) = BitVec.ofNat 32 tokens.length)
    (h1r : s1.cpu.status = .Running) (h1pc : s1.cpu.pc = pcAt 195)
    (hf1 : MemFramePreserved s.cpu.mem s1.cpu.mem)
    (hOut1 : ∀ a, (∀ j < spec.hiddenSize * llmSurfRow spec.prefillLen,
        a ≠ llmBssAddr P.L P.L.bundle.bss.xBufAOff + BitVec.ofNat 64 j) →
      s1.cpu.mem.read8 a = s.cpu.mem.read8 a)
    (h1os : s1.cpu.os = s.cpu.os) (h1dev : s1.dev = s.dev)
    (h1_x26 : s1.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride))
    (h1_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hCont : ∀ s2,
      s2.cpu.status = .Running → s2.cpu.pc = pcAt 199 →
      MemFramePreserved s1.cpu.mem s2.cpu.mem →
      (∀ a,
        (∀ j < (spec.headDim / 2) * llmSurfRow spec.prefillLen, a ≠ llmBssAddr P.L P.L.bundle.bss.cosScratchOff + BitVec.ofNat 64 j) →
        (∀ j < (spec.headDim / 2) * llmSurfRow spec.prefillLen, a ≠ llmBssAddr P.L P.L.bundle.bss.sinScratchOff + BitVec.ofNat 64 j) →
        s2.cpu.mem.read8 a = s1.cpu.mem.read8 a) →
      (s2.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.cosScratchOff) P.L.bundle.bss.ropePreBytes =
          surfaceToBytes (packRoPEPrefill spec.cosTable spec.sinTable pos.toNat spec.prefillLen spec.headDim).1 ∧
       s2.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.sinScratchOff) P.L.bundle.bss.ropePreBytes =
          surfaceToBytes (packRoPEPrefill spec.cosTable spec.sinTable pos.toNat spec.prefillLen spec.headDim).2) →
      s2.cpu.os = s.cpu.os → s2.dev = s.dev →
      s2.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride) →
      (∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
        s2.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s2 tr) :
    VaneServerStepReachesTrace .h17 done s1 tr := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hReqGe := P.L.bssBounds.reqBuf_ge_prefill
  have hCtxLt := specValid_ctxLt P.specValid
  have hPP : POS_POISONED.toNat = 2 ^ 32 - 1 := rfl
  have hCosSz := specValid_cosSize P.specValid
  have hSinSz := specValid_sinSize P.specValid
  have hBunLe : srv.bundleBytes.size ≤ MAX_LLM_BUNDLE_BYTES := P.L.bundleSize_le
  have hMaxBunV : MAX_LLM_BUNDLE_BYTES = 4 * 1024 * 1024 * 1024 := rfl
  have hCosFit : P.L.bundle.cosRelOff + spec.cosTable.size ≤ srv.bundleBytes.size := by
    have := P.L.cos_at.1; simp [baBytes_length] at this; exact this
  have hSinFit : P.L.bundle.sinRelOff + spec.sinTable.size ≤ srv.bundleBytes.size := by
    have := P.L.sin_at.1; simp [baBytes_length] at this; exact this
  have hXPreEq : P.L.bundle.bss.xPreBytes = spec.hiddenSize * llmSurfRow spec.prefillLen := by
    rw [P.hBssFields.2.2.2.2.2.2.1, hHasPre]; unfold llmSurfSpan llmSurfPlane; simp
  have hRopePreEq : P.L.bundle.bss.ropePreBytes = (spec.headDim / 2) * llmSurfRow spec.prefillLen := by
    rw [P.hBssFields.2.2.2.2.2.2.2.2.1, hHasPre]; unfold llmSurfSpan llmSurfPlane; simp
  have hPreRowMod8 : llmSurfRow spec.prefillLen % 8 = 0 := by
    unfold llmSurfRow; have := alignUp64_mod (2 * spec.prefillLen); omega
  have h2PreLe : 2 * spec.prefillLen ≤ llmSurfRow spec.prefillLen := alignUp64_ge _
  have hXP := P.L.bssBounds.xPre_le_xBuf; have hRP := P.L.bssBounds.ropePre_le_ropeBuf
  have hHidPos := specValid_hiddenPos P.specValid
  have hHhdPos : 0 < spec.headDim / 2 := by
    have := specValid_headDimPos P.specValid; have := specValid_headDimEven P.specValid; omega
  have hPreRowLt : llmSurfRow spec.prefillLen < 2 ^ 64 := by
    have h1 : llmSurfRow spec.prefillLen ≤ spec.hiddenSize * llmSurfRow spec.prefillLen :=
      Nat.le_mul_of_pos_left _ hHidPos
    omega
  have hCntZE : (BitVec.ofNat 32 tokens.length).zeroExtend 64 = BitVec.ofNat 64 tokens.length := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : tokens.length < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : tokens.length < 2 ^ 64)]
  have h1mem := llmMemOk_of_frame hinv.memOk hf1
  have h1code := h1mem.codeLoaded
  have h1wt := weightsMappedOk_of_frame hinv.wtMapped hf1
  have h1_req : ∀ off, off + 4 ≤ 28 →
      s1.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + off)) =
      s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + off)) := fun off hle =>
    read32_eq_of_read8 fun k hk => by
      rw [llmBssAddr_add]
      exact hOut1 _ fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
  have hCfg6_1 := llmCfg_bss_at h1mem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg31_1 := llmCfg_bss_at h1mem 31 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg32_1 := llmCfg_bss_at h1mem 32 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg55_1 := llmCfg_at h1mem 55 (by decide) (by rw [P.L.cfg_fields_eq, hRopePreEq]; rfl)
  have hCfg24_1 := llmCfg_at h1mem 24 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg58_1 := llmCfg_at h1mem 58 (by decide) (by rw [P.L.cfg_fields_eq, hHasPre]; rfl)
  have hCfg27_1 := llmCfg_at h1mem 27 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg28_1 := llmCfg_at h1mem 28 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  refine ls_ldr64 195 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
    (llmBssAddr P.L P.L.bundle.bss.reqBufOff) h1r h1pc h1code
    (by rw [h1_regs 19#5 (Or.inl rfl), hinv.x19_eq]) hCfg6_1.1 hCfg6_1.2.1 ?_
  refine ls_ldr32 196 .x0 .x9 0x14#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) pos.toBitVec
    (by simp [h1r]) rfl h1code (by simp [readReg64_writeReg64_gpr, llmBssAddr_add])
    (llmBss_canRead h1mem (by omega)) (by change s1.cpu.mem.read32 _ = _; rw [h1_req 20 (by omega), hReqPos]) ?_
  refine ls_ldr32 197 .x1 .x9 0x18#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 24)) (BitVec.ofNat 32 spec.prefillLen)
    (by simp [h1r]) rfl h1code (by simp [readReg64_writeReg64_gpr, llmBssAddr_add])
    (llmBss_canRead h1mem (by omega)) (by change s1.cpu.mem.read32 _ = _; rw [h1_req 24 (by omega), hReqCnt, hLenEq]) ?_
  refine ls_bl 198 841 0xa0c#64 (by simp [h1r]) rfl h1code ?_
  apply srv_with_state; intro s1b hs1b
  have h1b_mem : s1b.cpu.mem = s1.cpu.mem := by rw [hs1b]; rfl
  have h1b_os : s1b.cpu.os = s.cpu.os := by rw [hs1b]; exact h1os
  have h1b_dev : s1b.dev = s.dev := by rw [hs1b]; exact h1dev
  have hRopeSpanFit : 2 * ((pos.toNat + spec.prefillLen) * (spec.headDim / 2)) ≤ spec.cosTable.size := by
    have h1 : (pos.toNat + spec.prefillLen) * (spec.headDim / 2) ≤ spec.ctxLen * (spec.headDim / 2) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [hCosSz]; omega
  have hRopeRowFit : ∀ t < spec.prefillLen,
      2 * ((pos.toNat + t) * (spec.headDim / 2)) + 2 * (spec.headDim / 2) ≤ spec.cosTable.size := fun t ht => by
    have h1 : (pos.toNat + t + 1) * (spec.headDim / 2) ≤ spec.ctxLen * (spec.headDim / 2) :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; rw [hCosSz]; omega
  refine fn_pack_rope_prefill_spec
    (cfgPtr := BitVec.ofNat 64 LLM_CFG_VADDR) (weightsBase := wBase)
    (cosScratch := llmBssAddr P.L P.L.bundle.bss.cosScratchOff)
    (sinScratch := llmBssAddr P.L P.L.bundle.bss.sinScratchOff)
    (retPc := pcAt 199) (startPos := pos.toNat) (prefillLen := spec.prefillLen)
    (halfHeadDim := spec.headDim / 2) (cosRelOff := P.L.bundle.cosRelOff)
    (sinRelOff := P.L.bundle.sinRelOff) (rowBytes := llmSurfRow spec.prefillLen)
    (by rw [Nat.mul_mod, hPreRowMod8]; simp) h2PreLe hPreRowLt (by omega) (by omega)
    (fun i hi j hj => by rw [llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
    (fun t ht d hd k hk j hj => by
      have hrf := hRopeRowFit t ht
      have hrfS : 2 * ((pos.toNat + t) * (spec.headDim / 2)) + 2 * (spec.headDim / 2) ≤ spec.sinTable.size := by
        rw [hSinSz, ← hCosSz]; exact hrf
      rw [llmBssAddr_add, llmBssAddr_add, bv64_add_ofNat_eq, bv64_add_ofNat_eq]
      exact ⟨(llmBss_addr_ne_weights h1wt (by omega) (by omega)).symm,
             (llmBss_addr_ne_weights h1wt (by omega) (by omega)).symm,
             (llmBss_addr_ne_weights h1wt (by omega) (by omega)).symm,
             (llmBss_addr_ne_weights h1wt (by omega) (by omega)).symm⟩)
    (by rw [hs1b]; simp [h1r]) (by rw [hs1b]; rfl) (h1b_mem ▸ h1code)
    (by rw [hs1b]; simp [readReg64_writeReg64_gpr, zext_u32_64])
    (by rw [hs1b]; simp [readReg64_writeReg64_gpr, ← hLenEq, hCntZE])
    (by rw [hs1b]; simp [readReg64_writeReg64_gpr, h1_regs 19#5 (Or.inl rfl), hinv.x19_eq])
    (by rw [hs1b]; simp [readReg64_writeReg64_gpr, h1_regs 22#5 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hinv.x22_eq])
    (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
    (h1b_mem ▸ hCfg31_1) (h1b_mem ▸ hCfg32_1) (h1b_mem ▸ hCfg55_1) (h1b_mem ▸ hCfg24_1)
    (h1b_mem ▸ hCfg58_1) (h1b_mem ▸ hCfg27_1) (h1b_mem ▸ hCfg28_1)
    (fun t ht => by
      have hrf := hRopeRowFit t ht
      have hrfS : 2 * ((pos.toNat + t) * (spec.headDim / 2)) + 2 * (spec.headDim / 2) ≤ spec.sinTable.size := by
        rw [hSinSz, ← hCosSz]; exact hrf
      rw [h1b_mem, bv64_add_ofNat_eq, bv64_add_ofNat_eq]
      exact ⟨h1wt.canRead (by omega), h1wt.canRead (by omega)⟩)
    (by rw [h1b_mem]; exact llmBss_canWrite h1mem (by omega))
    (by rw [h1b_mem]; exact llmBss_canWrite h1mem (by omega)) ?_
  intro s2 h2r h2pc hf2' hRopeVals2 hRopePad2 hOut2' h2os' h2dev' h2reg
  have hRopeMem2 := packRoPEPrefill_mem_eq P (p0 := pos.toNat) hHasPre (by omega) h1wt
    (by simpa [h1b_mem] using hRopeVals2) hRopePad2
  refine hCont s2 h2r h2pc (h1b_mem ▸ hf2')
    (fun a hc hs' => (hOut2' a hc hs').trans (by rw [h1b_mem])) hRopeMem2
    (h2os'.trans h1b_os) (h2dev'.trans h1b_dev)
    (by rw [h2reg 26#5 (by decide) (by decide), hs1b]; simp [readReg64_writeReg64_gpr, h1_x26]) ?_
  intro r hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · rw [h2reg _ (by decide) (by decide), hs1b]; simp [readReg64_writeReg64_gpr]; exact h1_regs _ (by simp)

/-- Phase 3 (`pcAt 199..204`): fill causal mask via `fn_fill_prefill_mask`, init `x24 = 0`, `x25 = preTableAddr`. -/
private theorem prefill_fast_mask_init_199 {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s s2 : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {slotIdx : Nat} {pos : UInt32}
    (hHasPre : (!spec.prefillChunks.isEmpty) = true)
    (hPreCond : 0 < spec.prefillLen ∧ spec.prefillLen < spec.ctxLen)
    (hPosFit : pos.toNat + spec.prefillLen ≤ spec.ctxLen)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (h2r : s2.cpu.status = .Running) (h2pc : s2.cpu.pc = pcAt 199)
    (hf02 : MemFramePreserved s.cpu.mem s2.cpu.mem)
    (h2_req20 : s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) = pos.toBitVec)
    (h2os : s2.cpu.os = s.cpu.os) (h2dev : s2.dev = s.dev)
    (h2_x26 : s2.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride))
    (h2_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      s2.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hCont : ∀ s4,
      s4.cpu.status = .Running → s4.cpu.pc = pcAt 204 →
      MemFramePreserved s2.cpu.mem s4.cpu.mem →
      (∀ a, (∀ j < spec.prefillLen * llmSurfRow spec.ctxLen,
          a ≠ llmBssAddr P.L P.L.bundle.bss.maskScratchOff + BitVec.ofNat 64 j) →
        s4.cpu.mem.read8 a = s2.cpu.mem.read8 a) →
      s4.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.maskScratchOff) P.L.bundle.bss.maskPreBytes =
        surfaceToBytes (fillPrefillMask pos.toNat spec.prefillLen spec.ctxLen spec.maskFP16) →
      s4.cpu.os = s.cpu.os → s4.dev = s.dev →
      s4.cpu.readReg64 (.gpr 24#5) = 0#64 →
      s4.cpu.readReg64 (.gpr 25#5) = llmRodataAddr P.L.preTableOff →
      s4.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride) →
      (∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
        s4.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s4 tr) :
    VaneServerStepReachesTrace .h17 done s2 tr := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hReqGe := P.L.bssBounds.reqBuf_ge_prefill
  have hCtxLt := specValid_ctxLt P.specValid
  have hPP : POS_POISONED.toNat = 2 ^ 32 - 1 := rfl
  have hMaskPreEq : P.L.bundle.bss.maskPreBytes = spec.prefillLen * llmSurfRow spec.ctxLen := by
    rw [P.hBssFields.2.2.2.2.2.2.2.2.2.2, hHasPre]; unfold llmSurfSpan llmSurfPlane; simp
  have hCtxRowMod8 : llmSurfRow spec.ctxLen % 8 = 0 := by
    unfold llmSurfRow; have := alignUp64_mod (2 * spec.ctxLen); omega
  have h2CtxLe : 2 * spec.ctxLen ≤ llmSurfRow spec.ctxLen := alignUp64_ge _
  have hMP := P.L.bssBounds.maskPre_le_maskBuf
  have hCtxRowLt : llmSurfRow spec.ctxLen < 2 ^ 64 := by
    have h1 : llmSurfRow spec.ctxLen ≤ spec.prefillLen * llmSurfRow spec.ctxLen :=
      Nat.le_mul_of_pos_left _ hPreCond.1
    omega
  have h2mem := llmMemOk_of_frame hinv.memOk hf02
  have h2code := h2mem.codeLoaded
  have hCfg6_2 := llmCfg_bss_at h2mem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg33_2 := llmCfg_bss_at h2mem 33 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg57_2 := llmCfg_at h2mem 57 (by decide) (by rw [P.L.cfg_fields_eq, hMaskPreEq]; rfl)
  have hCfg18_2 := llmCfg_at h2mem 18 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg19_2 := llmCfg_at h2mem 19 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg59_2 := llmCfg_at h2mem 59 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg25_2 : FrozenRead64 s2.cpu.mem (BitVec.ofNat 64 LLM_CFG_VADDR + 0xc8#64)
      (spec.maskFP16.toBitVec.zeroExtend 64) := by
    have h := llmCfg_at h2mem 25 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    have hEq : BitVec.ofNat 64 spec.maskFP16.toNat = spec.maskFP16.toBitVec.zeroExtend 64 := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_setWidth]
    rwa [hEq] at h
  refine ls_ldr64 199 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
    (llmBssAddr P.L P.L.bundle.bss.reqBufOff) h2r h2pc h2code
    (by rw [h2_regs 19#5 (Or.inl rfl), hinv.x19_eq]) hCfg6_2.1 hCfg6_2.2.1 ?_
  refine ls_ldr32 200 .x0 .x9 0x14#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) pos.toBitVec
    (by simp [h2r]) rfl h2code (by simp [readReg64_writeReg64_gpr, llmBssAddr_add])
    (llmBss_canRead h2mem (by omega)) h2_req20 ?_
  refine ls_bl 201 901 0xaf0#64 (by simp [h2r]) rfl h2code ?_
  apply srv_with_state; intro s2b hs2b
  have h2b_mem : s2b.cpu.mem = s2.cpu.mem := by rw [hs2b]; rfl
  have h2b_os : s2b.cpu.os = s.cpu.os := by rw [hs2b]; exact h2os
  have h2b_dev : s2b.dev = s.dev := by rw [hs2b]; exact h2dev
  refine fn_fill_prefill_mask_spec
    (cfgPtr := BitVec.ofNat 64 LLM_CFG_VADDR)
    (maskAddr := llmBssAddr P.L P.L.bundle.bss.maskScratchOff) (retPc := pcAt 202)
    (p0 := pos.toNat) (prefillLen := spec.prefillLen) (ctxLen := spec.ctxLen)
    (rowBytes := llmSurfRow spec.ctxLen) (maskFP16 := spec.maskFP16)
    (by rw [Nat.mul_mod, hCtxRowMod8]; simp) (by omega) h2CtxLe hCtxRowLt (by omega) (by omega)
    (by rw [hs2b]; simp [h2r]) (by rw [hs2b]; rfl) (h2b_mem ▸ h2code)
    (by rw [hs2b]; simp [readReg64_writeReg64_gpr, zext_u32_64])
    (by rw [hs2b]; simp [readReg64_writeReg64_gpr, h2_regs 19#5 (Or.inl rfl), hinv.x19_eq])
    (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
    (h2b_mem ▸ hCfg33_2) (h2b_mem ▸ hCfg57_2) (h2b_mem ▸ hCfg18_2) (h2b_mem ▸ hCfg19_2)
    (h2b_mem ▸ hCfg25_2) (h2b_mem ▸ hCfg59_2)
    (by rw [h2b_mem]; exact llmBss_canWrite h2mem (by omega)) ?_
  intro s3 h3r h3pc hf3' hMaskVals3 hMaskPad3 hOut3' h3os' h3dev' h3reg
  have hf3 : MemFramePreserved s2.cpu.mem s3.cpu.mem := h2b_mem ▸ hf3'
  have hOut3 : ∀ a, (∀ j < spec.prefillLen * llmSurfRow spec.ctxLen,
      a ≠ llmBssAddr P.L P.L.bundle.bss.maskScratchOff + BitVec.ofNat 64 j) →
      s3.cpu.mem.read8 a = s2.cpu.mem.read8 a := fun a ha => (hOut3' a ha).trans (by rw [h2b_mem])
  have h3os : s3.cpu.os = s.cpu.os := h3os'.trans h2b_os
  have h3dev : s3.dev = s.dev := h3dev'.trans h2b_dev
  have h3mem := llmMemOk_of_frame h2mem hf3; have h3code := h3mem.codeLoaded
  have h3_x26 : s3.cpu.readReg64 (.gpr 26#5) =
      llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride) := by
    rw [h3reg 26#5 (by decide) (by decide), hs2b]; simp [readReg64_writeReg64_gpr, h2_x26]
  have h3_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      s3.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr => by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [h3reg _ (by decide) (by decide), hs2b]; simp [readReg64_writeReg64_gpr]; exact h2_regs _ (by simp)
  have hPreNotEmp : P.L.preChunks.isEmpty = false := by
    have hPos : 0 < spec.prefillChunks.size := by
      cases hz : spec.prefillChunks.size with
      | zero => have he := Array.eq_empty_of_size_eq_zero hz; rw [he] at hHasPre; simp at hHasPre
      | succ _ => exact Nat.succ_pos _
    cases hpe : P.L.preChunks.isEmpty with
    | false => rfl
    | true =>
      have h0 : P.L.preChunks.length = 0 := List.isEmpty_iff.mp hpe ▸ rfl
      rw [P.preChunksLen] at h0; omega
  have hCfg47_3 := llmCfg_rodata_at h3mem 47 (by decide) (by rw [P.L.cfg_fields_eq, hPreNotEmp]; rfl)
  refine ls_movz 202 (.gpr 24#5) 0#16 0 0#64 h3r h3pc h3code ?_
  refine ls_ldr64 203 (.gpr 25#5) (.gpr 19#5) 0x178#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x178#64)
    (llmRodataAddr P.L.preTableOff) (by simp [h3r]) rfl h3code
    (by simp [readReg64_writeReg64_gpr, h3_regs 19#5 (Or.inl rfl), hinv.x19_eq]) hCfg47_3.1 hCfg47_3.2.1 ?_
  apply srv_with_state; intro s4 hs4
  have h4_mem : s4.cpu.mem = s3.cpu.mem := by rw [hs4]; rfl
  refine hCont s4 (by rw [hs4]; simp [h3r]) (by rw [hs4]; rfl) (h4_mem ▸ hf3)
    (fun a ha => by rw [h4_mem]; exact hOut3 a ha)
    (by rw [h4_mem]; exact fillPrefillMask_mem_eq P hHasPre hMaskVals3 hMaskPad3)
    (by rw [hs4]; exact h3os) (by rw [hs4]; exact h3dev)
    (by rw [hs4]; simp [readReg64_writeReg64_gpr])
    (by rw [hs4]; simp [readReg64_writeReg64_gpr])
    (by rw [hs4]; simp [readReg64_writeReg64_gpr, h3_x26]) ?_
  intro r hr
  rw [hs4]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
    · simp [readReg64_writeReg64_gpr]; exact h3_regs _ (by simp)

theorem prefill_fast_path_192 {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s sF : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {slotIdx : Nat} {pos : UInt32} {tokens : List UInt32}
    (hSlotLt : slotIdx < spec.maxSlots)
    (hHasPre : (!spec.prefillChunks.isEmpty) = true)
    (hPreCond : 0 < spec.prefillLen ∧ spec.prefillLen < spec.ctxLen)
    (hLenEq : tokens.length = spec.prefillLen)
    (hLenLe : tokens.length ≤ spec.maxPrefillTokens)
    (hPosFit : pos.toNat + tokens.length ≤ spec.ctxLen)
    (hToksValid : ∀ i (hi : i < tokens.length), (tokens[i]'hi).toNat < spec.vocabSize)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hReqPos : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) = pos.toBitVec)
    (hReqCnt : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 24)) = BitVec.ofNat 32 tokens.length)
    (hReqToks : ∀ i (hi : i < tokens.length),
      s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28 + 4 * i)) = (tokens[i]'hi).toBitVec)
    (hFr : sF.cpu.status = .Running) (hFpc : sF.cpu.pc = pcAt 192)
    (hF_mem : sF.cpu.mem = s.cpu.mem) (hF_os : sF.cpu.os = s.cpu.os) (hF_dev : sF.dev = s.dev)
    (hF_x9 : sF.cpu.readReg64 .x9 = llmBssAddr P.L P.L.bundle.bss.reqBufOff)
    (hF_x12 : sF.cpu.readReg64 .x12 = BitVec.ofNat 64 tokens.length)
    (hF_x26 : sF.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride))
    (hF_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      sF.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hFrom247 : ∀ (expectedExecs : Nat) (sN : VaneState) (trN : List VaneEffect),
      let origSlot := σ.slots[slotIdx]'(hinv.slotsSize.symm ▸ hSlotLt)
      runPrefillSlot spec srv.execCounts origSlot pos.toNat tokens =
        some ({ initLlmKvSlotState spec with lastTopK := origSlot.lastTopK }, POS_POISONED, expectedExecs) →
      sN.cpu.status = .Running → sN.cpu.pc = pcAt 247 →
      MemFramePreserved s.cpu.mem sN.cpu.mem →
      (∀ a,
        (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
        (∀ off < P.L.bundle.bss.kvSlotStride,
          a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off)) →
        sN.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      sN.cpu.os = s.cpu.os → sN.dev = s.dev →
      accelExecCount trN = accelExecCount tr + expectedExecs →
      aneOpenCount trN = aneOpenCount tr →
      aneLoadCount trN = aneLoadCount tr →
      aneCloseCount trN = aneCloseCount tr →
      (∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
        sN.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done sN trN)
    (hFrom256 : ∀ (kFin vFin : Array (Machine.Surface UInt16)) (expectedExecs : Nat)
      (sK : VaneState) (trK : List VaneEffect),
      let origSlot := σ.slots[slotIdx]'(hinv.slotsSize.symm ▸ hSlotLt)
      let slot' : LlmKvSlotState := { pos := pos.toNat + tokens.length, kCache := kFin, vCache := vFin, lastTopK := origSlot.lastTopK }
      runPrefillSlot spec srv.execCounts origSlot pos.toNat tokens =
        some (slot', (pos.toNat + tokens.length).toUInt32, expectedExecs) →
      sK.cpu.status = .Running → sK.cpu.pc = pcAt 256 →
      MemFramePreserved s.cpu.mem sK.cpu.mem →
      (hkSzF : kFin.size = spec.numLayers) → (hvSzF : vFin.size = spec.numLayers) →
      (∀ l (hl : l < spec.numLayers),
        SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (kFin[l]'(hkSzF.symm ▸ hl)) ∧
        SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (vFin[l]'(hvSzF.symm ▸ hl)) ∧
        SurfaceClean (kFin[l]'(hkSzF.symm ▸ hl)) ∧ SurfaceClean (vFin[l]'(hvSzF.symm ▸ hl)) ∧
        sK.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
          (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
          surfaceToBytes (kFin[l]'(hkSzF.symm ▸ hl)) ∧
        sK.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
          (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
          surfaceToBytes (vFin[l]'(hvSzF.symm ▸ hl))) →
      (∀ a,
        (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
        (∀ off < P.L.bundle.bss.kvSlotStride,
          a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off)) →
        sK.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      sK.cpu.os = s.cpu.os → sK.dev = s.dev →
      accelExecCount trK = accelExecCount tr + expectedExecs →
      aneOpenCount trK = aneOpenCount tr →
      aneLoadCount trK = aneLoadCount tr →
      aneCloseCount trK = aneCloseCount tr →
      (∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
        sK.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done sK trK) :
    VaneServerStepReachesTrace .h17 done sF tr := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hReqGe := P.L.bssBounds.reqBuf_ge_prefill
  have hSlotFit := llmBss_kvSlot_fit P.L hSlotLt
  have hXPreEq : P.L.bundle.bss.xPreBytes = spec.hiddenSize * llmSurfRow spec.prefillLen := by
    rw [P.hBssFields.2.2.2.2.2.2.1, hHasPre]; unfold llmSurfSpan llmSurfPlane; simp
  have hRopePreEq : P.L.bundle.bss.ropePreBytes = (spec.headDim / 2) * llmSurfRow spec.prefillLen := by
    rw [P.hBssFields.2.2.2.2.2.2.2.2.1, hHasPre]; unfold llmSurfSpan llmSurfPlane; simp
  have hMaskPreEq : P.L.bundle.bss.maskPreBytes = spec.prefillLen * llmSurfRow spec.ctxLen := by
    rw [P.hBssFields.2.2.2.2.2.2.2.2.2.2, hHasPre]; unfold llmSurfSpan llmSurfPlane; simp
  have hXP := P.L.bssBounds.xPre_le_xBuf
  have hRP := P.L.bssBounds.ropePre_le_ropeBuf
  have hMP := P.L.bssBounds.maskPre_le_maskBuf
  let origSlot := σ.slots[slotIdx]'(hinv.slotsSize.symm ▸ hSlotLt)
  have hSlotMatch := hinv.slotsMatch slotIdx hSlotLt
  refine prefill_fast_embed_192 hHasPre hPreCond hLenEq hLenLe hToksValid hinv hReqToks
    hFr hFpc hF_mem hF_os hF_dev hF_x9 hF_x12 hF_x26 hF_regs ?_
  intro s1 h1r h1pc hf1 hOut1 hX0Mem1 h1os h1dev h1_x26 h1_regs
  refine prefill_fast_rope_195 hHasPre hPreCond hLenEq hPosFit hinv hReqPos hReqCnt
    h1r h1pc hf1 hOut1 h1os h1dev h1_x26 h1_regs ?_
  intro s2 h2r h2pc hf2 hOut2 hRopeMem2 h2os h2dev h2_x26 h2_regs
  have h2_req20 : s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) = pos.toBitVec := by
    rw [← hReqPos]; refine read32_eq_of_read8 fun k hk => ?_
    rw [llmBssAddr_add]
    exact (hOut2 _ (fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
        (fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))).trans
      (hOut1 _ fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
  refine prefill_fast_mask_init_199 hHasPre hPreCond (by omega) hinv
    h2r h2pc (hf1.trans hf2) h2_req20 h2os h2dev h2_x26 h2_regs ?_
  intro s4 h4r h4pc hf24 hOut3 h4_mask h4_os h4_dev h4_x24 h4_x25 h4_x26 h4_regs
  have hf04 : MemFramePreserved s.cpu.mem s4.cpu.mem := (hf1.trans hf2).trans hf24
  have h4_unch : ∀ a,
      (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
      s4.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a haScr =>
    (hOut3 a fun j hj => by rw [llmBssAddr_add]; exact haScr (P.L.bundle.bss.maskScratchOff + j) (by omega) (by omega)).trans <|
    (hOut2 a
      (fun j hj => by rw [llmBssAddr_add]; exact haScr (P.L.bundle.bss.cosScratchOff + j) (by omega) (by omega))
      (fun j hj => by rw [llmBssAddr_add]; exact haScr (P.L.bundle.bss.sinScratchOff + j) (by omega) (by omega))).trans <|
    hOut1 a fun j hj => by rw [llmBssAddr_add]; exact haScr (P.L.bundle.bss.xBufAOff + j) (by omega) (by omega)
  have h4_x0 : s4.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.xBufAOff) P.L.bundle.bss.xPreBytes =
      surfaceToBytes (packEmbedPrefill spec.embedTable spec.hiddenSize tokens.toArray) := by
    rw [← hX0Mem1]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
    intro k hk1 _; have hk : k < P.L.bundle.bss.xPreBytes := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
    exact (hOut3 _ fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).trans <|
      hOut2 _ (fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
              (fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
  have h4_cos : s4.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.cosScratchOff) P.L.bundle.bss.ropePreBytes =
      surfaceToBytes (packRoPEPrefill spec.cosTable spec.sinTable pos.toNat spec.prefillLen spec.headDim).1 := by
    rw [← hRopeMem2.1]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
    intro k hk1 _; have hk : k < P.L.bundle.bss.ropePreBytes := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
    exact hOut3 _ fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
  have h4_sin : s4.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.sinScratchOff) P.L.bundle.bss.ropePreBytes =
      surfaceToBytes (packRoPEPrefill spec.cosTable spec.sinTable pos.toNat spec.prefillLen spec.headDim).2 := by
    rw [← hRopeMem2.2]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
    intro k hk1 _; have hk : k < P.L.bundle.bss.ropePreBytes := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
    exact hOut3 _ fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
  have hX0Dim : SurfaceHasDims { c := spec.hiddenSize, h := 1, w := spec.prefillLen }
      (packEmbedPrefill spec.embedTable spec.hiddenSize tokens.toArray) := by
    suffices ∀ n, tokens.toArray.size = n →
        SurfaceHasDims { c := spec.hiddenSize, h := 1, w := n }
          (packEmbedPrefill spec.embedTable spec.hiddenSize tokens.toArray) from
      this spec.prefillLen (by simpa using hLenEq)
    intro n hn; subst hn; unfold packEmbedPrefill; exact ⟨_, rfl⟩
  refine prefill_chunk_loop_run (P := P) (ctx := ctx) (wBase := wBase)
    (slotIdx := slotIdx) (p0 := pos.toNat)
    (cos := (packRoPEPrefill spec.cosTable spec.sinTable pos.toNat spec.prefillLen spec.headDim).1)
    (sin := (packRoPEPrefill spec.cosTable spec.sinTable pos.toNat spec.prefillLen spec.headDim).2)
    (mask := fillPrefillMask pos.toNat spec.prefillLen spec.ctxLen spec.maskFP16)
    hSlotLt hHasPre (by omega)
    (by dsimp only [packRoPEPrefill]; unfold packRoPETablePrefill; exact ⟨_, rfl⟩)
    (by dsimp only [packRoPEPrefill]; unfold packRoPETablePrefill; exact ⟨_, rfl⟩)
    (by unfold fillPrefillMask; exact ⟨_, rfl⟩)
    (surfaceClean_packRoPETablePrefill (specValid_cosClean P.specValid) pos.toNat spec.prefillLen spec.headDim)
    (surfaceClean_packRoPETablePrefill (specValid_sinClean P.specValid) pos.toNat spec.prefillLen spec.headDim)
    (LlmTopKProps.surfaceClean_fillPrefillMask (specValid_maskClean P.specValid).1)
    spec.prefillChunks.size (ci := 0)
    (xCur := packEmbedPrefill spec.embedTable spec.hiddenSize tokens.toArray)
    (kCache := origSlot.kCache) (vCache := origSlot.vCache)
    (s := s4) (tr := tr) (execsAcc := 0) (Nat.zero_le _) (Nat.sub_zero _)
    hX0Dim (surfaceClean_packEmbedPrefill P.specValid tokens.toArray)
    hSlotMatch.kSize hSlotMatch.vSize hSlotMatch.kDims hSlotMatch.vDims
    (fun l hl => hSlotMatch.clean.2.2.1 l (hSlotMatch.kSize.symm ▸ hl))
    (fun l hl => hSlotMatch.clean.2.2.2 l (hSlotMatch.vSize.symm ▸ hl))
    h4r h4pc (llmMemOk_of_frame hinv.memOk hf04) (weightsMappedOk_of_frame hinv.wtMapped hf04)
    (by rw [h4_os]; exact hinv.aneOpen)
    (fun j hj => by
      rw [← hinv.slotFdsMem j hj]; refine read64_eq_of_read8 fun k hk => ?_
      rw [llmBssAddr_add]; exact h4_unch _ fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
    (by rw [h4_dev]; exact hinv.aneSlots)
    (by refine (read32_eq_of_read8 (m2 := s.cpu.mem) fun k hk => by
          rw [llmBssAddr_add]; exact h4_unch _ fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).trans ?_
        rw [hReqPos]; apply BitVec.eq_of_toNat_eq; simp)
    (by simpa using h4_x0) h4_cos h4_sin h4_mask
    (fun l hl => by
      rw [← hSlotMatch.kMem l hl]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
      intro k hk1 _; have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
      rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
      have hIn := P.L.bssBounds.kvLayerSurface_in_slot slotIdx l hl false
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hIn
      exact h4_unch _ fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
    (fun l hl => by
      rw [← hSlotMatch.vMem l hl]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
      intro k hk1 _; have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
      rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
      have hIn := P.L.bssBounds.kvLayerSurface_in_slot slotIdx l hl true
      simp only [↓reduceIte] at hIn
      exact h4_unch _ fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
    (by rw [h4_regs 19#5 (Or.inl rfl), hinv.x19_eq])
    (by rw [h4_regs 20#5 (Or.inr (Or.inl rfl)), hinv.x20_eq])
    (by rw [h4_regs 22#5 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hinv.x22_eq])
    (by rw [h4_regs 23#5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hinv.x23_eq])
    h4_x24 (by simpa using h4_x25) h4_x26 ?_
  intro outcome s' tr' hPreRun hrun' hf' hUnch' hos' hdev' hOp' hLd' hCl' hreg' hOut'
  cases outcome with
  | nanFault execsFin =>
    rcases hOut' with ⟨hpc', hEx'⟩
    have hRunSlot : runPrefillSlot spec srv.execCounts origSlot pos.toNat tokens =
        some ({ initLlmKvSlotState spec with lastTopK := origSlot.lastTopK }, POS_POISONED, execsFin) := by
      unfold runPrefillSlot; simp only [hHasPre, hLenEq, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      rw [hPreRun]
    exact hFrom247 execsFin s' tr' hRunSlot hrun' hpc' (hf04.trans hf')
      (fun a haLA haScr haKv => by rw [hUnch' a haLA haScr haKv, h4_unch a haScr])
      (hos'.trans h4_os) (hdev'.trans h4_dev) (by omega) hOp' hLd' hCl'
      (fun r hr => (hreg' r hr).trans (h4_regs r hr))
  | ok kFin vFin execsFin =>
    rcases hOut' with ⟨hpc', hEx', hkSzF, hvSzF, hKvF⟩
    have hRunSlot : runPrefillSlot spec srv.execCounts origSlot pos.toNat tokens =
        some ({ pos := pos.toNat + tokens.length, kCache := kFin, vCache := vFin, lastTopK := origSlot.lastTopK },
          (pos.toNat + tokens.length).toUInt32, execsFin) := by
      unfold runPrefillSlot; simp only [hHasPre, hLenEq, beq_self_eq_true, Bool.and_self, ↓reduceIte]
      rw [hPreRun]
    exact hFrom256 kFin vFin execsFin s' tr' hRunSlot hrun' hpc' (hf04.trans hf') hkSzF hvSzF hKvF
      (fun a haLA haScr haKv => by rw [hUnch' a haLA haScr haKv, h4_unch a haScr])
      (hos'.trans h4_os) (hdev'.trans h4_dev) (by omega) hOp' hLd' hCl'
      (fun r hr => (hreg' r hr).trans (h4_regs r hr))

end Vane.Proofs.Elf.LlmPrefill
