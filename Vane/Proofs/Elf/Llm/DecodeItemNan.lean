module


import all Vane.Proofs.Elf.Llm.StepRules
public import Vane.Proofs.Elf.Llm.Inv
import all Vane.Proofs.Elf.Llm.TopKProps
import Vane.Proofs.Elf.Llm.SurfaceBridge
import Vane.Proofs.Elf.Llm.DecodeCoreHelpers

public section

/-!
# Decode-Item NaN Handler (`Vane.Proofs.Elf.LlmDecodeItem`)

The NaN handler and its invariant-restoration helpers:
`dec_item_nan_run`, `dec_item_mkInvAfter`, and `dec_item_finish_nan`.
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
open Vane.Proofs.Elf.LlmTopKLoop
open Vane.Proofs.Elf.LlmInv
open Vane.Proofs.Elf.LlmSurfaceBridge
open Vane.Proofs.Elf.LlmDecodeCore

private theorem bv64_shl_nat {a k : Nat} (hlt : a * 2 ^ k < 2 ^ 64) :
    (BitVec.ofNat 64 a) <<< k = BitVec.ofNat 64 (2 ^ k * a) := by
  have ha : a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right a (Nat.pow_pos (by omega))) hlt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.shiftLeft_eq, Nat.mul_comm a (2 ^ k),
      Nat.mod_eq_of_lt (by rwa [Nat.mul_comm])]

private theorem shmOutFit_of_slot {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {slotIdx : Nat} (hs : slotIdx < spec.maxSlots) :
    slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset +
      P.L.bundle.shmLayout.outBytes ≤ P.L.bundle.shmLayout.totalSize := by
  have hShmEq : P.L.bundle.shmLayout = llmShmSlotLayout spec.maxSlots spec.topK := by
    rw [← P.L.shmLayout_eq]; exact P.shmEqSpec
  have hShmWf : shmSlotLayoutWellFormed P.L.bundle.shmLayout := P.L.shmLayout_eq ▸ P.shmWf
  have h1 : (slotIdx + 1) * P.L.bundle.shmLayout.slotStride ≤
      P.L.bundle.shmLayout.numSlots * P.L.bundle.shmLayout.slotStride := by
    apply Nat.mul_le_mul_right; rw [hShmEq]; unfold llmShmSlotLayout; dsimp only; omega
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h2 := hShmWf.2.2.2.2.2.1; have h3 := hShmWf.2.2.2.2.2.2.1; omega

private theorem dec_item_nan_zero_kv {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {slotIdx itemIdx : Nat} {s : VaneState} {tr : List VaneEffect}
    (hs : slotIdx < spec.maxSlots) (hItemLt : itemIdx < spec.maxSlots)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt 446)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hReqSlot : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx)) = BitVec.ofNat 32 slotIdx)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (hx24 : s.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 itemIdx)
    (hcont : ∀ s1,
      s1.cpu.status = .Running →
      s1.cpu.pc = pcAt 454 →
      MemFramePreserved s.cpu.mem s1.cpu.mem →
      (∀ o < P.L.bundle.bss.kvSlotStride,
        s1.cpu.mem.read8 (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + o)) = 0#8) →
      (∀ a, (∀ o < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + o)) →
        s1.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s1.cpu.os = s.cpu.os →
      s1.dev = s.dev →
      s1.cpu.readReg64 (.gpr 16#5) = s.cpu.readReg64 .x1 →
      s1.cpu.readReg64 (.gpr 17#5) = BitVec.ofNat 64 slotIdx →
      s1.cpu.readReg64 (.gpr 18#5) = s.cpu.readReg64 .x2 →
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s1 tr) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hcode := hmem.codeLoaded
  have hMaxSlotsLt := specValid_maxSlotsLt P.specValid
  have hSlotLt32 : slotIdx < 2 ^ 32 := by have : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl; omega
  have hReqGe := P.L.bssBounds.reqBuf_ge_decode
  have hSlotFit := llmBss_kvSlot_fit P.L hs
  have hStrideMod8 : P.L.bundle.bss.kvSlotStride % 8 = 0 := by
    rw [P.L.bssBounds.kvSlotStride_eq, P.hBssFields.2.1]
    have h64 := llmSurfSpan_mod64 spec.numKVHeads (spec.ctxLen - 1) spec.headDim
    have h8 : llmSurfSpan spec.numKVHeads (spec.ctxLen - 1) spec.headDim % 8 = 0 := by omega
    rw [Nat.mul_mod, h8]; simp
  have hCfg6 := llmCfg_bss_at hmem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg37 := llmCfg_bss_at hmem 37 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg38 := llmCfg_at hmem 38 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hItemShl4 : (BitVec.ofNat 64 itemIdx) <<< 4 = BitVec.ofNat 64 (16 * itemIdx) := by
    have : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl; exact bv64_shl_nat (by omega)
  have hZextSlot : (BitVec.ofNat 32 slotIdx).zeroExtend 64 = BitVec.ofNat 64 slotIdx := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hSlotLt32, Nat.mod_eq_of_lt (by omega : slotIdx < 2 ^ 64)]
  refine ls_movReg 446 (.gpr 16#5) .x1 (s.cpu.readReg64 .x1) hrun hpc hcode rfl ?_
  refine ls_movReg 447 (.gpr 18#5) .x2 (s.cpu.readReg64 .x2) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr]) ?_
  refine ls_ldr64 448 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
    (llmBssAddr P.L P.L.bundle.bss.reqBufOff) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hx19]) hCfg6.1 hCfg6.2.1 ?_
  refine ls_addImm 449 .x9 .x9 32#12 false (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32))
    (by simp [hrun]) rfl hcode
    (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          show (9#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          show BitVec.zeroExtend 64 32#12 = BitVec.ofNat 64 32 from rfl]
        exact llmBssAddr_add P.L _ 32) ?_
  refine ls_addRegLsl 450 .x9 .x9 (.gpr 24#5) 4 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx))
    (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hx24, hItemShl4, llmBssAddr_add]) ?_
  refine ls_ldr32 451 (.gpr 17#5) .x9 0#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx))
    (BitVec.ofNat 32 slotIdx) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr]) (llmBss_canRead hmem (by omega)) hReqSlot ?_
  refine ls_movReg 452 .x0 (.gpr 17#5) (BitVec.ofNat 64 slotIdx) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hZextSlot]) ?_
  refine ls_bl 453 748 0x49c#64 (by simp [hrun]) rfl hcode ?_
  apply srv_with_state; intro s0b hs0b
  have h0b_mem : s0b.cpu.mem = s.cpu.mem := by rw [hs0b]; rfl
  have h0b_os : s0b.cpu.os = s.cpu.os := by rw [hs0b]; rfl
  have h0b_dev : s0b.dev = s.dev := by rw [hs0b]
  refine fn_zero_kv_slot_spec (cfgPtr := BitVec.ofNat 64 LLM_CFG_VADDR)
    (kvBaseAddr := llmBssAddr P.L P.L.bundle.bss.kvBaseOff) (retPc := pcAt 454)
    (kvSlot := slotIdx) (kvSlotStride := P.L.bundle.bss.kvSlotStride)
    hStrideMod8 (by omega) (by omega) (by rw [hs0b]; simp [hrun]) (by rw [hs0b]; rfl) (h0b_mem ▸ hcode)
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr]) (by rw [hs0b]; simp [readReg64_writeReg64_gpr, hx19])
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr]) (h0b_mem ▸ hCfg38) (h0b_mem ▸ hCfg37)
    (by rw [h0b_mem, llmBssAddr_add]; exact llmBss_canWrite hmem hSlotFit) ?_
  intro s1 h1r h1pc hf1' hKvZero1 hOut1' hos1' hdev1' h1reg
  refine hcont s1 h1r h1pc (h0b_mem ▸ hf1')
    (fun o ho => by have h0 := hKvZero1 o ho; rwa [llmBssAddr_add, llmBssAddr_add] at h0)
    (fun a ha => (hOut1' a fun o ho => by rw [llmBssAddr_add, llmBssAddr_add]; exact ha o ho).trans (by rw [h0b_mem]))
    (hos1'.trans h0b_os) (hdev1'.trans h0b_dev)
    (by rw [h1reg 16#5 (by decide) (by decide), hs0b]; simp [readReg64_writeReg64_gpr])
    (by rw [h1reg 17#5 (by decide) (by decide), hs0b]; simp [readReg64_writeReg64_gpr, hZextSlot])
    (by rw [h1reg 18#5 (by decide) (by decide), hs0b]; simp [readReg64_writeReg64_gpr]) ?_
  intro r hr1 hr2
  rw [h1reg r (by omega) hr2, hs0b]
  have hne : ∀ k, k < 19 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
    subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
  have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
  have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
  simp [readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hne30,
    beq_false_of_ne (hne 0 (by omega) (by omega)), beq_false_of_ne (hne 9 (by omega) (by omega)),
    beq_false_of_ne (hne 16 (by omega) (by omega)), beq_false_of_ne (hne 17 (by omega) (by omega)),
    beq_false_of_ne (hne 18 (by omega) (by omega))]

private theorem dec_item_nan_zero_shm {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {wBase shmBase : BitVec 64} {slotIdx : Nat} {s1 : VaneState} {tr : List VaneEffect}
    (hs : slotIdx < spec.maxSlots)
    (h1r : s1.cpu.status = .Running) (h1pc : s1.cpu.pc = pcAt 454)
    (h1mem : LlmMemOk P.L ctx s1.cpu.mem)
    (h1shm : LlmShmMappedOk P.L s1.cpu.mem wBase srv.bundleBytes.size shmBase P.L.bundle.shmLayout.totalSize)
    (h1_x17 : s1.cpu.readReg64 (.gpr 17#5) = BitVec.ofNat 64 slotIdx)
    (h1_x19 : s1.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (h1_x28 : s1.cpu.readReg64 (.gpr 28#5) = shmBase)
    (hcont : ∀ s3,
      s3.cpu.status = .Running →
      s3.cpu.pc = pcAt 465 →
      MemFramePreserved s1.cpu.mem s3.cpu.mem →
      s3.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx)) = 0#64 →
      (∀ k < P.L.bundle.shmLayout.outBytes,
        s3.cpu.mem.read8 (shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset) + BitVec.ofNat 64 k) = 0#8) →
      (∀ a,
        (∀ k < 8, a ≠ llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx + k)) →
        (∀ k < P.L.bundle.shmLayout.outBytes,
          a ≠ shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset) + BitVec.ofNat 64 k) →
        s3.cpu.mem.read8 a = s1.cpu.mem.read8 a) →
      s3.cpu.os = s1.cpu.os →
      s3.dev = s1.dev →
      s3.cpu.readReg64 (.gpr 16#5) = s1.cpu.readReg64 (.gpr 16#5) →
      s3.cpu.readReg64 (.gpr 17#5) = shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset) →
      s3.cpu.readReg64 (.gpr 18#5) = s1.cpu.readReg64 (.gpr 18#5) →
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → s3.cpu.readReg64 (.gpr r) = s1.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s3 tr) :
    VaneServerStepReachesTrace .h17 done s1 tr := by
  have hOrd := llmBss_chain_order P.L
  have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have h1code := h1mem.codeLoaded
  have hShmEq : P.L.bundle.shmLayout = llmShmSlotLayout spec.maxSlots spec.topK := by
    rw [← P.L.shmLayout_eq]; exact P.shmEqSpec
  have hShmOutFit := shmOutFit_of_slot P hs
  have hShmTotLt := P.hShmTotalLe
  have hMaxSlotsLt := specValid_maxSlotsLt P.specValid
  have hOutMod8 : P.L.bundle.shmLayout.outBytes % 8 = 0 := by
    rw [hShmEq]; unfold llmShmSlotLayout; dsimp only
    have h := alignUp64_mod (LLM_SHM_HEADER_BYTES + LLM_TOPK_ENTRY_BYTES * spec.topK); omega
  have hSlotShl3 : (BitVec.ofNat 64 slotIdx) <<< 3 = BitVec.ofNat 64 (8 * slotIdx) := by
    have : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl; exact bv64_shl_nat (by omega)
  have hCfg9 := llmCfg_bss_at h1mem 9 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  refine ls_ldr64 454 .x10 (.gpr 19#5) 0x48#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x48#64)
    (llmBssAddr P.L P.L.bundle.bss.slotPosOff) h1r h1pc h1code
    (by rw [h1_x19]) hCfg9.1 hCfg9.2.1 ?_
  refine ls_addRegLsl 455 .x10 .x10 (.gpr 17#5) 3 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx))
    (by simp [h1r]) rfl h1code (by simp [readReg64_writeReg64_gpr, h1_x17, hSlotShl3, llmBssAddr_add]) ?_
  refine ls_str64 456 .xzr .x10 0#64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx)) 0#64
    (by simp [h1r]) rfl h1code (by simp [readReg64_writeReg64_gpr]) rfl (llmBss_canWrite h1mem (by omega)) ?_
  have hf2 := memFramePreserved_write64 (m := s1.cpu.mem) (addr := llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx)) 0#64
    (llmBss_canWrite h1mem (by omega))
  have h2mem := llmMemOk_of_frame h1mem hf2
  have h2code := h2mem.codeLoaded
  have h2shm := llmShmMappedOk_of_frame h1shm hf2
  let shmOutAddr := shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset)
  have hCfg11 := llmCfg_at h2mem 11 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg12 := llmCfg_at h2mem 12 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg13 := llmCfg_at h2mem 13 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  refine ls_ldr64 457 .x0 (.gpr 19#5) 0x58#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x58#64)
    (BitVec.ofNat 64 P.L.bundle.shmLayout.slotStride) (by simp [h1r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr, h1_x19]) hCfg11.1 hCfg11.2.1 ?_
  refine ls_mul 458 (.gpr 17#5) (.gpr 17#5) .x0 (BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride))
    (by simp [h1r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr, h1_x17, bv64_mul_nat (a := slotIdx) (b := P.L.bundle.shmLayout.slotStride) (by omega)]) ?_
  refine ls_addRegLsl 459 (.gpr 17#5) (.gpr 17#5) (.gpr 28#5) 0
    (shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride)) (by simp [h1r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr, h1_x28, BitVec.add_comm]) ?_
  refine ls_ldr64 460 .x0 (.gpr 19#5) 0x60#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x60#64)
    (BitVec.ofNat 64 P.L.bundle.shmLayout.outOffset) (by simp [h1r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr, h1_x19]) hCfg12.1 hCfg12.2.1 ?_
  refine ls_addRegLsl 461 (.gpr 17#5) (.gpr 17#5) .x0 0 shmOutAddr (by simp [h1r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr, shmOutAddr, bv64_add_ofNat_eq]) ?_
  refine ls_movReg 462 .x0 (.gpr 17#5) shmOutAddr (by simp [h1r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr]) ?_
  refine ls_ldr64 463 .x1 (.gpr 19#5) 0x68#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x68#64)
    (BitVec.ofNat 64 P.L.bundle.shmLayout.outBytes) (by simp [h1r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr, h1_x19]) hCfg13.1 hCfg13.2.1 ?_
  refine ls_bl 464 527 0xfc#64 (by simp [h1r]) rfl h2code ?_
  apply srv_with_state; intro s2b hs2b
  have h2b_mem : s2b.cpu.mem = s1.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx)) 0#64 := by
    rw [hs2b]; rfl
  have h2b_os : s2b.cpu.os = s1.cpu.os := by rw [hs2b]; rfl
  have h2b_dev : s2b.dev = s1.dev := by rw [hs2b]
  have h8q : 8 * (P.L.bundle.shmLayout.outBytes / 8) = P.L.bundle.shmLayout.outBytes := by omega
  refine fn_memzero8_spec (P.L.bundle.shmLayout.outBytes / 8) (dst := shmOutAddr) (retPc := pcAt 465)
    (by omega) (by rw [hs2b]; simp [h1r]) (by rw [hs2b]; rfl) (by rw [h2b_mem]; exact h2code)
    (by rw [hs2b]; simp [readReg64_writeReg64_gpr]) (by rw [hs2b]; simp [readReg64_writeReg64_gpr, h8q])
    (by rw [hs2b]; simp [readReg64_writeReg64_gpr]) (by rw [h2b_mem, h8q]; exact h2shm.canWrite_shm hShmOutFit) ?_
  intro s3 h3r h3pc hf3 hShmZero3 hOut3 hos3 hdev3 h3reg
  rw [h2b_mem] at hf3 hOut3; rw [h2b_os] at hos3; rw [h2b_dev] at hdev3
  have hPos3 : s3.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx)) = 0#64 := by
    refine (read64_eq_of_read8 (m2 := s1.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx)) 0#64) fun k hk => ?_).trans (read64_write64_self _ _ _)
    exact hOut3 _ fun j hj => by
      rw [llmBssAddr_add]; dsimp only [shmOutAddr]; rw [bv64_add_ofNat_eq]
      exact llmBss_addr_ne_shm h1shm (by omega) (by omega)
  refine hcont s3 h3r h3pc (hf2.trans hf3) hPos3 (fun k hk => hShmZero3 k (by omega))
    (fun a haPos haShm => by
      rw [hOut3 a (fun j hj => haShm j (by omega)),
          read8_write64_ne _ _ (fun k hk => by rw [llmBssAddr_add]; exact haPos k hk)])
    hos3 hdev3
    (by rw [h3reg 16#5 (by decide) (by decide), hs2b]; simp [readReg64_writeReg64_gpr])
    (by rw [h3reg 17#5 (by decide) (by decide), hs2b]; simp [readReg64_writeReg64_gpr, shmOutAddr])
    (by rw [h3reg 18#5 (by decide) (by decide), hs2b]; simp [readReg64_writeReg64_gpr]) ?_
  intro r hr1 hr2
  have hne : ∀ k, k < 19 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
    subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
  have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
  have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
  rw [h3reg r (hne 0 (by omega) (by omega)) (hne 1 (by omega) (by omega)), hs2b]
  simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr,
    beq_false_of_ne hne31, beq_false_of_ne hne30,
    beq_false_of_ne (hne 17 (by omega) (by omega)), beq_false_of_ne (hne 10 (by omega) (by omega)),
    beq_false_of_ne (hne 1 (by omega) (by omega)), beq_false_of_ne (hne 0 (by omega) (by omega)),
    Bool.false_eq_true, ↓reduceIte]

private theorem dec_item_nan_hdr_bytes_eq {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {m3 mFin : Arm64.Memory} {wBase shmBase : BitVec 64} {slotIdx itemIdx : Nat} {stage off : UInt32}
    (hs : slotIdx < spec.maxSlots) (hItemLt : itemIdx < spec.maxSlots)
    (h3shm : LlmShmMappedOk P.L m3 wBase srv.bundleBytes.size shmBase P.L.bundle.shmLayout.totalSize)
    (hShmZero3 : ∀ k < P.L.bundle.shmLayout.outBytes,
      m3.read8 (shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset) + BitVec.ofNat 64 k) = 0#8)
    (hmFin : mFin =
      ((((m3.write32 (shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset)) 1#32).write32
          (shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset) + 4#64) 0#32).write32
          (shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset) + 8#64) stage.toBitVec).write32
          (shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset) + 12#64) off.toBitVec).write32
          (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx)) 0xffffffff#32) :
    mFin.readBytes (shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset))
      P.L.bundle.shmLayout.outBytes = encodeSlotTopKBytes spec.topK (.nanReset stage off) := by
  let shmOutAddr := shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset)
  have hOrd := llmBss_chain_order P.L
  have hRespGe := P.L.bssBounds.respBuf_ge
  have hShmEq : P.L.bundle.shmLayout = llmShmSlotLayout spec.maxSlots spec.topK := by
    rw [← P.L.shmLayout_eq]; exact P.shmEqSpec
  have hShmOutFit := shmOutFit_of_slot P hs
  have hShmTotLt := P.hShmTotalLe
  have hOutGe16 : 16 ≤ P.L.bundle.shmLayout.outBytes := by
    rw [hShmEq]; unfold llmShmSlotLayout; dsimp only
    exact Nat.le_trans (by unfold LLM_SHM_HEADER_BYTES; omega) (alignUp64_ge _)
  have hOutEq : P.L.bundle.shmLayout.outBytes = alignUp64 (LLM_SHM_HEADER_BYTES + LLM_TOPK_ENTRY_BYTES * spec.topK) := by
    rw [hShmEq]; rfl
  have hRespNeShm : ∀ k < 4, ∀ j < P.L.bundle.shmLayout.outBytes,
      llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx) + BitVec.ofNat 64 k ≠ shmOutAddr + BitVec.ofNat 64 j := fun k hk j hj => by
    rw [llmBssAddr_add]; dsimp only [shmOutAddr]; rw [bv64_add_ofNat_eq]
    exact llmBss_addr_ne_shm h3shm (by omega) (by omega)
  have hShmAdd : ∀ a b : Nat, shmOutAddr + BitVec.ofNat 64 a + BitVec.ofNat 64 b = shmOutAddr + BitVec.ofNat 64 (a + b) :=
    fun a b => bv64_add_ofNat_eq shmOutAddr a b
  have hShmOffNe : ∀ a b : Nat, a < 2 ^ 64 → b < 2 ^ 64 → a ≠ b →
      shmOutAddr + BitVec.ofNat 64 a ≠ shmOutAddr + BitVec.ofNat 64 b :=
    fun a b ha hb hne => bv64_add_ne_of_lt (base := shmOutAddr) ha hb hne
  rw [hOutEq]
  refine shmOut_nanReset_bytes_eq (m := mFin) (shmOutPtr := shmOutAddr) (topK := spec.topK) (stage := stage) (off := off)
    ?_ ?_ ?_ ?_ ?_
  · rw [hmFin]
    refine (read32_eq_of_read8 (m2 := m3.write32 shmOutAddr 1#32) fun k hk => ?_).trans (read32_write32_self _ _ _)
    rw [read8_write32_ne _ _ (fun j hj => (hRespNeShm j hj k (by omega)).symm),
        read8_write32_ne _ _ (fun j hj => by rw [show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, hShmAdd]; exact hShmOffNe k (12 + j) (by omega) (by omega) (by omega)),
        read8_write32_ne _ _ (fun j hj => by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hShmAdd]; exact hShmOffNe k (8 + j) (by omega) (by omega) (by omega)),
        read8_write32_ne _ _ (fun j hj => by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, hShmAdd]; exact hShmOffNe k (4 + j) (by omega) (by omega) (by omega))]
  · rw [hmFin]
    refine (read32_eq_of_read8 (m2 := (m3.write32 shmOutAddr 1#32).write32 (shmOutAddr + 4#64) 0#32) fun k hk => ?_).trans (read32_write32_self _ _ _)
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, hShmAdd 4 k,
        read8_write32_ne _ _ (fun j hj => (hRespNeShm j hj (4 + k) (by omega)).symm),
        read8_write32_ne _ _ (fun j hj => by rw [show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, hShmAdd]; exact hShmOffNe (4 + k) (12 + j) (by omega) (by omega) (by omega)),
        read8_write32_ne _ _ (fun j hj => by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hShmAdd]; exact hShmOffNe (4 + k) (8 + j) (by omega) (by omega) (by omega)),
        ← hShmAdd 4 k]
  · rw [hmFin]
    refine (read32_eq_of_read8 (m2 := ((m3.write32 shmOutAddr 1#32).write32 (shmOutAddr + 4#64) 0#32).write32 (shmOutAddr + 8#64) stage.toBitVec) fun k hk => ?_).trans (read32_write32_self _ _ _)
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hShmAdd 8 k,
        read8_write32_ne _ _ (fun j hj => (hRespNeShm j hj (8 + k) (by omega)).symm),
        read8_write32_ne _ _ (fun j hj => by rw [show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, hShmAdd]; exact hShmOffNe (8 + k) (12 + j) (by omega) (by omega) (by omega)),
        ← hShmAdd 8 k]
  · rw [hmFin]
    refine (read32_eq_of_read8 (m2 := (((m3.write32 shmOutAddr 1#32).write32 (shmOutAddr + 4#64) 0#32).write32 (shmOutAddr + 8#64) stage.toBitVec).write32 (shmOutAddr + 12#64) off.toBitVec) fun k hk => ?_).trans (read32_write32_self _ _ _)
    rw [show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, hShmAdd 12 k,
        read8_write32_ne _ _ (fun j hj => (hRespNeShm j hj (12 + k) (by omega)).symm),
        ← hShmAdd 12 k]
  · intro k hk1 hk2
    have hkOut : k < P.L.bundle.shmLayout.outBytes := by rw [hOutEq]; exact hk2
    have hHdr16 : LLM_SHM_HEADER_BYTES = 16 := rfl
    rw [hmFin,
        read8_write32_ne _ _ (fun j hj => (hRespNeShm j hj k hkOut).symm),
        read8_write32_ne _ _ (fun j hj => by rw [show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, hShmAdd]; exact hShmOffNe k (12 + j) (by omega) (by omega) (by omega)),
        read8_write32_ne _ _ (fun j hj => by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hShmAdd]; exact hShmOffNe k (8 + j) (by omega) (by omega) (by omega)),
        read8_write32_ne _ _ (fun j hj => by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, hShmAdd]; exact hShmOffNe k (4 + j) (by omega) (by omega) (by omega)),
        read8_write32_ne _ _ (fun j hj => hShmOffNe k j (by omega) (by omega) (by omega))]
    exact hShmZero3 k hkOut

private theorem dec_item_nan_write_hdr {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {wBase shmBase : BitVec 64} {slotIdx itemIdx : Nat} {stage off : UInt32}
    {s3 : VaneState} {tr : List VaneEffect}
    (hs : slotIdx < spec.maxSlots) (hItemLt : itemIdx < spec.maxSlots)
    (h3r : s3.cpu.status = .Running) (h3pc : s3.cpu.pc = pcAt 465)
    (h3mem : LlmMemOk P.L ctx s3.cpu.mem)
    (h3shm : LlmShmMappedOk P.L s3.cpu.mem wBase srv.bundleBytes.size shmBase P.L.bundle.shmLayout.totalSize)
    (hShmZero3 : ∀ k < P.L.bundle.shmLayout.outBytes,
      s3.cpu.mem.read8 (shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset) + BitVec.ofNat 64 k) = 0#8)
    (h3_x16 : (s3.cpu.readReg64 (.gpr 16#5)).truncate 32 = stage.toBitVec)
    (h3_x17 : s3.cpu.readReg64 (.gpr 17#5) = shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset))
    (h3_x18 : (s3.cpu.readReg64 (.gpr 18#5)).truncate 32 = off.toBitVec)
    (h3_x19 : s3.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (h3_x24 : s3.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 itemIdx)
    (hcont : ∀ sFin,
      sFin.cpu.status = .Running →
      sFin.cpu.pc = pcAt 475 →
      MemFramePreserved s3.cpu.mem sFin.cpu.mem →
      sFin.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset))
        P.L.bundle.shmLayout.outBytes = encodeSlotTopKBytes spec.topK (.nanReset stage off) →
      sFin.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx)) = TOKEN_INVALID.toBitVec →
      (∀ a,
        (∀ k < 4, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx + k)) →
        (∀ k < 16, a ≠ shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset) + BitVec.ofNat 64 k) →
        sFin.cpu.mem.read8 a = s3.cpu.mem.read8 a) →
      sFin.cpu.os = s3.cpu.os →
      sFin.dev = s3.dev →
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → sFin.cpu.readReg64 (.gpr r) = s3.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done sFin tr) :
    VaneServerStepReachesTrace .h17 done s3 tr := by
  let shmOutAddr := shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset)
  have hOrd := llmBss_chain_order P.L
  have hRespGe := P.L.bssBounds.respBuf_ge
  have hShmEq : P.L.bundle.shmLayout = llmShmSlotLayout spec.maxSlots spec.topK := by
    rw [← P.L.shmLayout_eq]; exact P.shmEqSpec
  have hShmOutFit := shmOutFit_of_slot P hs
  have hMaxSlotsLt := specValid_maxSlotsLt P.specValid
  have hOutGe16 : 16 ≤ P.L.bundle.shmLayout.outBytes := by
    rw [hShmEq]; unfold llmShmSlotLayout; dsimp only
    exact Nat.le_trans (by unfold LLM_SHM_HEADER_BYTES; omega) (alignUp64_ge _)
  have hItemShl2 : (BitVec.ofNat 64 itemIdx) <<< 2 = BitVec.ofNat 64 (4 * itemIdx) := by
    have : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl; exact bv64_shl_nat (by omega)
  have h3code := h3mem.codeLoaded
  have hcwS0 : s3.cpu.mem.canWrite shmOutAddr 4 = true := h3shm.canWrite_shm (by omega)
  have hcwS4 : s3.cpu.mem.canWrite (shmOutAddr + 4#64) 4 = true := by
    rw [show shmOutAddr + 4#64 = shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset + 4) by
      dsimp only [shmOutAddr]; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat_eq]]
    exact h3shm.canWrite_shm (by omega)
  have hcwS8 : s3.cpu.mem.canWrite (shmOutAddr + 8#64) 4 = true := by
    rw [show shmOutAddr + 8#64 = shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset + 8) by
      dsimp only [shmOutAddr]; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq]]
    exact h3shm.canWrite_shm (by omega)
  have hcwS12 : s3.cpu.mem.canWrite (shmOutAddr + 12#64) 4 = true := by
    rw [show shmOutAddr + 12#64 = shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset + 12) by
      dsimp only [shmOutAddr]; rw [show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, bv64_add_ofNat_eq]]
    exact h3shm.canWrite_shm (by omega)
  refine ls_movz 465 .x10 1#16 0 1#64 h3r h3pc h3code ?_
  refine ls_str32 466 .x10 (.gpr 17#5) 0#64 shmOutAddr 1#32 (by simp [h3r]) rfl h3code
    (by simp [readReg64_writeReg64_gpr, h3_x17, shmOutAddr]) (by simp [readReg64_writeReg64_gpr]) hcwS0 ?_
  have hf4 := memFramePreserved_write32 (m := s3.cpu.mem) (addr := shmOutAddr) 1#32 hcwS0
  have hcode4 := hf4.codeLoaded h3code
  refine ls_str32 467 .xzr (.gpr 17#5) 4#64 (shmOutAddr + 4#64) 0#32 (by simp [h3r]) rfl hcode4
    (by simp [readReg64_writeReg64_gpr, h3_x17, shmOutAddr]) rfl (hf4.canWrite hcwS4) ?_
  have hf5 := memFramePreserved_write32 (m := s3.cpu.mem.write32 shmOutAddr 1#32) (addr := shmOutAddr + 4#64) 0#32 (hf4.canWrite hcwS4)
  have hf45 := hf4.trans hf5; have hcode5 := hf45.codeLoaded h3code
  refine ls_str32 468 (.gpr 16#5) (.gpr 17#5) 8#64 (shmOutAddr + 8#64) stage.toBitVec (by simp [h3r]) rfl hcode5
    (by simp [readReg64_writeReg64_gpr, h3_x17, shmOutAddr]) (by simp [readReg64_writeReg64_gpr, h3_x16]) (hf45.canWrite hcwS8) ?_
  have hf6 := memFramePreserved_write32 (m := (s3.cpu.mem.write32 shmOutAddr 1#32).write32 (shmOutAddr + 4#64) 0#32)
    (addr := shmOutAddr + 8#64) stage.toBitVec (hf45.canWrite hcwS8)
  have hf46 := hf45.trans hf6; have hcode6 := hf46.codeLoaded h3code
  refine ls_str32 469 (.gpr 18#5) (.gpr 17#5) 12#64 (shmOutAddr + 12#64) off.toBitVec (by simp [h3r]) rfl hcode6
    (by simp [readReg64_writeReg64_gpr, h3_x17, shmOutAddr]) (by simp [readReg64_writeReg64_gpr, h3_x18]) (hf46.canWrite hcwS12) ?_
  apply srv_with_state; intro s7 hs7
  have h7_mem : s7.cpu.mem = (((s3.cpu.mem.write32 shmOutAddr 1#32).write32 (shmOutAddr + 4#64) 0#32).write32 (shmOutAddr + 8#64) stage.toBitVec).write32 (shmOutAddr + 12#64) off.toBitVec := by
    rw [hs7]; rfl
  have h7r : s7.cpu.status = .Running := by rw [hs7]; simp [h3r]
  have hf7 := memFramePreserved_write32 (m := ((s3.cpu.mem.write32 shmOutAddr 1#32).write32 (shmOutAddr + 4#64) 0#32).write32 (shmOutAddr + 8#64) stage.toBitVec)
    (addr := shmOutAddr + 12#64) off.toBitVec (hf46.canWrite hcwS12)
  have hf47 := hf46.trans hf7
  have h7mem := llmMemOk_of_frame h3mem hf47
  have h7code := h7mem.codeLoaded
  have hCfg7 := llmCfg_bss_at h7mem 7 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have h7_reg : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → s7.cpu.readReg64 (.gpr r) = s3.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => by
    have hne10 : r ≠ 10#5 := by intro h; subst h; simp at hr1
    have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
    rw [hs7]; simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr,
      beq_false_of_ne hne31, beq_false_of_ne hne10, Bool.false_eq_true, ↓reduceIte]
  refine ls_movn 470 .x10 0#16 0 0xffffffffffffffff#64 h7r (by rw [hs7]; rfl) (h7_mem ▸ h7code) ?_
  refine ls_ldr64 471 .x12 (.gpr 19#5) 0x38#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x38#64)
    (llmBssAddr P.L P.L.bundle.bss.respBufOff) (by simp [h7r]) rfl (h7_mem ▸ h7code)
    (by simp [readReg64_writeReg64_gpr, h7_reg 19#5 (by decide) (by decide), h3_x19]) (h7_mem ▸ hCfg7.1) (h7_mem ▸ hCfg7.2.1) ?_
  refine ls_addImm 472 .x12 .x12 20#12 false (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20))
    (by simp [h7r]) rfl (h7_mem ▸ h7code)
    (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          show (12#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          show BitVec.zeroExtend 64 20#12 = BitVec.ofNat 64 20 from rfl]
        exact llmBssAddr_add P.L _ 20) ?_
  refine ls_addRegLsl 473 .x12 .x12 (.gpr 24#5) 2 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx))
    (by simp [h7r]) rfl (h7_mem ▸ h7code)
    (by simp [readReg64_writeReg64_gpr, h7_reg 24#5 (by decide) (by decide), h3_x24, hItemShl2, llmBssAddr_add]) ?_
  refine ls_str32 474 .x10 .x12 0#64 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx)) 0xffffffff#32
    (by simp [h7r]) rfl (h7_mem ▸ h7code) (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr]) (h7_mem ▸ llmBss_canWrite h7mem (by omega)) ?_
  have hf8 := memFramePreserved_write32 (m := s7.cpu.mem)
    (addr := llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx)) 0xffffffff#32 (h7_mem ▸ llmBss_canWrite h7mem (by omega))
  apply srv_with_state; intro sFin hsFin
  have hFinMem : sFin.cpu.mem = ((((s3.cpu.mem.write32 shmOutAddr 1#32).write32 (shmOutAddr + 4#64) 0#32).write32 (shmOutAddr + 8#64) stage.toBitVec).write32 (shmOutAddr + 12#64) off.toBitVec).write32
      (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx)) 0xffffffff#32 := by rw [hsFin, ← h7_mem]; rfl
  refine hcont sFin (by rw [hsFin]; simp [h7r]) (by rw [hsFin]; rfl)
    (hf47.trans (h7_mem ▸ (hFinMem ▸ (h7_mem.symm ▸ hf8))))
    (dec_item_nan_hdr_bytes_eq hs hItemLt h3shm hShmZero3 hFinMem)
    (by rw [hFinMem, read32_write32_self]; rfl)
    (fun a haResp haShm => by
      rw [hFinMem,
          read8_write32_ne _ _ (fun k hk => by rw [llmBssAddr_add]; exact haResp k hk),
          read8_write32_ne _ _ (fun k hk => by rw [show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, bv64_add_ofNat_eq]; exact haShm (12 + k) (by omega)),
          read8_write32_ne _ _ (fun k hk => by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq]; exact haShm (8 + k) (by omega)),
          read8_write32_ne _ _ (fun k hk => by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat_eq]; exact haShm (4 + k) (by omega)),
          read8_write32_ne _ _ (fun k hk => haShm k (by omega))])
    (by rw [hsFin, hs7]; rfl) (by rw [hsFin, hs7]) ?_
  intro r hr1 hr2
  have hne : ∀ k, k < 19 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
    subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
  have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
  rw [hsFin]; simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr,
    beq_false_of_ne hne31, beq_false_of_ne (hne 12 (by omega) (by omega)),
    beq_false_of_ne (hne 10 (by omega) (by omega)), Bool.false_eq_true, ↓reduceIte]
  exact h7_reg r hr1 hr2

/-- `dec_item_nan` (`pcAt 446..475`): zeroes `kvSlot`, resets `slotPos[kvSlot] := 0`,
    writes `STATUS_NAN_RESET` header (`[1, 0, stage, off]`) to `SHM_SLOT[kvSlot]`,
    and stores `TOKEN_INVALID (0xFFFFFFFF)` into `respBuf[20 + 4 * itemIdx]`. -/
theorem dec_item_nan_run {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {wBase shmBase : BitVec 64} {slotIdx itemIdx : Nat} {stage off : UInt32}
    {s : VaneState} {tr : List VaneEffect}
    (hs : slotIdx < spec.maxSlots)
    (hItemLt : itemIdx < spec.maxSlots)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 446)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hshm : LlmShmMappedOk P.L s.cpu.mem wBase srv.bundleBytes.size shmBase P.L.bundle.shmLayout.totalSize)
    (hReqSlot : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx)) = BitVec.ofNat 32 slotIdx)
    (hx1 : (s.cpu.readReg64 .x1).truncate 32 = stage.toBitVec)
    (hx2 : (s.cpu.readReg64 .x2).truncate 32 = off.toBitVec)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (hx24 : s.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 itemIdx)
    (hx28 : s.cpu.readReg64 (.gpr 28#5) = shmBase)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = pcAt 475 →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      LlmSlotMatchesMem P.L s'.cpu.mem slotIdx { initLlmKvSlotState spec with lastTopK := some (.nanReset stage off) } →
      s'.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset))
        P.L.bundle.shmLayout.outBytes = encodeSlotTopKBytes spec.topK (.nanReset stage off) →
      s'.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx)) = TOKEN_INVALID.toBitVec →
      (∀ a,
        (∀ off' < P.L.bundle.bss.kvSlotStride,
          a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off')) →
        (∀ k < 8, a ≠ llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx + k)) →
        (∀ k < 4, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx + k)) →
        (∀ k < P.L.bundle.shmLayout.outBytes,
          a ≠ shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset + k)) →
        s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s' tr) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hOrd := llmBss_chain_order P.L
  have hRespGe := P.L.bssBounds.respBuf_ge
  have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hSlotFit := llmBss_kvSlot_fit P.L hs
  have hShmOutFit := shmOutFit_of_slot P hs
  have hShmEq : P.L.bundle.shmLayout = llmShmSlotLayout spec.maxSlots spec.topK := by
    rw [← P.L.shmLayout_eq]; exact P.shmEqSpec
  have hOutGe16 : 16 ≤ P.L.bundle.shmLayout.outBytes := by
    rw [hShmEq]; unfold llmShmSlotLayout; dsimp only
    exact Nat.le_trans (by unfold LLM_SHM_HEADER_BYTES; omega) (alignUp64_ge _)
  refine dec_item_nan_zero_kv hs hItemLt hrun hpc hmem hReqSlot hx19 hx24 ?_
  intro s1 h1r h1pc hf1 hKvZero1 hOut1 hos1 hdev1 h1_x16 h1_x17 h1_x18 h1reg
  have h1mem := llmMemOk_of_frame hmem hf1
  have h1shm := llmShmMappedOk_of_frame hshm hf1
  refine dec_item_nan_zero_shm hs h1r h1pc h1mem h1shm h1_x17
    (by rw [h1reg 19#5 (by decide) (by decide), hx19])
    (by rw [h1reg 28#5 (by decide) (by decide), hx28]) ?_
  intro s3 h3r h3pc hf3 hPos3 hShmZero3 hOut3 hos3 hdev3 h3_x16 h3_x17 h3_x18 h3reg
  have h3mem := llmMemOk_of_frame h1mem hf3
  have h3shm := llmShmMappedOk_of_frame h1shm hf3
  refine dec_item_nan_write_hdr hs hItemLt h3r h3pc h3mem h3shm hShmZero3
    (by rw [h3_x16, h1_x16, hx1]) h3_x17 (by rw [h3_x18, h1_x18, hx2])
    (by rw [h3reg 19#5 (by decide) (by decide), h1reg 19#5 (by decide) (by decide), hx19])
    (by rw [h3reg 24#5 (by decide) (by decide), h1reg 24#5 (by decide) (by decide), hx24]) ?_
  intro sFin hFr hFpc hfFin hShmFin hRespFin hOutFin hosFin hdevFin hFreg
  have hOutAll : ∀ a,
      (∀ off' < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off')) →
      (∀ k < 8, a ≠ llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx + k)) →
      (∀ k < 4, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx + k)) →
      (∀ k < P.L.bundle.shmLayout.outBytes,
        a ≠ shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset + k)) →
      sFin.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a haKv haPos haResp haShm => by
    rw [hOutFin a haResp (fun k hk => by rw [bv64_add_ofNat_eq]; exact haShm k (by omega)),
        hOut3 a haPos (fun k hk => by rw [bv64_add_ofNat_eq]; exact haShm k hk),
        hOut1 a haKv]
  have hSlotInit : LlmSlotMatchesMem P.L sFin.cpu.mem slotIdx (initLlmKvSlotState spec) := by
    refine llmSlotMatchesMem_init P hs ?_ ?_
    · rw [← hPos3]
      refine read64_eq_of_read8 fun k hk => ?_
      rw [llmBssAddr_add]
      exact hOutFin _ (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
        (fun j hj => by rw [bv64_add_ofNat_eq]; exact llmBss_addr_ne_shm hshm (by omega) (by omega))
    · intro o ho
      rw [← hKvZero1 o ho]
      rw [hOutFin _ (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            (fun j hj => by rw [bv64_add_ofNat_eq]; exact llmBss_addr_ne_shm hshm (by omega) (by omega))]
      exact hOut3 _ (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
        (fun j hj => by rw [bv64_add_ofNat_eq]; exact llmBss_addr_ne_shm hshm (by omega) (by omega))
  exact hcont sFin hFr hFpc (hf1.trans (hf3.trans hfFin)) { hSlotInit with }
    hShmFin hRespFin hOutAll ((hosFin.trans hos3).trans hos1) ((hdevFin.trans hdev3).trans hdev1)
    (fun r hr1 hr2 => (hFreg r hr1 hr2).trans ((h3reg r hr1 hr2).trans (h1reg r hr1 hr2)))

theorem dec_item_mkInvAfter {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {σ : LlmServerState} {s s' : VaneState}
    {wBase shmBase : BitVec 64} {slotIdx itemIdx batchCount : Nat} {slot' : LlmKvSlotState}
    (hItemLt : itemIdx < batchCount) (hBatchLe : batchCount ≤ spec.maxSlots)
    (hSlotLt : slotIdx < spec.maxSlots)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hrun' : s'.cpu.status = .Running)
    (hf' : MemFramePreserved s.cpu.mem s'.cpu.mem)
    (hos' : s'.cpu.os = s.cpu.os) (hdev' : s'.dev = s.dev)
    (hregs' : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hUnch' : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ k < 8, a ≠ llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx + k)) →
      (∀ k < 4, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx + k)) →
      (∀ off, P.L.bundle.bss.topKBufOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
      (∀ off < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off)) →
      (∀ k < P.L.bundle.shmLayout.outBytes,
        a ≠ shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset + k)) →
      s'.cpu.mem.read8 a = s.cpu.mem.read8 a)
    (hSlotMatch' : LlmSlotMatchesMem P.L s'.cpu.mem slotIdx slot') :
    LlmExecInv P ctx (σ.setSlot slotIdx slot') s' P.L.bundle.numProgs wBase shmBase := by
  have hOrd := llmBss_chain_order P.L
  have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hRespGe := P.L.bssBounds.respBuf_ge
  have hSlotFit := llmBss_kvSlot_fit P.L hSlotLt
  have hshm := hinv.shmMapped
  have hShmFit' := shmOutFit_of_slot P hSlotLt
  have hSz' : (σ.setSlot slotIdx slot').slots.size = spec.maxSlots := by
    unfold LlmServerState.setSlot; split <;> simp [hinv.slotsSize]
  refine llmExecInv_of_frame hinv hrun' hf' (by rw [hos']) (by rw [hdev']) hregs' ?_ hSz' ?_
  · intro j hj; rw [← hinv.slotFdsMem j hj]
    refine read64_eq_of_read8 fun k hk => ?_
    rw [llmBssAddr_add]
    exact hUnch' _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun off ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun off ho => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun b hb => llmBss_addr_ne_shm hshm (by omega) (by omega))
  · intro other hOther
    by_cases heq : other = slotIdx
    · subst other
      have hSetEq : (σ.setSlot slotIdx slot').slots[slotIdx]'(hSz'.symm ▸ hOther) = slot' := by
        unfold LlmServerState.setSlot
        have hlt : slotIdx < σ.slots.size := hinv.slotsSize.symm ▸ hOther
        simp [hlt]
      rw [hSetEq]; exact hSlotMatch'
    · have hSetNe : (σ.setSlot slotIdx slot').slots[other]'(hSz'.symm ▸ hOther) =
          σ.slots[other]'(hinv.slotsSize.symm ▸ hOther) := by
        unfold LlmServerState.setSlot
        have hlt : slotIdx < σ.slots.size := hinv.slotsSize.symm ▸ hSlotLt
        simp only [hlt, ↓reduceDIte]
        exact Array.getElem_set_ne hlt (hinv.slotsSize.symm ▸ hOther) (Ne.symm heq)
      rw [hSetNe]
      refine llmSlotMatchesMem_of_eq (hinv.slotsMatch other hOther) (fun k hk => ?_) (fun o ho => ?_)
      · exact hUnch' _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun off ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun off ho => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun b hb => llmBss_addr_ne_shm hshm (by omega) (by omega))
      · have hOFit := llmBss_kvSlot_fit P.L hOther
        exact hUnch' _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun off ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun off ho' => llmBss_kvSlot_ne_other P.L hOther hSlotLt heq ho ho')
          (fun b hb => llmBss_addr_ne_shm hshm (by omega) (by omega))

private theorem dec_item_finish_nan_frames {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {m mFin : Arm64.Memory} {wBase shmBase : BitVec 64} {slotIdx itemIdx batchCount : Nat}
    (hItemLt : itemIdx < batchCount) (hBatchLe : batchCount ≤ spec.maxSlots)
    (hSlotLt : slotIdx < spec.maxSlots)
    (hshm : LlmShmMappedOk P.L m wBase srv.bundleBytes.size shmBase P.L.bundle.shmLayout.totalSize)
    (hUnchTot : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ k < 8, a ≠ llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx + k)) →
      (∀ k < 4, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx + k)) →
      (∀ o, P.L.bundle.bss.topKBufOff ≤ o → o < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L o) →
      (∀ o < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + o)) →
      (∀ k < P.L.bundle.shmLayout.outBytes,
        a ≠ shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset + k)) →
      mFin.read8 a = m.read8 a) :
    (∀ shmOff < P.L.bundle.shmLayout.totalSize,
      (∀ k < P.L.bundle.shmLayout.outBytes,
        shmOff ≠ slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset + k) →
      mFin.read8 (shmBase + BitVec.ofNat 64 shmOff) = m.read8 (shmBase + BitVec.ofNat 64 shmOff)) ∧
    (∀ off, P.L.bundle.bss.reqBufOff ≤ off → off < P.L.bundle.bss.respBufOff →
      mFin.read8 (llmBssAddr P.L off) = m.read8 (llmBssAddr P.L off)) ∧
    (∀ k < itemIdx,
      mFin.read32 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * k)) =
      m.read32 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * k))) := by
  have hOrd := llmBss_chain_order P.L
  have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hRespGe := P.L.bssBounds.respBuf_ge
  have hSlotFit := llmBss_kvSlot_fit P.L hSlotLt
  have hShmFit := shmOutFit_of_slot P hSlotLt
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hVa := hshm.vaLimit
  refine ⟨?_, ?_, ?_⟩
  · intro shmOff hShmOff hNotOut
    exact hUnchTot _ (fun k hk => (llmBss_addr_ne_shm hshm (by omega) hShmOff).symm)
      (fun k hk => (llmBss_addr_ne_shm hshm (by omega) hShmOff).symm)
      (fun k hk => (llmBss_addr_ne_shm hshm (by omega) hShmOff).symm)
      (fun o ho1 ho2 => (llmBss_addr_ne_shm hshm (by omega) hShmOff).symm)
      (fun o ho => (llmBss_addr_ne_shm hshm (by omega) hShmOff).symm)
      (fun k hk => bv64_add_ne_of_lt (by omega) (by omega) (hNotOut k hk))
  · intro o ho1 ho2
    exact hUnchTot _ (fun k hk => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun k hk => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun k hk => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun o' ho'1 ho'2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun o' ho' => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun k hk => llmBss_addr_ne_shm hshm (by omega) (by omega))
  · intro k hk
    refine read32_eq_of_read8 fun b hb => ?_
    rw [llmBssAddr_add]
    exact hUnchTot _ (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun o' ho'1 ho'2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun o' ho' => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun j hj => llmBss_addr_ne_shm hshm (by omega) (by omega))

theorem dec_item_finish_nan {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s sN : VaneState} {tr trN : List VaneEffect}
    {wBase shmBase : BitVec 64} {itemIdx batchCount : Nat} {item : DecodeBatchItem}
    {stage off : UInt32} {execsFin : Nat}
    (hItemLt : itemIdx < batchCount) (hBatchLe : batchCount ≤ spec.maxSlots)
    (hSlotLt : item.kvSlot.toNat < spec.maxSlots)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hx24 : s.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 itemIdx)
    (hx25 : s.cpu.readReg64 (.gpr 25#5) = BitVec.ofNat 64 batchCount)
    (hItemSlot : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx)) = item.kvSlot.toBitVec)
    (hRunN : runDecodeOneToken spec srv.execCounts (σ.slots[item.kvSlot.toNat]'(hinv.slotsSize.symm ▸ hSlotLt))
      item.pos.toNat item.token.toNat ((item.flags &&& DECODE_FLAG_NO_LOGITS) != 0) =
      some ({ initLlmKvSlotState spec with lastTopK := some (.nanReset stage off) }, TOKEN_INVALID, execsFin))
    (hNr : sN.cpu.status = .Running) (hNpc : sN.cpu.pc = pcAt 446)
    (hfN : MemFramePreserved s.cpu.mem sN.cpu.mem)
    (hUnchN : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ off', P.L.bundle.bss.topKBufOff ≤ off' → off' < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off') →
      (∀ off' < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + item.kvSlot.toNat * P.L.bundle.bss.kvSlotStride + off')) →
      sN.cpu.mem.read8 a = s.cpu.mem.read8 a)
    (hosN : sN.cpu.os = s.cpu.os) (hdevN : sN.dev = s.dev)
    (hExN : accelExecCount trN = accelExecCount tr + execsFin)
    (hOpN : aneOpenCount trN = aneOpenCount tr)
    (hLdN : aneLoadCount trN = aneLoadCount tr)
    (hClN : aneCloseCount trN = aneCloseCount tr)
    (hx1N : (sN.cpu.readReg64 .x1).truncate 32 = stage.toBitVec)
    (hx2N : (sN.cpu.readReg64 .x2).truncate 32 = off.toBitVec)
    (hNreg : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 26#5 → r ≠ 27#5 →
      sN.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hcont : ∀ slot' outTok stepExecs s' tr',
      let slotIdx := item.kvSlot.toNat
      let noLogits := (item.flags &&& DECODE_FLAG_NO_LOGITS) != 0
      runDecodeOneToken spec srv.execCounts (σ.slots[slotIdx]'(hinv.slotsSize.symm ▸ hSlotLt))
        item.pos.toNat item.token.toNat noLogits = some (slot', outTok, stepExecs) →
      LlmExecInv P ctx (σ.setSlot slotIdx slot') s' P.L.bundle.numProgs wBase shmBase →
      s'.cpu.pc = pcAt 475 →
      s'.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 itemIdx →
      s'.cpu.readReg64 (.gpr 25#5) = BitVec.ofNat 64 batchCount →
      s'.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx)) = outTok.toBitVec →
      (match slot'.lastTopK with
       | some out =>
         if !noLogits ∨ outTok = TOKEN_INVALID then
           s'.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset))
             P.L.bundle.shmLayout.outBytes = encodeSlotTopKBytes spec.topK out
         else True
       | none => True) →
      (if noLogits ∧ outTok ≠ TOKEN_INVALID then
        ∀ shmOff < P.L.bundle.shmLayout.totalSize,
          s'.cpu.mem.read8 (shmBase + BitVec.ofNat 64 shmOff) = s.cpu.mem.read8 (shmBase + BitVec.ofNat 64 shmOff)
       else
        ∀ shmOff < P.L.bundle.shmLayout.totalSize,
          (∀ k < P.L.bundle.shmLayout.outBytes,
            shmOff ≠ slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset + k) →
          s'.cpu.mem.read8 (shmBase + BitVec.ofNat 64 shmOff) = s.cpu.mem.read8 (shmBase + BitVec.ofNat 64 shmOff)) →
      (∀ off, P.L.bundle.bss.reqBufOff ≤ off → off < P.L.bundle.bss.respBufOff →
        s'.cpu.mem.read8 (llmBssAddr P.L off) = s.cpu.mem.read8 (llmBssAddr P.L off)) →
      (∀ k < itemIdx,
        s'.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * k)) =
        s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * k))) →
      s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      accelExecCount tr' = accelExecCount tr + stepExecs →
      aneOpenCount tr' = aneOpenCount tr →
      aneLoadCount tr' = aneLoadCount tr →
      aneCloseCount tr' = aneCloseCount tr →
      VaneServerStepReachesTrace .h17 done s' tr') :
    VaneServerStepReachesTrace .h17 done sN trN := by
  let slotIdx := item.kvSlot.toNat
  have hOrd := llmBss_chain_order P.L
  have hReqGe := P.L.bssBounds.reqBuf_ge_decode
  have hSlotFit := llmBss_kvSlot_fit P.L hSlotLt
  have hNslot : sN.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx)) =
      BitVec.ofNat 32 slotIdx := by
    rw [read32_eq_of_read8 (m2 := s.cpu.mem) (fun k hk => by
          rw [llmBssAddr_add]
          exact hUnchN _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            (fun o ho => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))), hItemSlot]
    apply BitVec.eq_of_toNat_eq; simp [slotIdx]
  refine dec_item_nan_run (P := P) (ctx := ctx) (wBase := wBase) (shmBase := shmBase)
    (slotIdx := slotIdx) (itemIdx := itemIdx) (stage := stage) (off := off)
    hSlotLt (by omega) hNr hNpc (llmMemOk_of_frame hinv.memOk hfN) (llmShmMappedOk_of_frame hinv.shmMapped hfN)
    hNslot hx1N hx2N
    (by rw [hNreg 19#5 (by decide) (by decide) (by decide) (by decide), hinv.x19_eq])
    (by rw [hNreg 24#5 (by decide) (by decide) (by decide) (by decide), hx24])
    (by rw [hNreg 28#5 (by decide) (by decide) (by decide) (by decide), hinv.x28_eq]) ?_
  intro sFin hFr hFpc hfFin hSlotFin hShmFin hRespFin hUnchFin hosFin hdevFin hFreg
  have hUnchTot : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ k < 8, a ≠ llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx + k)) →
      (∀ k < 4, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx + k)) →
      (∀ o, P.L.bundle.bss.topKBufOff ≤ o → o < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L o) →
      (∀ o < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + o)) →
      (∀ k < P.L.bundle.shmLayout.outBytes,
        a ≠ shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset + k)) →
      sFin.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a haLA haPos haResp haTop haKv haShm => by
    rw [hUnchFin a haKv haPos haResp haShm, hUnchN a haLA haTop haKv]
  have hInvFin := dec_item_mkInvAfter hItemLt hBatchLe hSlotLt hinv
    hFr (hfN.trans hfFin) (hosFin.trans hosN) (hdevFin.trans hdevN)
    (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (hFreg _ (by decide) (by decide)).trans (hNreg _ (by decide) (by decide) (by decide) (by decide)))
    hUnchTot hSlotFin
  obtain ⟨hShmUnch, hReqUnch, hRespUnch⟩ := dec_item_finish_nan_frames hItemLt hBatchLe hSlotLt hinv.shmMapped hUnchTot
  refine hcont _ TOKEN_INVALID execsFin sFin trN hRunN hInvFin hFpc
    (by rw [hFreg 24#5 (by decide) (by decide), hNreg 24#5 (by decide) (by decide) (by decide) (by decide), hx24])
    (by rw [hFreg 25#5 (by decide) (by decide), hNreg 25#5 (by decide) (by decide) (by decide) (by decide), hx25])
    hRespFin (by simpa [slotIdx] using hShmFin)
    (by simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]; exact hShmUnch)
    hReqUnch hRespUnch (hosFin.trans hosN) (hdevFin.trans hdevN) hExN hOpN hLdN hClN

end Vane.Proofs.Elf.LlmDecodeItem
