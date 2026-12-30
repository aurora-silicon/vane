module


import all Vane.Proofs.Elf.Llm.StepRules
public import Vane.Proofs.Elf.Llm.Inv
import Vane.Proofs.Elf.Llm.DecodeItemLoops
import Vane.Proofs.Elf.Llm.DecodeItemNan
import all Vane.Proofs.Elf.Llm.TopKProps
import Vane.Proofs.Elf.Llm.SurfaceBridge
public import Vane.Proofs.Elf.Llm.TopKLoopHelpers
import Vane.Proofs.Elf.Llm.DecodeCoreHelpers
import Vane.Proofs.Elf.Llm.SurfaceBridgeBase

public section

/-!
# Decode-Item SHM Write and LM-Head Entry (`Vane.Proofs.Elf.LlmDecodeItem`)

The successful SHM write path and the LM-head entry point used by the
single-item decode pipeline: `dec_item_write_shm_ok_398` and
`dec_item_lmhead_from_371`.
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

private theorem dec_write_shm_zero_phase {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {wBase shmBase : BitVec 64} {itemIdx : Nat} {item : DecodeBatchItem}
    {s2 : VaneState} {tr2 : List VaneEffect}
    (hItemLt : itemIdx < spec.maxSlots) (hSlotLt : item.kvSlot.toNat < spec.maxSlots)
    (h2r : s2.cpu.status = .Running) (h2pc : s2.cpu.pc = pcAt 398)
    (h2mem : LlmMemOk P.L ctx s2.cpu.mem)
    (h2shm : LlmShmMappedOk P.L s2.cpu.mem wBase srv.bundleBytes.size shmBase P.L.bundle.shmLayout.totalSize)
    (h2_itemSlot : s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx)) = item.kvSlot.toBitVec)
    (h2_itemPos : s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx + 4)) = item.pos.toBitVec)
    (h2_x19 : s2.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (h2_x24 : s2.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 itemIdx)
    (h2_x28 : s2.cpu.readReg64 (.gpr 28#5) = shmBase)
    (hcont : ∀ s3,
      s3.cpu.status = .Running →
      s3.cpu.pc = pcAt 411 →
      MemFramePreserved s2.cpu.mem s3.cpu.mem →
      (∀ k < P.L.bundle.shmLayout.outBytes,
        s3.cpu.mem.read8 (shmBase + BitVec.ofNat 64 (item.kvSlot.toNat * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset) + BitVec.ofNat 64 k) = 0#8) →
      (∀ a, (∀ k < P.L.bundle.shmLayout.outBytes,
        a ≠ shmBase + BitVec.ofNat 64 (item.kvSlot.toNat * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset) + BitVec.ofNat 64 k) →
        s3.cpu.mem.read8 a = s2.cpu.mem.read8 a) →
      s3.cpu.os = s2.cpu.os →
      s3.dev = s2.dev →
      s3.cpu.readReg64 (.gpr 16#5) = BitVec.ofNat 64 item.kvSlot.toNat →
      s3.cpu.readReg64 (.gpr 17#5) = shmBase + BitVec.ofNat 64 (item.kvSlot.toNat * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset) →
      s3.cpu.readReg64 (.gpr 18#5) = BitVec.ofNat 64 item.pos.toNat →
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → s3.cpu.readReg64 (.gpr r) = s2.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s3 tr2) :
    VaneServerStepReachesTrace .h17 done s2 tr2 := by
  let slotIdx := item.kvSlot.toNat
  let pos := item.pos.toNat
  let shmOutAddr := shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset)
  have hOrd := llmBss_chain_order P.L
  have hReqGe := P.L.bssBounds.reqBuf_ge_decode
  have h2code := h2mem.codeLoaded
  have hShmEq : P.L.bundle.shmLayout = llmShmSlotLayout spec.maxSlots spec.topK := by
    rw [← P.L.shmLayout_eq]; exact P.shmEqSpec
  have hMaxSlotsLt := specValid_maxSlotsLt P.specValid
  have hTIV : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl
  have hShmTotLt := P.hShmTotalLe
  have hShmOutFit := shmOutFit_of_slot P (slotIdx := slotIdx) hSlotLt
  have hOutMod8 : P.L.bundle.shmLayout.outBytes % 8 = 0 := by
    rw [hShmEq]; unfold llmShmSlotLayout; dsimp only
    have h := alignUp64_mod (LLM_SHM_HEADER_BYTES + LLM_TOPK_ENTRY_BYTES * spec.topK); omega
  have h8q : 8 * (P.L.bundle.shmLayout.outBytes / 8) = P.L.bundle.shmLayout.outBytes := by omega
  have hItemShl4 : (BitVec.ofNat 64 itemIdx) <<< 4 = BitVec.ofNat 64 (16 * itemIdx) := bv64_shl_nat (by omega)
  have hZextU32 : ∀ x : UInt32, x.toBitVec.zeroExtend 64 = BitVec.ofNat 64 x.toNat := fun x => by
    apply BitVec.eq_of_toNat_eq
    have hxLt : x.toNat < 2 ^ 32 := x.toBitVec.isLt
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]
  have hCfg6_2 := llmCfg_bss_at h2mem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg11_2 := llmCfg_at h2mem 11 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg12_2 := llmCfg_at h2mem 12 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg13_2 := llmCfg_at h2mem 13 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  refine ls_ldr64 398 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
    (llmBssAddr P.L P.L.bundle.bss.reqBufOff) h2r h2pc h2code
    (by rw [h2_x19]) hCfg6_2.1 hCfg6_2.2.1 ?_
  refine ls_addImm 399 .x9 .x9 32#12 false (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32))
    (by simp [h2r]) rfl h2code
    (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          show (9#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          show BitVec.zeroExtend 64 32#12 = BitVec.ofNat 64 32 from rfl]
        exact llmBssAddr_add P.L _ 32) ?_
  refine ls_addRegLsl 400 .x9 .x9 (.gpr 24#5) 4 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx))
    (by simp [h2r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr, h2_x24, hItemShl4, llmBssAddr_add]) ?_
  refine ls_ldr32 401 (.gpr 16#5) .x9 0#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx))
    item.kvSlot.toBitVec (by simp [h2r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr]) (llmBss_canRead h2mem (by omega)) h2_itemSlot ?_
  refine ls_ldr32 402 (.gpr 18#5) .x9 4#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx + 4))
    item.pos.toBitVec (by simp [h2r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr, llmBssAddr_add]) (llmBss_canRead h2mem (by omega)) h2_itemPos ?_
  apply srv_with_state; intro s2a hs2a
  have h2a_mem : s2a.cpu.mem = s2.cpu.mem := by rw [hs2a]; rfl
  have h2a_os : s2a.cpu.os = s2.cpu.os := by rw [hs2a]; rfl
  have h2a_dev : s2a.dev = s2.dev := by rw [hs2a]
  have h2ar : s2a.cpu.status = .Running := by rw [hs2a]; simp [h2r]
  have h2a_x16 : s2a.cpu.readReg64 (.gpr 16#5) = BitVec.ofNat 64 slotIdx := by
    rw [hs2a]; simp [readReg64_writeReg64_gpr, hZextU32, slotIdx]
  have h2a_x18 : s2a.cpu.readReg64 (.gpr 18#5) = BitVec.ofNat 64 pos := by
    rw [hs2a]; simp [readReg64_writeReg64_gpr, hZextU32, pos]
  have h2a_reg : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → s2a.cpu.readReg64 (.gpr r) = s2.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => by
    have hne : ∀ k, k < 19 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
      subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
    have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
    rw [hs2a]; simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31,
      beq_false_of_ne (hne 18 (by omega) (by omega)), beq_false_of_ne (hne 16 (by omega) (by omega)),
      beq_false_of_ne (hne 9 (by omega) (by omega)), Bool.false_eq_true, ↓reduceIte]
  refine ls_ldr64 403 .x0 (.gpr 19#5) 0x58#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x58#64)
    (BitVec.ofNat 64 P.L.bundle.shmLayout.slotStride) h2ar (by rw [hs2a]; rfl) (h2a_mem ▸ h2code)
    (by rw [h2a_reg 19#5 (by decide) (by decide), h2_x19]) (h2a_mem ▸ hCfg11_2.1) (h2a_mem ▸ hCfg11_2.2.1) ?_
  refine ls_mul 404 (.gpr 17#5) (.gpr 16#5) .x0 (BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride))
    (by simp [h2ar]) rfl (h2a_mem ▸ h2code)
    (by simp [readReg64_writeReg64_gpr, h2a_x16, bv64_mul_nat (a := slotIdx) (b := P.L.bundle.shmLayout.slotStride) (by omega)]) ?_
  refine ls_addRegLsl 405 (.gpr 17#5) (.gpr 17#5) (.gpr 28#5) 0
    (shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride)) (by simp [h2ar]) rfl (h2a_mem ▸ h2code)
    (by simp [readReg64_writeReg64_gpr, h2a_reg 28#5 (by decide) (by decide), h2_x28, BitVec.shiftLeft_zero, BitVec.add_comm]) ?_
  refine ls_ldr64 406 .x0 (.gpr 19#5) 0x60#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x60#64)
    (BitVec.ofNat 64 P.L.bundle.shmLayout.outOffset) (by simp [h2ar]) rfl (h2a_mem ▸ h2code)
    (by simp [readReg64_writeReg64_gpr, h2a_reg 19#5 (by decide) (by decide), h2_x19])
    (h2a_mem ▸ hCfg12_2.1) (h2a_mem ▸ hCfg12_2.2.1) ?_
  refine ls_addRegLsl 407 (.gpr 17#5) (.gpr 17#5) .x0 0 shmOutAddr (by simp [h2ar]) rfl (h2a_mem ▸ h2code)
    (by simp [readReg64_writeReg64_gpr, shmOutAddr, BitVec.shiftLeft_zero, bv64_add_ofNat_eq]) ?_
  refine ls_movReg 408 .x0 (.gpr 17#5) shmOutAddr (by simp [h2ar]) rfl (h2a_mem ▸ h2code)
    (by simp [readReg64_writeReg64_gpr]) ?_
  refine ls_ldr64 409 .x1 (.gpr 19#5) 0x68#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x68#64)
    (BitVec.ofNat 64 P.L.bundle.shmLayout.outBytes) (by simp [h2ar]) rfl (h2a_mem ▸ h2code)
    (by simp [readReg64_writeReg64_gpr, h2a_reg 19#5 (by decide) (by decide), h2_x19])
    (h2a_mem ▸ hCfg13_2.1) (h2a_mem ▸ hCfg13_2.2.1) ?_
  refine ls_bl 410 527 0x1d4#64 (by simp [h2ar]) rfl (h2a_mem ▸ h2code) ?_
  apply srv_with_state; intro s2b hs2b
  have h2b_mem : s2b.cpu.mem = s2.cpu.mem := by rw [hs2b, ← h2a_mem]; rfl
  have h2b_os : s2b.cpu.os = s2.cpu.os := by rw [hs2b, ← h2a_os]; rfl
  have h2b_dev : s2b.dev = s2.dev := by rw [hs2b, ← h2a_dev]
  refine fn_memzero8_spec (P.L.bundle.shmLayout.outBytes / 8) (dst := shmOutAddr) (retPc := pcAt 411)
    (by omega) (by rw [hs2b]; simp [h2ar]) (by rw [hs2b]; rfl) (h2b_mem ▸ h2code)
    (by rw [hs2b]; simp [readReg64_writeReg64_gpr]) (by rw [hs2b]; simp [readReg64_writeReg64_gpr, h8q])
    (by rw [hs2b]; simp [readReg64_writeReg64_gpr]) (by rw [h2b_mem, h8q]; exact h2shm.canWrite_shm hShmOutFit) ?_
  intro s3 h3r h3pc hf3' hShmZero3 hOut3' hos3' hdev3' h3reg
  refine hcont s3 h3r h3pc (h2b_mem ▸ hf3') (fun k hk => hShmZero3 k (by omega))
    (fun a ha => (hOut3' a (fun k hk => ha k (by omega))).trans (by rw [h2b_mem]))
    (hos3'.trans h2b_os) (hdev3'.trans h2b_dev)
    (by rw [h3reg 16#5 (by decide) (by decide), hs2b]; simp [readReg64_writeReg64_gpr, h2a_x16, slotIdx])
    (by rw [h3reg 17#5 (by decide) (by decide), hs2b]; simp [readReg64_writeReg64_gpr, shmOutAddr, slotIdx])
    (by rw [h3reg 18#5 (by decide) (by decide), hs2b]; simp [readReg64_writeReg64_gpr, h2a_x18, pos]) ?_
  intro r hr1 hr2
  have hne : ∀ k, k < 19 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
    subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
  have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
  have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
  rw [h3reg r (hne 0 (by omega) (by omega)) (hne 1 (by omega) (by omega)), hs2b]
  simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hne30,
    beq_false_of_ne (hne 17 (by omega) (by omega)), beq_false_of_ne (hne 1 (by omega) (by omega)),
    beq_false_of_ne (hne 0 (by omega) (by omega)), Bool.false_eq_true, ↓reduceIte]
  exact h2a_reg r hr1 hr2

private theorem dec_write_shm_ok_bytes {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {m3 m5 : Arm64.Memory} {shmOutAddr : BitVec 64}
    {entries : Array TopKEntry} {finalAcc : List (UInt16 × TopKEntry)}
    (hOutLeTot : P.L.bundle.shmLayout.outBytes ≤ P.L.bundle.shmLayout.totalSize)
    (hEntSz : entries.size = spec.topK)
    (hAccLen : finalAcc.length = spec.topK)
    (hEntEq : entries = (finalAcc.map Prod.snd).toArray)
    (hShmZero3 : ∀ k < P.L.bundle.shmLayout.outBytes, m3.read8 (shmOutAddr + BitVec.ofNat 64 k) = 0#8)
    (hCopy5 : ∀ i (hi : i < spec.topK),
      let e := (finalAcc[i]'(hAccLen.symm ▸ hi)).2
      m5.read32 (shmOutAddr + 16#64 + BitVec.ofNat 64 (8 * i)) = e.tokenId.toBitVec ∧
      m5.read16 (shmOutAddr + 16#64 + BitVec.ofNat 64 (8 * i + 4)) = e.logitFp16.toBitVec ∧
      m5.read16 (shmOutAddr + 16#64 + BitVec.ofNat 64 (8 * i + 6)) = 0#16)
    (hOut5 : ∀ a, (∀ j < 8 * spec.topK, a ≠ shmOutAddr + 16#64 + BitVec.ofNat 64 j) →
      m5.read8 a = (m3.write32 (shmOutAddr + 4#64) (BitVec.ofNat 32 spec.topK)).read8 a) :
    m5.readBytes shmOutAddr P.L.bundle.shmLayout.outBytes = encodeSlotTopKBytes spec.topK (.ok entries) := by
  have hShmEq : P.L.bundle.shmLayout = llmShmSlotLayout spec.maxSlots spec.topK := by
    rw [← P.L.shmLayout_eq]; exact P.shmEqSpec
  have hVocabLt := specValid_vocabLt P.specValid
  have hTopKLe := specValid_topKLeVocab P.specValid
  have hTIV : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl
  have hShmTotLt := P.hShmTotalLe
  have hOutGeRaw : 16 + 8 * spec.topK ≤ P.L.bundle.shmLayout.outBytes := by
    rw [hShmEq]; unfold llmShmSlotLayout; dsimp only
    exact alignUp64_ge (LLM_SHM_HEADER_BYTES + LLM_TOPK_ENTRY_BYTES * spec.topK)
  have hOutEq : P.L.bundle.shmLayout.outBytes = alignUp64 (LLM_SHM_HEADER_BYTES + LLM_TOPK_ENTRY_BYTES * spec.topK) := by
    rw [hShmEq]; rfl
  have hShmAdd : ∀ a b : Nat, shmOutAddr + BitVec.ofNat 64 a + BitVec.ofNat 64 b = shmOutAddr + BitVec.ofNat 64 (a + b) :=
    fun a b => bv64_add_ofNat_eq shmOutAddr a b
  have hShmOffNe : ∀ a b : Nat, a < 2 ^ 64 → b < 2 ^ 64 → a ≠ b →
      shmOutAddr + BitVec.ofNat 64 a ≠ shmOutAddr + BitVec.ofNat 64 b :=
    fun a b ha hb hne => bv64_add_ne_of_lt (base := shmOutAddr) ha hb hne
  have hZeroNot4 : ∀ k < P.L.bundle.shmLayout.outBytes, (k < 4 ∨ (8 ≤ k ∧ k < 16) ∨ 16 + 8 * spec.topK ≤ k) →
      m5.read8 (shmOutAddr + BitVec.ofNat 64 k) = 0#8 := fun k hk hRange => by
    rw [hOut5 _ (fun j hj => by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hShmAdd]; exact hShmOffNe k (16 + j) (by omega) (by omega) (by omega)),
        read8_write32_ne _ _ (fun j hj => by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, hShmAdd]; exact hShmOffNe k (4 + j) (by omega) (by omega) (by omega))]
    exact hShmZero3 k hk
  rw [hOutEq]
  refine shmOut_ok_bytes_eq (m := m5) (shmOutPtr := shmOutAddr) (topK := spec.topK) (entries := entries)
    hEntSz ?_ ?_ ?_ ?_ ?_ ?_
  · unfold Mem.read32
    have hb : ∀ k < 4, m5.read8 (shmOutAddr + BitVec.ofNat 64 k) = 0#8 := fun k hk => hZeroNot4 k (by omega) (Or.inl hk)
    rw [show shmOutAddr + 0#64 = shmOutAddr + BitVec.ofNat 64 0 from rfl, hb 0 (by omega),
        show shmOutAddr + 1#64 = shmOutAddr + BitVec.ofNat 64 1 from rfl, hb 1 (by omega),
        show shmOutAddr + 2#64 = shmOutAddr + BitVec.ofNat 64 2 from rfl, hb 2 (by omega),
        show shmOutAddr + 3#64 = shmOutAddr + BitVec.ofNat 64 3 from rfl, hb 3 (by omega)]; rfl
  · refine (read32_eq_of_read8 (m2 := m3.write32 (shmOutAddr + 4#64) (BitVec.ofNat 32 spec.topK)) fun k hk => ?_).trans (by
      rw [read32_write32_self]; apply BitVec.eq_of_toNat_eq
      simp [Nat.mod_eq_of_lt (by omega : spec.topK < 2 ^ 32)])
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, hShmAdd 4 k,
        hOut5 _ (fun j hj => by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hShmAdd]; exact hShmOffNe (4 + k) (16 + j) (by omega) (by omega) (by omega)),
        ← hShmAdd 4 k]
  · unfold Mem.read32
    have hb : ∀ k < 4, m5.read8 (shmOutAddr + 8#64 + BitVec.ofNat 64 k) = 0#8 := fun k hk => by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hShmAdd 8 k]; exact hZeroNot4 (8 + k) (by omega) (Or.inr (Or.inl (by omega)))
    rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]; rfl
  · unfold Mem.read32
    have hb : ∀ k < 4, m5.read8 (shmOutAddr + 12#64 + BitVec.ofNat 64 k) = 0#8 := fun k hk => by
      rw [show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, hShmAdd 12 k]; exact hZeroNot4 (12 + k) (by omega) (Or.inr (Or.inl (by omega)))
    rw [hb 0 (by omega), hb 1 (by omega), hb 2 (by omega), hb 3 (by omega)]; rfl
  · intro i hi
    have hC := hCopy5 i hi
    have hEntI : entries[i]'(hEntSz.symm ▸ hi) = (finalAcc[i]'(hAccLen.symm ▸ hi)).2 := by simp [hEntEq]
    rw [hEntI]
    have hA : ∀ c : Nat, shmOutAddr + BitVec.ofNat 64 (16 + 8 * i + c) = shmOutAddr + 16#64 + BitVec.ofNat 64 (8 * i + c) := fun c => by
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hShmAdd]; congr 2; omega
    have hA0 : shmOutAddr + BitVec.ofNat 64 (16 + 8 * i) = shmOutAddr + 16#64 + BitVec.ofNat 64 (8 * i) := by simpa [Nat.add_zero] using hA 0
    exact ⟨by simpa [hA0] using hC.1, by simpa [hA 4] using hC.2.1, by simpa [hA 6] using hC.2.2⟩
  · intro k hk1 hk2
    have hkOut : k < P.L.bundle.shmLayout.outBytes := by rw [hOutEq]; exact hk2
    have hHdr16 : LLM_SHM_HEADER_BYTES = 16 := rfl
    have hEnt8 : LLM_TOPK_ENTRY_BYTES = 8 := rfl
    exact hZeroNot4 k hkOut (Or.inr (Or.inr (by omega)))

private theorem dec_write_shm_copy_phase {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {wBase shmBase : BitVec 64} {slotIdx : Nat}
    {entries : Array TopKEntry} {finalAcc : List (UInt16 × TopKEntry)}
    {s3 : VaneState} {tr2 : List VaneEffect}
    (hSlotLt : slotIdx < spec.maxSlots)
    (hEntSz : entries.size = spec.topK) (hAccLen : finalAcc.length = spec.topK)
    (hEntEq : entries = (finalAcc.map Prod.snd).toArray)
    (h3r : s3.cpu.status = .Running) (h3pc : s3.cpu.pc = pcAt 411)
    (h3mem : LlmMemOk P.L ctx s3.cpu.mem)
    (h3shm : LlmShmMappedOk P.L s3.cpu.mem wBase srv.bundleBytes.size shmBase P.L.bundle.shmLayout.totalSize)
    (hBuf3 : TopKBufMatches s3.cpu.mem (llmBssAddr P.L P.L.bundle.bss.topKBufOff) finalAcc)
    (hShmZero3 : ∀ k < P.L.bundle.shmLayout.outBytes,
      s3.cpu.mem.read8 (shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset) + BitVec.ofNat 64 k) = 0#8)
    (h3_x17 : s3.cpu.readReg64 (.gpr 17#5) = shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset))
    (h3_x19 : s3.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (hcont : ∀ s5,
      s5.cpu.status = .Running →
      s5.cpu.pc = pcAt 424 →
      MemFramePreserved s3.cpu.mem s5.cpu.mem →
      s5.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset))
        P.L.bundle.shmLayout.outBytes = encodeSlotTopKBytes spec.topK (.ok entries) →
      (∀ a, (∀ k < P.L.bundle.shmLayout.outBytes,
        a ≠ shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset) + BitVec.ofNat 64 k) →
        s5.cpu.mem.read8 a = s3.cpu.mem.read8 a) →
      s5.cpu.os = s3.cpu.os →
      s5.dev = s3.dev →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s5.cpu.readReg64 (.gpr r) = s3.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s5 tr2) :
    VaneServerStepReachesTrace .h17 done s3 tr2 := by
  let shmOutAddr := shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset)
  have hOrd := llmBss_chain_order P.L
  have hTopKGe := P.L.bssBounds.topKBuf_ge
  have hShmEq : P.L.bundle.shmLayout = llmShmSlotLayout spec.maxSlots spec.topK := by
    rw [← P.L.shmLayout_eq]; exact P.shmEqSpec
  have hShmOutFit := shmOutFit_of_slot P (slotIdx := slotIdx) hSlotLt
  have hOutGeRaw : 16 + 8 * spec.topK ≤ P.L.bundle.shmLayout.outBytes := by
    rw [hShmEq]; unfold llmShmSlotLayout; dsimp only
    exact alignUp64_ge (LLM_SHM_HEADER_BYTES + LLM_TOPK_ENTRY_BYTES * spec.topK)
  have hVocabLt := specValid_vocabLt P.specValid
  have hTopKLe := specValid_topKLeVocab P.specValid
  have hTIV : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl
  have hShmTotLt := P.hShmTotalLe
  have h3code := h3mem.codeLoaded
  have hCfg16_3 := llmCfg_at h3mem 16 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg10_3 := llmCfg_bss_at h3mem 10 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hcwS4 : s3.cpu.mem.canWrite (shmOutAddr + 4#64) 4 = true := by
    rw [show shmOutAddr + 4#64 = shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset + 4) by
      dsimp only [shmOutAddr]; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat_eq]]
    exact h3shm.canWrite_shm (by omega)
  refine ls_ldr64 411 .x10 (.gpr 19#5) 0x80#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x80#64)
    (BitVec.ofNat 64 spec.topK) h3r h3pc h3code (by rw [h3_x19]) hCfg16_3.1 hCfg16_3.2.1 ?_
  refine ls_str32 412 .x10 (.gpr 17#5) 4#64 (shmOutAddr + 4#64) (BitVec.ofNat 32 spec.topK)
    (by simp [h3r]) rfl h3code (by simp [readReg64_writeReg64_gpr, h3_x17, shmOutAddr])
    (by simp [readReg64_writeReg64_gpr]) hcwS4 ?_
  have hf4 := memFramePreserved_write32 (m := s3.cpu.mem) (addr := shmOutAddr + 4#64) (BitVec.ofNat 32 spec.topK) hcwS4
  have h4mem := llmMemOk_of_frame h3mem hf4
  have h4code := h4mem.codeLoaded
  have h4shm := llmShmMappedOk_of_frame h3shm hf4
  have hCfg10_4 := hCfg10_3.of_frame hf4
  refine ls_ldr64 413 .x11 (.gpr 19#5) 0x50#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x50#64)
    (llmBssAddr P.L P.L.bundle.bss.topKBufOff) (by simp [h3r]) rfl h4code
    (by simp [readReg64_writeReg64_gpr, h3_x19]) hCfg10_4.1 hCfg10_4.2.1 ?_
  refine ls_addImm 414 .x12 (.gpr 17#5) 16#12 false (shmOutAddr + 16#64) (by simp [h3r]) rfl h4code
    (by simp [readReg64_writeReg64_gpr, h3_x17, shmOutAddr]) ?_
  have h4_buf : TopKBufMatches (s3.cpu.mem.write32 (shmOutAddr + 4#64) (BitVec.ofNat 32 spec.topK))
      (llmBssAddr P.L P.L.bundle.bss.topKBufOff) finalAcc := by
    intro i hi
    refine topKSlotAt_of_read8_eq (fun k hk => ?_) (hBuf3 i hi)
    rw [llmBssAddr_add, llmBssAddr_add,
        read8_write32_ne _ _ (fun j hj => by
          dsimp only [shmOutAddr]; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat_eq, bv64_add_ofNat_eq]
          exact llmBss_addr_ne_shm h3shm (by omega) (by omega))]
  have h4_zero : ∀ j < 8 * spec.topK,
      (s3.cpu.mem.write32 (shmOutAddr + 4#64) (BitVec.ofNat 32 spec.topK)).read8 (shmOutAddr + 16#64 + BitVec.ofNat 64 j) = 0#8 := fun j hj => by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_add_ofNat_eq shmOutAddr 16 j,
        read8_write32_ne _ _ (fun b hb => by
          rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat_eq shmOutAddr 4 b]
          exact bv64_add_ne_of_lt (base := shmOutAddr) (by omega) (by omega) (by omega))]
    exact hShmZero3 (16 + j) (by omega)
  apply srv_with_state; intro s4b hs4b
  have h4b_mem : s4b.cpu.mem = s3.cpu.mem.write32 (shmOutAddr + 4#64) (BitVec.ofNat 32 spec.topK) := by rw [hs4b]; rfl
  have h4b_os : s4b.cpu.os = s3.cpu.os := by rw [hs4b]; rfl
  have h4b_dev : s4b.dev = s3.dev := by rw [hs4b]
  refine dec_copy_topk_loop_run spec.topK
    (srcAddr := llmBssAddr P.L P.L.bundle.bss.topKBufOff) (dstAddr := shmOutAddr + 16#64)
    (acc := finalAcc) hAccLen (by omega) (by omega)
    (fun i hi j hj => by
      rw [llmBssAddr_add]; dsimp only [shmOutAddr]
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_add_ofNat_eq, bv64_add_ofNat_eq]
      exact llmBss_addr_ne_shm h3shm (by omega) (by omega))
    (by rw [hs4b]; simp [h3r]) (by rw [hs4b]; rfl) (h4b_mem ▸ h4code)
    (by rw [hs4b]; simp [readReg64_writeReg64_gpr]) (by rw [hs4b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs4b]; simp [readReg64_writeReg64_gpr])
    (by rw [h4b_mem]; exact llmBss_canRead h4mem (by omega))
    (by rw [h4b_mem, show shmOutAddr + 16#64 = shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset + 16) by
          dsimp only [shmOutAddr]; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_add_ofNat_eq]]
        exact h4shm.canWrite_shm (by omega))
    (by rw [h4b_mem]; exact h4_buf) (by rw [h4b_mem]; exact h4_zero) ?_
  intro s5 h5r h5pc hf5 hCopy5 hOut5 hos5 hdev5 h5reg
  rw [h4b_mem] at hf5 hOut5; rw [h4b_os] at hos5; rw [h4b_dev] at hdev5
  refine hcont s5 h5r h5pc (hf4.trans hf5)
    (dec_write_shm_ok_bytes (by omega) hEntSz hAccLen hEntEq hShmZero3 hCopy5 hOut5)
    (fun a ha => by
      rw [hOut5 a (fun j hj => by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_add_ofNat_eq]; exact ha (16 + j) (by omega)),
          read8_write32_ne _ _ (fun j hj => by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat_eq]; exact ha (4 + j) (by omega))])
    hos5 hdev5 ?_
  intro r hr1 hr2
  rw [h5reg r hr1 hr2, hs4b]
  have hne : ∀ k, k < 16 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
    subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
  have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
  simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31,
    beq_false_of_ne (hne 12 (by omega) (by omega)), beq_false_of_ne (hne 11 (by omega) (by omega)),
    beq_false_of_ne (hne 10 (by omega) (by omega)), Bool.false_eq_true, ↓reduceIte]

private theorem dec_write_shm_finish_phase {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {slotIdx itemIdx pos : Nat} {topTok : UInt32}
    {s5 : VaneState} {tr2 : List VaneEffect}
    (hItemLt : itemIdx < spec.maxSlots) (hSlotLt : slotIdx < spec.maxSlots)
    (h5r : s5.cpu.status = .Running) (h5pc : s5.cpu.pc = pcAt 424)
    (h5mem : LlmMemOk P.L ctx s5.cpu.mem)
    (h5_top0 : s5.cpu.mem.read32 (llmBssAddr P.L P.L.bundle.bss.topKBufOff) = topTok.toBitVec)
    (h5_x16 : s5.cpu.readReg64 (.gpr 16#5) = BitVec.ofNat 64 slotIdx)
    (h5_x18 : s5.cpu.readReg64 (.gpr 18#5) = BitVec.ofNat 64 pos)
    (h5_x19 : s5.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (h5_x24 : s5.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 itemIdx)
    (hcont : ∀ sFin,
      sFin.cpu.status = .Running →
      sFin.cpu.pc = pcAt 475 →
      MemFramePreserved s5.cpu.mem sFin.cpu.mem →
      sFin.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx)) = BitVec.ofNat 64 (pos + 1) →
      sFin.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx)) = topTok.toBitVec →
      (∀ a,
        (∀ k < 8, a ≠ llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx + k)) →
        (∀ k < 4, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx + k)) →
        sFin.cpu.mem.read8 a = s5.cpu.mem.read8 a) →
      sFin.cpu.os = s5.cpu.os →
      sFin.dev = s5.dev →
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → sFin.cpu.readReg64 (.gpr r) = s5.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done sFin tr2) :
    VaneServerStepReachesTrace .h17 done s5 tr2 := by
  have hOrd := llmBss_chain_order P.L
  have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hRespGe := P.L.bssBounds.respBuf_ge
  have hTopKGe := P.L.bssBounds.topKBuf_ge
  have hTopKPos := specValid_topKPos P.specValid
  have hMaxSlotsLt := specValid_maxSlotsLt P.specValid
  have hTIV : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl
  have hItemShl2 : (BitVec.ofNat 64 itemIdx) <<< 2 = BitVec.ofNat 64 (4 * itemIdx) := bv64_shl_nat (by omega)
  have hSlotShl3 : (BitVec.ofNat 64 slotIdx) <<< 3 = BitVec.ofNat 64 (8 * slotIdx) := bv64_shl_nat (by omega)
  have h5code := h5mem.codeLoaded
  have hCfg9_5 := llmCfg_bss_at h5mem 9 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg10_5 := llmCfg_bss_at h5mem 10 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg7_5 := llmCfg_bss_at h5mem 7 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  refine ls_addImm 424 (.gpr 18#5) (.gpr 18#5) 1#12 false (BitVec.ofNat 64 (pos + 1)) h5r h5pc h5code
    (by simp [h5_x18, show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_pack]) ?_
  refine ls_ldr64 425 .x10 (.gpr 19#5) 0x48#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x48#64)
    (llmBssAddr P.L P.L.bundle.bss.slotPosOff) (by simp [h5r]) rfl h5code
    (by simp [readReg64_writeReg64_gpr, h5_x19]) hCfg9_5.1 hCfg9_5.2.1 ?_
  refine ls_addRegLsl 426 .x10 .x10 (.gpr 16#5) 3 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx))
    (by simp [h5r]) rfl h5code (by simp [readReg64_writeReg64_gpr, h5_x16, hSlotShl3, llmBssAddr_add]) ?_
  refine ls_str64 427 (.gpr 18#5) .x10 0#64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx)) (BitVec.ofNat 64 (pos + 1))
    (by simp [h5r]) rfl h5code (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr]) (llmBss_canWrite h5mem (by omega)) ?_
  apply srv_with_state; intro s6 hs6
  have h6_mem : s6.cpu.mem = s5.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx))
      (BitVec.ofNat 64 (pos + 1)) := by rw [hs6]; rfl
  have h6r : s6.cpu.status = .Running := by rw [hs6]; simp [h5r]
  have h6_reg : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → s6.cpu.readReg64 (.gpr r) = s5.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => by
    have hne : ∀ k, k < 19 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
      subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
    have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
    rw [hs6]; simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31,
      beq_false_of_ne (hne 18 (by omega) (by omega)), beq_false_of_ne (hne 10 (by omega) (by omega)),
      Bool.false_eq_true, ↓reduceIte]
  have hf6 := memFramePreserved_write64 (m := s5.cpu.mem) (addr := llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx))
    (BitVec.ofNat 64 (pos + 1)) (llmBss_canWrite h5mem (by omega))
  have h6mem := llmMemOk_of_frame h5mem hf6
  have h6code := h6mem.codeLoaded
  have hCfg10_6 := hCfg10_5.of_frame hf6; have hCfg7_6 := hCfg7_5.of_frame hf6
  have h6_top0 : (s5.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx)) (BitVec.ofNat 64 (pos + 1))).read32
      (llmBssAddr P.L P.L.bundle.bss.topKBufOff) = topTok.toBitVec := by
    rw [← h5_top0]; refine read32_eq_of_read8 fun k hk => ?_
    exact read8_write64_ne _ _ fun j hj => by rw [llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
  refine ls_ldr64 428 .x10 (.gpr 19#5) 0x50#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x50#64)
    (llmBssAddr P.L P.L.bundle.bss.topKBufOff) h6r (by rw [hs6]; rfl) (h6_mem ▸ h6code)
    (by rw [h6_reg 19#5 (by decide) (by decide), h5_x19]) (h6_mem ▸ hCfg10_6.1) (h6_mem ▸ hCfg10_6.2.1) ?_
  refine ls_ldr32 429 .x11 .x10 0#64 (llmBssAddr P.L P.L.bundle.bss.topKBufOff) topTok.toBitVec
    (by simp [h6r]) rfl (h6_mem ▸ h6code) (by simp [readReg64_writeReg64_gpr])
    (h6_mem ▸ llmBss_canRead h6mem (by omega)) (h6_mem ▸ h6_top0) ?_
  refine ls_ldr64 430 .x12 (.gpr 19#5) 0x38#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x38#64)
    (llmBssAddr P.L P.L.bundle.bss.respBufOff) (by simp [h6r]) rfl (h6_mem ▸ h6code)
    (by simp [readReg64_writeReg64_gpr, h6_reg 19#5 (by decide) (by decide), h5_x19])
    (h6_mem ▸ hCfg7_6.1) (h6_mem ▸ hCfg7_6.2.1) ?_
  refine ls_addImm 431 .x12 .x12 20#12 false (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20))
    (by simp [h6r]) rfl (h6_mem ▸ h6code)
    (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          show (12#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          show BitVec.zeroExtend 64 20#12 = BitVec.ofNat 64 20 from rfl]
        exact llmBssAddr_add P.L _ 20) ?_
  refine ls_addRegLsl 432 .x12 .x12 (.gpr 24#5) 2 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx))
    (by simp [h6r]) rfl (h6_mem ▸ h6code)
    (by simp [readReg64_writeReg64_gpr, h6_reg 24#5 (by decide) (by decide), h5_x24, hItemShl2, llmBssAddr_add]) ?_
  refine ls_str32 433 .x11 .x12 0#64 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx)) topTok.toBitVec
    (by simp [h6r]) rfl (h6_mem ▸ h6code) (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr]) (h6_mem ▸ llmBss_canWrite h6mem (by omega)) ?_
  have hf7 := memFramePreserved_write32 (m := s5.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx)) (BitVec.ofNat 64 (pos + 1)))
    (addr := llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx)) topTok.toBitVec (llmBss_canWrite h6mem (by omega))
  refine ls_b 434 475 0xa4#64 (by simp [h6r]) rfl (h6_mem ▸ hf7.codeLoaded h6code) ?_
  apply srv_with_state; intro sFin hsFin
  have hFinMem : sFin.cpu.mem = (s5.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx))
      (BitVec.ofNat 64 (pos + 1))).write32 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx)) topTok.toBitVec := by
    rw [hsFin, ← h6_mem]; rfl
  refine hcont sFin (by rw [hsFin]; simp [h6r]) (by rw [hsFin]; rfl) (hf6.trans (hFinMem ▸ hf7))
    (by
      rw [hFinMem]
      refine (read64_eq_of_read8 (m2 := s5.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx)) (BitVec.ofNat 64 (pos + 1))) fun k hk => ?_).trans (read64_write64_self _ _ _)
      exact read8_write32_ne _ _ fun j hj => by rw [llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
    (by rw [hFinMem, read32_write32_self])
    (fun a haPos haResp => by
      rw [hFinMem,
          read8_write32_ne _ _ (fun k hk => by rw [llmBssAddr_add]; exact haResp k hk),
          read8_write64_ne _ _ (fun k hk => by rw [llmBssAddr_add]; exact haPos k hk)])
    (by rw [hsFin, hs6]; rfl) (by rw [hsFin, hs6]) ?_
  intro r hr1 hr2
  have hne : ∀ k, k < 19 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
    subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
  have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
  rw [hsFin]; simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31,
    beq_false_of_ne (hne 12 (by omega) (by omega)), beq_false_of_ne (hne 11 (by omega) (by omega)),
    beq_false_of_ne (hne 10 (by omega) (by omega)), Bool.false_eq_true, ↓reduceIte]
  exact h6_reg r hr1 hr2

private theorem dec_write_shm_post_frames {spec buf srv} {P : CompiledLlmPlan spec buf srv}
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

/-- Steps `398..475` (`dec_lm_loop` succeeded with `entries`): zeroes `SHM_SLOT[slotIdx]`,
    writes OK header + `K` Top-K entries, updates `slotPos[slotIdx] := pos + 1`, writes `topTok`
    to `respBuf[20 + 4 * itemIdx]`, and restores `LlmExecInv` at `pcAt 475`. -/
theorem dec_item_write_shm_ok_398 {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s s2 : VaneState} {tr tr2 : List VaneEffect}
    {wBase shmBase : BitVec 64} {itemIdx batchCount execs2 : Nat}
    {item : DecodeBatchItem}
    {kCache' vCache' : Array (Machine.Surface UInt16)}
    {entries : Array TopKEntry} {finalAcc : List (UInt16 × TopKEntry)}
    (hItemLt : itemIdx < batchCount) (hBatchLe : batchCount ≤ spec.maxSlots)
    (hSlotLt : item.kvSlot.toNat < spec.maxSlots)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hPosLt : item.pos.toNat < spec.ctxLen)
    (hNL : ((item.flags &&& DECODE_FLAG_NO_LOGITS) != 0) = false)
    (hkSz' : kCache'.size = spec.numLayers) (hvSz' : vCache'.size = spec.numLayers)
    (hKvD : ∀ l (hl : l < spec.numLayers),
      SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (kCache'[l]'(hkSz'.symm ▸ hl)) ∧
      SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (vCache'[l]'(hvSz'.symm ▸ hl)) ∧
      SurfaceClean (kCache'[l]'(hkSz'.symm ▸ hl)) ∧
      SurfaceClean (vCache'[l]'(hvSz'.symm ▸ hl)))
    (hx24 : s.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 itemIdx)
    (hx25 : s.cpu.readReg64 (.gpr 25#5) = BitVec.ofNat 64 batchCount)
    (hItemSlot : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx)) = item.kvSlot.toBitVec)
    (hItemPos : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx + 4)) = item.pos.toBitVec)
    (hRunOkBase :
      runDecodeOneToken spec srv.execCounts (σ.slots[item.kvSlot.toNat]'(hinv.slotsSize.symm ▸ hSlotLt))
        item.pos.toNat item.token.toNat ((item.flags &&& DECODE_FLAG_NO_LOGITS) != 0) =
        let topTok : UInt32 := match entries[0]? with | some e => e.tokenId | none => (0 : UInt32)
        some ({ pos := item.pos.toNat + 1, kCache := kCache', vCache := vCache', lastTopK := some (.ok entries) }, topTok, execs2))
    (h2r : s2.cpu.status = .Running) (h2pc : s2.cpu.pc = pcAt 398)
    (hf2Tot : MemFramePreserved s.cpu.mem s2.cpu.mem)
    (h2_unch_s : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ o, P.L.bundle.bss.topKBufOff ≤ o → o < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L o) →
      (∀ o < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + item.kvSlot.toNat * P.L.bundle.bss.kvSlotStride + o)) →
      s2.cpu.mem.read8 a = s.cpu.mem.read8 a)
    (h2Kv : ∀ l (hl : l < spec.numLayers),
      s2.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + item.kvSlot.toNat * P.L.bundle.bss.kvSlotStride +
        (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes = surfaceToBytes (kCache'[l]'(hkSz'.symm ▸ hl)) ∧
      s2.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + item.kvSlot.toNat * P.L.bundle.bss.kvSlotStride +
        (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes = surfaceToBytes (vCache'[l]'(hvSz'.symm ▸ hl)))
    (hos2Tot : s2.cpu.os = s.cpu.os) (hdev2Tot : s2.dev = s.dev)
    (hEx2Tot : accelExecCount tr2 = accelExecCount tr + execs2)
    (hOp2Tot : aneOpenCount tr2 = aneOpenCount tr)
    (hLd2Tot : aneLoadCount tr2 = aneLoadCount tr)
    (hCl2Tot : aneCloseCount tr2 = aneCloseCount tr)
    (h2_reg_eq : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 26#5 → r ≠ 27#5 →
      s2.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hEntSz : entries.size = spec.topK)
    (hAccLen : finalAcc.length = spec.topK)
    (hEntEq : entries = (finalAcc.map Prod.snd).toArray)
    (hBuf2 : TopKBufMatches s2.cpu.mem (llmBssAddr P.L P.L.bundle.bss.topKBufOff) finalAcc)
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
    VaneServerStepReachesTrace .h17 done s2 tr2 := by
  let slotIdx := item.kvSlot.toNat
  let pos := item.pos.toNat
  let shmOutAddr := shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset)
  have hOrd := llmBss_chain_order P.L
  have hReqGe := P.L.bssBounds.reqBuf_ge_decode
  have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hRespGe := P.L.bssBounds.respBuf_ge
  have hTopKGe := P.L.bssBounds.topKBuf_ge
  have hSlotFit := llmBss_kvSlot_fit P.L (slotIdx := slotIdx) hSlotLt
  have hShmOutFit := shmOutFit_of_slot P (slotIdx := slotIdx) hSlotLt
  have hSlotMulEq : slotIdx * P.L.bundle.bss.kvSlotStride = item.kvSlot.toNat * P.L.bundle.bss.kvSlotStride := rfl
  have hShmMulEq : slotIdx * P.L.bundle.shmLayout.slotStride = item.kvSlot.toNat * P.L.bundle.shmLayout.slotStride := rfl
  have hTopKPos := specValid_topKPos P.specValid
  have h2mem := llmMemOk_of_frame hinv.memOk hf2Tot
  have h2shm := llmShmMappedOk_of_frame hinv.shmMapped hf2Tot
  have h2_itemSlot : s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx)) = item.kvSlot.toBitVec := by
    rw [read32_eq_of_read8 (m2 := s.cpu.mem) (fun k hk => by
      rw [llmBssAddr_add]
      exact h2_unch_s _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
        (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
        (fun o ho => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))), hItemSlot]
  have h2_itemPos : s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx + 4)) = item.pos.toBitVec := by
    rw [read32_eq_of_read8 (m2 := s.cpu.mem) (fun k hk => by
      rw [llmBssAddr_add]
      exact h2_unch_s _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
        (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
        (fun o ho => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))), hItemPos]
  -- Phase 1: zero SHM output slice (398..411)
  refine dec_write_shm_zero_phase (by omega) hSlotLt h2r h2pc h2mem h2shm h2_itemSlot h2_itemPos
    (by rw [h2_reg_eq 19#5 (by decide) (by decide) (by decide) (by decide), hinv.x19_eq])
    (by rw [h2_reg_eq 24#5 (by decide) (by decide) (by decide) (by decide), hx24])
    (by rw [h2_reg_eq 28#5 (by decide) (by decide) (by decide) (by decide), hinv.x28_eq]) ?_
  intro s3 h3r h3pc hf3 hShmZero3 hOut3 hos3 hdev3 h3_x16 h3_x17 h3_x18 h3reg
  have h3mem := llmMemOk_of_frame h2mem hf3
  have h3shm := llmShmMappedOk_of_frame h2shm hf3
  have hBuf3 : TopKBufMatches s3.cpu.mem (llmBssAddr P.L P.L.bundle.bss.topKBufOff) finalAcc := by
    intro i hi
    refine topKSlotAt_of_read8_eq (fun k hk => ?_) (hBuf2 i hi)
    rw [llmBssAddr_add, llmBssAddr_add]
    exact hOut3 _ fun j hj => by rw [bv64_add_ofNat_eq]; exact llmBss_addr_ne_shm hinv.shmMapped (by omega) (by omega)
  -- Phase 2: write topK + copy Top-K entries to SHM (411..424)
  refine dec_write_shm_copy_phase hSlotLt hEntSz hAccLen hEntEq h3r h3pc h3mem h3shm hBuf3 hShmZero3 h3_x17
    (by rw [h3reg 19#5 (by decide) (by decide), h2_reg_eq 19#5 (by decide) (by decide) (by decide) (by decide), hinv.x19_eq]) ?_
  intro s5 h5r h5pc hf5 hShmBytes5 hOut5 hos5 hdev5 h5reg
  have h5mem := llmMemOk_of_frame h3mem hf5
  have hTopTok0 : 0 < finalAcc.length := by omega
  let topTok : UInt32 := (finalAcc[0]'hTopTok0).2.tokenId
  have hTopTokEq : (match entries[0]? with | some e => e.tokenId | none => (0 : UInt32)) = topTok := by
    rw [Array.getElem?_eq_getElem (by omega : 0 < entries.size)]; simp [hEntEq, topTok]
  have h5_top0 : s5.cpu.mem.read32 (llmBssAddr P.L P.L.bundle.bss.topKBufOff) = topTok.toBitVec := by
    have h0 := (hBuf3 0 hTopTok0).1; simp only [Nat.mul_zero, BitVec.add_zero] at h0
    rw [← h0]; refine read32_eq_of_read8 fun k hk => ?_
    rw [llmBssAddr_add]
    exact hOut5 _ fun j hj => by rw [bv64_add_ofNat_eq]; exact llmBss_addr_ne_shm hinv.shmMapped (by omega) (by omega)
  -- Phase 3: update slotPos, write topTok to respBuf, jump 475 (424..434 → 475)
  refine dec_write_shm_finish_phase (slotIdx := slotIdx) (itemIdx := itemIdx) (pos := pos) (by omega) hSlotLt h5r h5pc h5mem h5_top0
    (by rw [h5reg 16#5 (by decide) (by decide), h3_x16])
    (by rw [h5reg 18#5 (by decide) (by decide), h3_x18])
    (by rw [h5reg 19#5 (by decide) (by decide), h3reg 19#5 (by decide) (by decide), h2_reg_eq 19#5 (by decide) (by decide) (by decide) (by decide), hinv.x19_eq])
    (by rw [h5reg 24#5 (by decide) (by decide), h3reg 24#5 (by decide) (by decide), h2_reg_eq 24#5 (by decide) (by decide) (by decide) (by decide), hx24]) ?_
  intro sFin hFr hFpc hfFin hPosFin hRespFin hOutFin hosFin hdevFin hFreg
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
    rw [hOutFin a haPos haResp,
        hOut5 a (fun k hk => by rw [bv64_add_ofNat_eq]; exact haShm k hk),
        hOut3 a (fun k hk => by rw [bv64_add_ofNat_eq]; exact haShm k hk),
        h2_unch_s a haLA haTop haKv]
  have hFreg_s : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 26#5 → r ≠ 27#5 →
      sFin.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 hr26 hr27 =>
    (hFreg r hr1 hr2).trans ((h5reg r (by omega) hr2).trans ((h3reg r hr1 hr2).trans (h2_reg_eq r hr1 hr2 hr26 hr27)))
  let slot' : LlmKvSlotState := { pos := pos + 1, kCache := kCache', vCache := vCache', lastTopK := some (.ok entries) }
  have hSlotMatch' : LlmSlotMatchesMem P.L sFin.cpu.mem slotIdx slot' := {
    clean := ⟨hkSz', hvSz', fun l hl => (hKvD l (hkSz' ▸ hl)).2.2.1, fun l hl => (hKvD l (hvSz' ▸ hl)).2.2.2⟩
    kSize := hkSz', vSize := hvSz', posLe := by dsimp only [slot', pos]; omega
    posEq := hPosFin
    kDims := fun l hl => (hKvD l hl).1
    vDims := fun l hl => (hKvD l hl).2.1
    kMem := fun l hl => by
      rw [← (h2Kv l hl).1]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
      intro k hk1 _; have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
      rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
      have hIn := P.L.bssBounds.kvLayerSurface_in_slot slotIdx l hl false
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hIn
      rw [hOutFin _ (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
          hOut5 _ (fun j hj => by rw [bv64_add_ofNat_eq]; exact llmBss_addr_ne_shm hinv.shmMapped (by omega) (by omega)),
          hOut3 _ (fun j hj => by rw [bv64_add_ofNat_eq]; exact llmBss_addr_ne_shm hinv.shmMapped (by omega) (by omega))]
    vMem := fun l hl => by
      rw [← (h2Kv l hl).2]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
      intro k hk1 _; have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
      rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
      have hIn := P.L.bssBounds.kvLayerSurface_in_slot slotIdx l hl true
      simp only [↓reduceIte] at hIn
      rw [hOutFin _ (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
          hOut5 _ (fun j hj => by rw [bv64_add_ofNat_eq]; exact llmBss_addr_ne_shm hinv.shmMapped (by omega) (by omega)),
          hOut3 _ (fun j hj => by rw [bv64_add_ofNat_eq]; exact llmBss_addr_ne_shm hinv.shmMapped (by omega) (by omega))]
  }
  have hShmBytesFin : sFin.cpu.mem.readBytes shmOutAddr P.L.bundle.shmLayout.outBytes =
      encodeSlotTopKBytes spec.topK (.ok entries) := by
    rw [← hShmBytes5]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
    intro k hk1 _; have hk : k < P.L.bundle.shmLayout.outBytes := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk]; dsimp only [shmOutAddr]; rw [bv64_add_ofNat_eq]
    exact hOutFin _ (fun j hj => (llmBss_addr_ne_shm hinv.shmMapped (by omega) (by omega)).symm)
      (fun j hj => (llmBss_addr_ne_shm hinv.shmMapped (by omega) (by omega)).symm)
  have hInvFin := dec_item_mkInvAfter hItemLt hBatchLe hSlotLt hinv hFr
    (hf2Tot.trans (hf3.trans (hf5.trans hfFin)))
    (hosFin.trans (hos5.trans (hos3.trans hos2Tot)))
    (hdevFin.trans (hdev5.trans (hdev3.trans hdev2Tot)))
    (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hFreg_s _ (by decide) (by decide) (by decide) (by decide))
    hUnchTot hSlotMatch'
  obtain ⟨hShmUnch, hReqUnch, hRespUnch⟩ := dec_write_shm_post_frames hItemLt hBatchLe hSlotLt hinv.shmMapped hUnchTot
  have hRunOk : runDecodeOneToken spec srv.execCounts (σ.slots[slotIdx]'(hinv.slotsSize.symm ▸ hSlotLt))
      pos item.token.toNat ((item.flags &&& DECODE_FLAG_NO_LOGITS) != 0) = some (slot', topTok, execs2) := by
    rw [hRunOkBase]; dsimp only; rw [hTopTokEq]
  refine hcont slot' topTok execs2 sFin tr2 hRunOk hInvFin hFpc
    (by rw [hFreg_s 24#5 (by decide) (by decide) (by decide) (by decide), hx24])
    (by rw [hFreg_s 25#5 (by decide) (by decide) (by decide) (by decide), hx25])
    hRespFin
    (by dsimp only [slot']; rw [ite_eq_left_iff.mpr fun h => absurd (Or.inl (by simp [hNL])) h]; exact hShmBytesFin)
    (by
      have hNotNL : ¬(((item.flags &&& DECODE_FLAG_NO_LOGITS) != 0) = true ∧ topTok ≠ TOKEN_INVALID) := fun h => by
        rw [hNL] at h; exact Bool.false_ne_true h.1
      rw [ite_eq_right_iff.mpr fun h => absurd h hNotNL]; exact hShmUnch)
    hReqUnch hRespUnch
    (hosFin.trans (hos5.trans (hos3.trans hos2Tot)))
    (hdevFin.trans (hdev5.trans (hdev3.trans hdev2Tot)))
    hEx2Tot hOp2Tot hLd2Tot hCl2Tot

private theorem dec_lmhead_init_phase {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {sL : VaneState} {trL : List VaneEffect}
    (hLr : sL.cpu.status = .Running) (hLpc : sL.cpu.pc = pcAt 371)
    (hLmem : LlmMemOk P.L ctx sL.cpu.mem)
    (hL_x19 : sL.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (hcont : ∀ sM,
      sM.cpu.status = .Running →
      sM.cpu.pc = pcAt 382 →
      MemFramePreserved sL.cpu.mem sM.cpu.mem →
      TopKBufMatches sM.cpu.mem (llmBssAddr P.L P.L.bundle.bss.topKBufOff) (initTopKAcc spec.topK) →
      (∀ a, (∀ j < 8 * spec.topK, a ≠ llmBssAddr P.L (P.L.bundle.bss.topKBufOff + j)) →
        sM.cpu.mem.read8 a = sL.cpu.mem.read8 a) →
      sM.cpu.os = sL.cpu.os →
      sM.dev = sL.dev →
      sM.cpu.readReg64 (.gpr 16#5) = 0#64 →
      sM.cpu.readReg64 (.gpr 17#5) = llmRodataAddr P.L.lmTableOff →
      (∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat ≤ 28 → sM.cpu.readReg64 (.gpr r) = sL.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done sM trL) :
    VaneServerStepReachesTrace .h17 done sL trL := by
  have hOrd := llmBss_chain_order P.L
  have hTopKGe := P.L.bssBounds.topKBuf_ge
  have hVocabLt := specValid_vocabLt P.specValid
  have hTopKLe := specValid_topKLeVocab P.specValid
  have hTIV : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl
  have hLcode := hLmem.codeLoaded
  have hCfg10 := llmCfg_bss_at hLmem 10 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg16 := llmCfg_at hLmem 16 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  refine ls_ldr64 371 .x10 (.gpr 19#5) 0x50#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x50#64)
    (llmBssAddr P.L P.L.bundle.bss.topKBufOff) hLr hLpc hLcode
    (by rw [hL_x19]) hCfg10.1 hCfg10.2.1 ?_
  refine ls_ldr64 372 .x11 (.gpr 19#5) 0x80#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x80#64)
    (BitVec.ofNat 64 spec.topK) (by simp [hLr]) rfl hLcode
    (by simp [readReg64_writeReg64_gpr, hL_x19]) hCfg16.1 hCfg16.2.1 ?_
  refine ls_movn 373 .x12 0#16 0 0xffffffffffffffff#64 (by simp [hLr]) rfl hLcode ?_
  apply srv_with_state; intro sLb hsLb
  have hLb_mem : sLb.cpu.mem = sL.cpu.mem := by rw [hsLb]; rfl
  have hLb_os : sLb.cpu.os = sL.cpu.os := by rw [hsLb]; rfl
  have hLb_dev : sLb.dev = sL.dev := by rw [hsLb]
  refine dec_init_topk_loop_run spec.topK (bufAddr := llmBssAddr P.L P.L.bundle.bss.topKBufOff)
    (by omega) (by omega) (by rw [hsLb]; simp [hLr]) (by rw [hsLb]; rfl) (hLb_mem ▸ hLcode)
    (by rw [hsLb]; simp [readReg64_writeReg64_gpr])
    (by rw [hsLb]; simp [readReg64_writeReg64_gpr])
    (by rw [hsLb]; simp [readReg64_writeReg64_gpr])
    (by rw [hLb_mem]; exact llmBss_canWrite hLmem (by omega)) ?_
  intro sI hIr hIpc hfI' hBufI hOutI' hosI' hdevI' hIreg
  have hfI : MemFramePreserved sL.cpu.mem sI.cpu.mem := hLb_mem ▸ hfI'
  have hImem := llmMemOk_of_frame hLmem hfI
  have hIcode := hImem.codeLoaded
  have hI_reg : ∀ r : BitVec 5, 18 ≤ r.toNat → r.toNat ≤ 28 → sI.cpu.readReg64 (.gpr r) = sL.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => by
    rw [hIreg r (by omega) hr2, hsLb]
    have hne : ∀ k, k < 16 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
      subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
    have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
    simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31,
      beq_false_of_ne (hne 12 (by omega) (by omega)), beq_false_of_ne (hne 11 (by omega) (by omega)),
      beq_false_of_ne (hne 10 (by omega) (by omega)), Bool.false_eq_true, ↓reduceIte]
  have hCfg53 := llmCfg_rodata_at hImem 53 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  refine ls_movz 380 (.gpr 16#5) 0#16 0 0#64 hIr hIpc hIcode ?_
  refine ls_ldr64 381 (.gpr 17#5) (.gpr 19#5) 0x1a8#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x1a8#64)
    (llmRodataAddr P.L.lmTableOff) (by simp [hIr]) rfl hIcode
    (by simp [readReg64_writeReg64_gpr, hI_reg 19#5 (by decide) (by decide), hL_x19]) hCfg53.1 hCfg53.2.1 ?_
  apply srv_with_state; intro sM hsM
  have hM_mem : sM.cpu.mem = sI.cpu.mem := by rw [hsM]; rfl
  refine hcont sM (by rw [hsM]; simp [hIr]) (by rw [hsM]; rfl) (hM_mem.symm ▸ hfI) (hM_mem.symm ▸ hBufI)
    (fun a ha => by rw [hM_mem, hOutI' a (fun j hj => by rw [llmBssAddr_add]; exact ha j hj), hLb_mem])
    (by rw [hsM]; exact hosI'.trans hLb_os) (by rw [hsM]; exact hdevI'.trans hLb_dev)
    (by rw [hsM]; simp [readReg64_writeReg64_gpr]) (by rw [hsM]; simp [readReg64_writeReg64_gpr]) ?_
  intro r hr1 hr2
  rw [hsM]
  have hne16 : r ≠ 16#5 := by intro h; subst h; simp at hr1
  have hne17 : r ≠ 17#5 := by intro h; subst h; simp at hr1
  have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
  simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31,
    beq_false_of_ne hne17, beq_false_of_ne hne16, Bool.false_eq_true, ↓reduceIte]
  exact hI_reg r hr1 hr2

private theorem dec_lmhead_kv_pres {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {mL mM m2 : Arm64.Memory} {slotIdx : Nat}
    {kCache' vCache' : Array (Machine.Surface UInt16)}
    (hSlotLt : slotIdx < spec.maxSlots)
    (hkSz' : kCache'.size = spec.numLayers) (hvSz' : vCache'.size = spec.numLayers)
    (hLKv : ∀ l (hl : l < spec.numLayers),
      mL.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes = surfaceToBytes (kCache'[l]'(hkSz'.symm ▸ hl)) ∧
      mL.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes = surfaceToBytes (vCache'[l]'(hvSz'.symm ▸ hl)))
    (hOutI : ∀ a, (∀ j < 8 * spec.topK, a ≠ llmBssAddr P.L (P.L.bundle.bss.topKBufOff + j)) → mM.read8 a = mL.read8 a)
    (hUnch2 : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ j < 8 * spec.topK, a ≠ llmBssAddr P.L (P.L.bundle.bss.topKBufOff + j)) →
      (∀ off, P.L.bundle.bss.lmOutScratchOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
      m2.read8 a = mM.read8 a) :
    ∀ l (hl : l < spec.numLayers),
      m2.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes = surfaceToBytes (kCache'[l]'(hkSz'.symm ▸ hl)) ∧
      m2.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
        (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes = surfaceToBytes (vCache'[l]'(hvSz'.symm ▸ hl)) := by
  have hOrd := llmBss_chain_order P.L
  have hTopKGe := P.L.bssBounds.topKBuf_ge
  have hSlotFit := llmBss_kvSlot_fit P.L hSlotLt
  intro l hl
  constructor
  · rw [← (hLKv l hl).1]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
    intro k hk1 _; have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
    have hIn := P.L.bssBounds.kvLayerSurface_in_slot slotIdx l hl false
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hIn
    rw [hUnch2 _ (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
        hOutI _ (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
  · rw [← (hLKv l hl).2]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
    intro k hk1 _; have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
    have hIn := P.L.bssBounds.kvLayerSurface_in_slot slotIdx l hl true
    simp only [↓reduceIte] at hIn
    rw [hUnch2 _ (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
        hOutI _ (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]

theorem dec_item_lmhead_from_371 {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s sL : VaneState} {tr trL : List VaneEffect}
    {wBase shmBase : BitVec 64} {itemIdx batchCount : Nat} {item : DecodeBatchItem}
    {kCache' vCache' : Array (Machine.Surface UInt16)}
    {xNormed : Machine.Surface UInt16} {execs1 : Nat}
    (hItemLt : itemIdx < batchCount) (hBatchLe : batchCount ≤ spec.maxSlots)
    (hSlotLt : item.kvSlot.toNat < spec.maxSlots)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hPosLt : item.pos.toNat < spec.ctxLen)
    (hNL : ((item.flags &&& DECODE_FLAG_NO_LOGITS) != 0) = false)
    (hx24 : s.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 itemIdx)
    (hx25 : s.cpu.readReg64 (.gpr 25#5) = BitVec.ofNat 64 batchCount)
    (hItemSlot : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx)) = item.kvSlot.toBitVec)
    (hItemPos : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx + 4)) = item.pos.toBitVec)
    (hkSz' : kCache'.size = spec.numLayers) (hvSz' : vCache'.size = spec.numLayers)
    (hKvD : ∀ l (hl : l < spec.numLayers),
      SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (kCache'[l]'(hkSz'.symm ▸ hl)) ∧
      SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (vCache'[l]'(hvSz'.symm ▸ hl)) ∧
      SurfaceClean (kCache'[l]'(hkSz'.symm ▸ hl)) ∧ SurfaceClean (vCache'[l]'(hvSz'.symm ▸ hl)))
    (hXND : SurfaceHasDims { c := spec.hiddenSize, h := 1, w := 1 } xNormed)
    (hXNC : SurfaceClean xNormed)
    (hRunBridge : ∀ lmOut,
      runLmHeadChunksAux spec srv.execCounts xNormed 0 (initTopKAcc spec.topK) execs1 = some lmOut →
      runDecodeOneToken spec srv.execCounts (σ.slots[item.kvSlot.toNat]'(hinv.slotsSize.symm ▸ hSlotLt))
        item.pos.toNat item.token.toNat ((item.flags &&& DECODE_FLAG_NO_LOGITS) != 0) =
        match lmOut with
        | .nanFault stage off execs2 =>
          some ({ initLlmKvSlotState spec with lastTopK := some (.nanReset stage off) }, TOKEN_INVALID, execs2)
        | .ok entries execs2 =>
          let topTok : UInt32 := match entries[0]? with | some e => e.tokenId | none => (0 : UInt32)
          some ({ pos := item.pos.toNat + 1, kCache := kCache', vCache := vCache', lastTopK := some (.ok entries) }, topTok, execs2))
    (hLr : sL.cpu.status = .Running) (hLpc : sL.cpu.pc = pcAt 371)
    (hfL : MemFramePreserved s.cpu.mem sL.cpu.mem)
    (hXNMem : sL.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.finalNormOutBssOff) P.L.bundle.bss.xDecBytes = surfaceToBytes xNormed)
    (hLKv : ∀ l (hl : l < spec.numLayers),
      sL.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + item.kvSlot.toNat * P.L.bundle.bss.kvSlotStride +
        (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes = surfaceToBytes (kCache'[l]'(hkSz'.symm ▸ hl)) ∧
      sL.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + item.kvSlot.toNat * P.L.bundle.bss.kvSlotStride +
        (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes = surfaceToBytes (vCache'[l]'(hvSz'.symm ▸ hl)))
    (hUnchL : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ o, P.L.bundle.bss.xBufAOff ≤ o → o < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L o) →
      (∀ o < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + item.kvSlot.toNat * P.L.bundle.bss.kvSlotStride + o)) →
      sL.cpu.mem.read8 a = s.cpu.mem.read8 a)
    (hosL : sL.cpu.os = s.cpu.os) (hdevL : sL.dev = s.dev)
    (hExL : accelExecCount trL = accelExecCount tr + execs1)
    (hOpL : aneOpenCount trL = aneOpenCount tr)
    (hLdL : aneLoadCount trL = aneLoadCount tr)
    (hClL : aneCloseCount trL = aneCloseCount tr)
    (hLreg : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 26#5 → r ≠ 27#5 →
      sL.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hLx26 : sL.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + item.kvSlot.toNat * P.L.bundle.bss.kvSlotStride))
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
    VaneServerStepReachesTrace .h17 done sL trL := by
  let slotIdx := item.kvSlot.toNat
  have hOrd := llmBss_chain_order P.L
  have hTopKGe := P.L.bssBounds.topKBuf_ge
  have hSlotFit := llmBss_kvSlot_fit P.L hSlotLt
  have hLmem := llmMemOk_of_frame hinv.memOk hfL
  have hLwt := weightsMappedOk_of_frame hinv.wtMapped hfL
  -- Phase 1: init Top-K buffer + setup `x16=0`, `x17=lmTable` (371..382)
  refine dec_lmhead_init_phase hLr hLpc hLmem
    (by rw [hLreg 19#5 (by decide) (by decide) (by decide) (by decide), hinv.x19_eq]) ?_
  intro sM hMr hMpc hfM hBufM hOutM hosM hdevM hM_x16 hM_x17 hMreg
  have hM_reg_s : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 26#5 → r ≠ 27#5 →
      sM.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 hr26 hr27 =>
    (hMreg r (by omega) hr2).trans (hLreg r hr1 hr2 hr26 hr27)
  have hM_slotFds : ∀ j < P.L.bundle.numProgs,
      sM.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) = BitVec.ofNat 64 (5 + j) := by
    intro j hj; rw [← hinv.slotFdsMem j hj]
    refine read64_eq_of_read8 fun k hk => ?_
    rw [llmBssAddr_add, hOutM _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
    exact hUnchL _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun o ho => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
  have hM_xNorm : sM.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.finalNormOutBssOff) P.L.bundle.bss.xDecBytes =
      surfaceToBytes xNormed := by
    rw [← hXNMem]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
    intro k hk1 _; have hk : k < P.L.bundle.bss.xDecBytes := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
    have hFnInX : P.L.bundle.finalNormOutBssOff = P.L.bundle.bss.xBufAOff ∨
        P.L.bundle.finalNormOutBssOff = P.L.bundle.bss.xBufBOff := by
      have hFn := P.fnBound; dsimp only at hFn
      cases hsf : spec.finalNorm with
      | none => rw [hsf] at hFn; rw [hFn.2.1]; by_cases he : (spec.decodeChunks.size % 2 == 0) = true <;> simp [he]
      | some _ => rw [hsf] at hFn; rcases hFn with ⟨_, _, hEq, _, _⟩; rw [hEq]; by_cases he : (spec.decodeChunks.size % 2 == 0) = true <;> simp [he]
    have hxB := P.L.bssBounds.xDec_le_xBuf
    exact hOutM _ fun b hb => by
      rcases hFnInX with hEq | hEq <;> rw [hEq] <;> exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
  -- Phase 2: run LM-head chunk loop (`dec_lm_loop_run`)
  refine dec_lm_loop_run (P := P) (ctx := ctx) (wBase := wBase) (slotIdx := slotIdx) (xNormed := xNormed)
    hSlotLt hXND hXNC spec.lmHeadChunks.size (ci := 0) (acc := initTopKAcc spec.topK) (execsAcc := execs1)
    (s := sM) (tr := trL) (Nat.zero_le _) (Nat.sub_zero _) (initTopKAcc_length spec.topK)
    (initTopKAcc_sorted spec.topK) (initTopKAcc_valid spec.topK)
    hMr hMpc (llmMemOk_of_frame hLmem hfM) (weightsMappedOk_of_frame hLwt hfM)
    (by rw [hosM, hosL]; exact hinv.aneOpen) hM_slotFds (by rw [hdevM, hdevL]; exact hinv.aneSlots)
    hM_xNorm hBufM hM_x16 (by simpa using hM_x17)
    (by rw [hM_reg_s 19#5 (by decide) (by decide) (by decide) (by decide), hinv.x19_eq])
    (by rw [hM_reg_s 20#5 (by decide) (by decide) (by decide) (by decide), hinv.x20_eq])
    (by rw [hM_reg_s 22#5 (by decide) (by decide) (by decide) (by decide), hinv.x22_eq])
    (by rw [hM_reg_s 23#5 (by decide) (by decide) (by decide) (by decide), hinv.x23_eq])
    (by rw [hMreg 26#5 (by decide) (by decide), hLx26]) ?_
  intro lmOutcome s2 tr2 hLmRun h2r hf2 hUnch2 hos2 hdev2 hOp2 hLd2 hCl2 h2reg hLmOut
  have h2_reg_eq : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 26#5 → r ≠ 27#5 →
      s2.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 hr26 hr27 =>
    (h2reg r (by omega) hr2).trans (hM_reg_s r hr1 hr2 hr26 hr27)
  have h2_unch_s : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ o, P.L.bundle.bss.topKBufOff ≤ o → o < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L o) →
      (∀ o < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + o)) →
      s2.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a haLA haTop haKv => by
    rw [hUnch2 a haLA (fun j hj => haTop (P.L.bundle.bss.topKBufOff + j) (by omega) (by omega))
          (fun o ho1 ho2 => haTop o (by omega) ho2),
        hOutM a (fun j hj => haTop (P.L.bundle.bss.topKBufOff + j) (by omega) (by omega))]
    exact hUnchL a haLA (fun o ho1 ho2 => haTop o (by omega) ho2) haKv
  cases lmOutcome with
  | nanFault stage off execs2 =>
    rcases hLmOut with ⟨h2pc, h2_x1, h2_x2, hEx2⟩
    exact dec_item_finish_nan hItemLt hBatchLe hSlotLt hinv hx24 hx25 hItemSlot
      (by rw [hRunBridge _ hLmRun]) h2r h2pc
      (hfL.trans (hfM.trans hf2)) h2_unch_s (hos2.trans (hosM.trans hosL)) (hdev2.trans (hdevM.trans hdevL))
      (by omega) (hOp2.trans hOpL) (hLd2.trans hLdL) (hCl2.trans hClL) h2_x1 h2_x2 h2_reg_eq hcont
  | ok entries execs2 =>
    rcases hLmOut with ⟨h2pc, hEx2, hEntSz, finalAcc, hAccLen, hEntEq, hBuf2⟩
    exact dec_item_write_shm_ok_398 hItemLt hBatchLe hSlotLt hinv hPosLt hNL hkSz' hvSz' hKvD
      hx24 hx25 hItemSlot hItemPos (by rw [hRunBridge _ hLmRun])
      h2r h2pc (hfL.trans (hfM.trans hf2)) h2_unch_s
      (dec_lmhead_kv_pres hSlotLt hkSz' hvSz' hLKv hOutM hUnch2)
      (hos2.trans (hosM.trans hosL)) (hdev2.trans (hdevM.trans hdevL)) (by omega)
      (hOp2.trans hOpL) (hLd2.trans hLdL) (hCl2.trans hClL) h2_reg_eq
      hEntSz hAccLen hEntEq hBuf2 hcont

end Vane.Proofs.Elf.LlmDecodeItem
