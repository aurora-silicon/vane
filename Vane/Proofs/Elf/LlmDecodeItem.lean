module


import all Vane.Proofs.Elf.LlmStepRules
public import Vane.Proofs.Elf.LlmInv
import Vane.Proofs.Elf.LlmDecodeItemNan
import Vane.Proofs.Elf.LlmDecodeItemWrite
import Vane.Proofs.Elf.ServerStepComb
import all Vane.Proofs.Elf.LlmTopKProps
import all Vane.Proofs.Elf.LlmLoader
import all Vane.Elf.Common
import all Vane.Elf.LlmBundle
import Vane.Proofs.Elf.LlmLeafLoops
import Vane.Proofs.Elf.LlmExecBridge
import Vane.Proofs.Elf.LlmSurfaceBridge
import Vane.Proofs.Elf.LlmDecodeCore
import Vane.Proofs.Elf.ServerInv
import Vane.Proofs.Elf.LlmDecodeCoreHelpers
import Vane.Proofs.Elf.LlmSurfaceBridgeBase

public section

/-!
# Single-Item Decode Pipeline Specification (`Vane.Proofs.Elf.LlmDecodeItem`)

The full single-item decode pipeline specification:
`llm_decode_item_spec`.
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

set_option maxHeartbeats 2400000 in
/-- Exact specification of one iteration (`itemIdx < count`) of `dec_item_loop` (`pcAt 342..475`):
    executes `fn_decode_one_core`, `noLogits` branch, optional `finalNorm`, `lmHeadChunks` + Top-K
    reduction, `SHM_SLOT[kvSlot]` write (or `dec_item_nan` on any NaN fault), updating ONLY
    `slotIdx` (and `SHM_SLOT[slotIdx]` iff `!noLogits` or NaN) and `respBuf[20 + 4 * itemIdx]`,
    matching `Vane.Spec.runDecodeOneToken` bit-for-bit with exact `execDelta`! -/
theorem llm_decode_item_spec {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {itemIdx batchCount : Nat} {item : DecodeBatchItem}
    (hItemLt : itemIdx < batchCount)
    (hBatchLe : batchCount ≤ spec.maxSlots)
    (hSlotLt : item.kvSlot.toNat < spec.maxSlots)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hPosEq : item.pos.toNat = (σ.slots[item.kvSlot.toNat]'(hinv.slotsSize.symm ▸ hSlotLt)).pos)
    (hPosLt : item.pos.toNat < spec.ctxLen)
    (hTokLt : item.token.toNat < spec.vocabSize)
    (hFlagsValid : (item.flags &&& ~~~DECODE_FLAG_NO_LOGITS) = 0)
    (hpc : s.cpu.pc = pcAt 342)
    (hx24 : s.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 itemIdx)
    (hx25 : s.cpu.readReg64 (.gpr 25#5) = BitVec.ofNat 64 batchCount)
    (hItemSlot : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx)) = item.kvSlot.toBitVec)
    (hItemPos : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx + 4)) = item.pos.toBitVec)
    (hItemTok : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx + 8)) = item.token.toBitVec)
    (hItemFlags : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx + 12)) = item.flags.toBitVec)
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
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      accelExecCount tr' = accelExecCount tr + stepExecs →
      aneOpenCount tr' = aneOpenCount tr →
      aneLoadCount tr' = aneLoadCount tr →
      aneCloseCount tr' = aneCloseCount tr →
      VaneServerStepReachesTrace .h17 done s' tr') :
    VaneServerStepReachesTrace .h17 done s tr := by
  let slotIdx := item.kvSlot.toNat
  have hSIdxEq : slotIdx = item.kvSlot.toNat := rfl
  let pos := item.pos.toNat
  let token := item.token.toNat
  let noLogits := (item.flags &&& DECODE_FLAG_NO_LOGITS) != 0
  let origSlot := σ.slots[slotIdx]'(hinv.slotsSize.symm ▸ hSlotLt)
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hrun := hinv.running
  have hmem := hinv.memOk
  have hcode := hmem.codeLoaded
  have hwt := hinv.wtMapped
  have hshm := hinv.shmMapped
  have hShmEq : P.L.bundle.shmLayout = llmShmSlotLayout spec.maxSlots spec.topK := by
    rw [← P.L.shmLayout_eq]; exact P.shmEqSpec
  have hShmWf : shmSlotLayoutWellFormed P.L.bundle.shmLayout := P.L.shmLayout_eq ▸ P.shmWf
  have hShmTotLt := P.hShmTotalLe
  have hReqGe := P.L.bssBounds.reqBuf_ge_decode
  have hRespGe := P.L.bssBounds.respBuf_ge
  have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hTopKGe := P.L.bssBounds.topKBuf_ge
  have hTopKPos := specValid_topKPos P.specValid
  have hTopKLe := specValid_topKLeVocab P.specValid
  have hVocabLt := specValid_vocabLt P.specValid
  have hMaxSlotsLt := specValid_maxSlotsLt P.specValid
  have hSlotFit : P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + P.L.bundle.bss.kvSlotStride ≤ P.L.seg1MemSz :=
    llmBss_kvSlot_fit P.L hSlotLt
  have hFlags01 : item.flags = 0 ∨ item.flags = 1 := by
    have hZ : (item.flags.toBitVec &&& ~~~1#32) = 0#32 := congrArg UInt32.toBitVec hFlagsValid
    have hEqAnd : item.flags.toBitVec = (item.flags.toBitVec &&& 1#32) := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have hiZ := congrArg (fun bv => bv.getLsbD i) hZ
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_zero, hi, decide_true, Bool.true_and] at hiZ ⊢
      cases h1 : (item.flags.toBitVec).getLsbD i <;> cases h2 : (1#32 : BitVec 32).getLsbD i <;> simp [h1, h2] at hiZ ⊢
    have hLt2 : item.flags.toNat < 2 := by
      have hNat : item.flags.toNat = item.flags.toNat &&& 1 := by
        have := congrArg BitVec.toNat hEqAnd
        simpa [BitVec.toNat_and] using this
      rw [hNat, Nat.and_one_is_mod]; exact Nat.mod_lt _ (by decide)
    have hCases : item.flags.toNat = 0 ∨ item.flags.toNat = 1 := by omega
    rcases hCases with h0 | h1
    · left; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simpa using h0
    · right; apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; simpa using h1
  have hNoLogitsIff : (item.flags.toBitVec.zeroExtend 64 = 0#64) ↔ noLogits = false := by
    rcases hFlags01 with hf | hf <;> simp [noLogits, hf, DECODE_FLAG_NO_LOGITS]
  have hTIV : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl
  have hItemShl4 : (BitVec.ofNat 64 itemIdx) <<< 4 = BitVec.ofNat 64 (16 * itemIdx) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
        show (2 : Nat) ^ 4 = 16 from rfl, Nat.mul_comm]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hItemShl2 : (BitVec.ofNat 64 itemIdx) <<< 2 = BitVec.ofNat 64 (4 * itemIdx) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
        show (2 : Nat) ^ 2 = 4 from rfl, Nat.mul_comm]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hSlotShl3 : (BitVec.ofNat 64 slotIdx) <<< 3 = BitVec.ofNat 64 (8 * slotIdx) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
        show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hZextU32 : ∀ x : UInt32, x.toBitVec.zeroExtend 64 = BitVec.ofNat 64 x.toNat := fun x => by
    apply BitVec.eq_of_toNat_eq
    have hxLt : x.toNat < 2 ^ 32 := x.toBitVec.isLt
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]
  let mkInvAfter := fun (slot' : LlmKvSlotState) (s' : VaneState) hrun' hf' hos' hdev' hregs' hUnch' hSlotMatch' =>
    dec_item_mkInvAfter (slot' := slot') (s' := s') hItemLt hBatchLe hSlotLt hinv hrun' hf' hos' hdev' hregs' hUnch' hSlotMatch'
  -- Steps 342..354: cmp x24, x25; b.hs false; load item; set x26; bl fn_decode_one_core
  have hCondF : ConditionHolds .CS
      (AddWithCarry64 (BitVec.ofNat 64 itemIdx) (~~~(BitVec.ofNat 64 batchCount)) true).2 = false := by
    rw [condHolds_hs_after_cmp64, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hCfg6 := llmCfg_bss_at hmem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg37 := llmCfg_bss_at hmem 37 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg38 := llmCfg_at hmem 38 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  refine ls_cmpReg 342 (.gpr 24#5) (.gpr 25#5) hrun hpc hcode ?_
  refine ls_bCond_false 343 .CS 0x218#64 (by simp [hrun]) rfl hcode
    (by simp only [setPC_pstate, setPState_pstate, hx24, hx25]; exact hCondF) ?_
  refine ls_ldr64 344 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
    (llmBssAddr P.L P.L.bundle.bss.reqBufOff) (by simp [hrun]) rfl hcode
    (by simp [hinv.x19_eq]) hCfg6.1 hCfg6.2.1 ?_
  refine ls_addImm 345 .x9 .x9 32#12 false (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32))
    (by simp [hrun]) rfl hcode
    (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          show (9#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          show BitVec.zeroExtend 64 32#12 = BitVec.ofNat 64 32 from rfl]
        exact llmBssAddr_add P.L _ 32) ?_
  refine ls_addRegLsl 346 .x9 .x9 (.gpr 24#5) 4 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx))
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx24, hItemShl4, llmBssAddr_add]) ?_
  refine ls_ldr32 347 .x10 .x9 0#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx))
    item.kvSlot.toBitVec (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr]) (llmBss_canRead hmem (by omega)) hItemSlot ?_
  refine ls_ldr32 348 .x0 .x9 4#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx + 4))
    item.pos.toBitVec (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, llmBssAddr_add]) (llmBss_canRead hmem (by omega)) hItemPos ?_
  refine ls_ldr32 349 .x1 .x9 8#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx + 8))
    item.token.toBitVec (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, llmBssAddr_add]) (llmBss_canRead hmem (by omega)) hItemTok ?_
  refine ls_ldr64 350 .x11 (.gpr 19#5) 0x130#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x130#64)
    (BitVec.ofNat 64 P.L.bundle.bss.kvSlotStride) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hinv.x19_eq]) hCfg38.1 hCfg38.2.1 ?_
  refine ls_mul 351 (.gpr 26#5) .x10 .x11 (BitVec.ofNat 64 (slotIdx * P.L.bundle.bss.kvSlotStride))
    (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hZextU32, slotIdx, bv64_mul_nat (a := slotIdx) (b := P.L.bundle.bss.kvSlotStride) (by omega)]) ?_
  refine ls_ldr64 352 .x11 (.gpr 19#5) 0x128#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x128#64)
    (llmBssAddr P.L P.L.bundle.bss.kvBaseOff) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hinv.x19_eq]) hCfg37.1 hCfg37.2.1 ?_
  refine ls_addRegLsl 353 (.gpr 26#5) (.gpr 26#5) .x11 0
    (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride))
    (by simp [hrun]) rfl hcode
    (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          show (26#5 == 31#5) = false by decide, show (11#5 == 31#5) = false by decide,
          show (26#5 == 11#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          show (0 : Nat) % 64 = 0 from rfl, BitVec.shiftLeft_zero, llmBssAddr, bv64_add_ofNat_pack]
        exact congrArg (BitVec.ofNat 64) (by omega)) ?_
  refine ls_bl 354 1056 0xaf8#64 (by simp [hrun]) rfl hcode ?_
  apply srv_with_state; intro s0b hs0b
  have h0b_mem : s0b.cpu.mem = s.cpu.mem := by rw [hs0b]; rfl
  have h0b_os : s0b.cpu.os = s.cpu.os := by rw [hs0b]; rfl
  have h0b_dev : s0b.dev = s.dev := by rw [hs0b]
  -- Call `fn_decode_one_core_spec`
  refine fn_decode_one_core_spec (P := P) (ctx := ctx) (wBase := wBase)
    (slotIdx := slotIdx) (pos := pos) (token := token) (slot := origSlot) (retPc := pcAt 355)
    hSlotLt hPosLt hTokLt (h0b_mem ▸ hinv.slotsMatch slotIdx hSlotLt)
    (by rw [hs0b]; simp [hrun]) (by rw [hs0b]; rfl) (h0b_mem ▸ hmem) (h0b_mem ▸ hwt)
    (by rw [h0b_os]; exact hinv.aneOpen) (by rw [h0b_mem]; exact hinv.slotFdsMem) (by rw [h0b_dev]; exact hinv.aneSlots)
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr, hZextU32, pos])
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr, hZextU32, token])
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr, hinv.x19_eq])
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr, hinv.x20_eq])
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr, hinv.x22_eq])
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr, hinv.x23_eq])
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr]) ?_
  intro decOutcome s1 tr1; dsimp only
  intro hDecRun h1r h1pc hf1' hUnch1' hos1' hdev1' hOp1 hLd1 hCl1 h1reg hDecOut
  have hf1 : MemFramePreserved s.cpu.mem s1.cpu.mem := h0b_mem ▸ hf1'
  have hUnch1 : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
      (∀ off < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off)) →
      s1.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a h1 h2 h3 => (hUnch1' a h1 h2 h3).trans (by rw [h0b_mem])
  have hos1 : s1.cpu.os = s.cpu.os := hos1'.trans h0b_os
  have hdev1 : s1.dev = s.dev := hdev1'.trans h0b_dev
  have h1mem := llmMemOk_of_frame hmem hf1
  have h1code := h1mem.codeLoaded
  have h1wt := weightsMappedOk_of_frame hwt hf1
  have h1shm := llmShmMappedOk_of_frame hshm hf1
  have h1_reg_eq : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 26#5 → r ≠ 27#5 →
      s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 hr26 hr27 => by
    rw [h1reg r hr1 hr2 hr27, hs0b]
    have hne : ∀ k, k < 16 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
      subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
    have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
    have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
    simp [readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hne30, beq_false_of_ne hr26,
      beq_false_of_ne (hne 11 (by omega) (by omega)), beq_false_of_ne (hne 10 (by omega) (by omega)),
      beq_false_of_ne (hne 9 (by omega) (by omega)), beq_false_of_ne (hne 1 (by omega) (by omega)),
      beq_false_of_ne (hne 0 (by omega) (by omega))]
  have h1_x26 : s1.cpu.readReg64 (.gpr 26#5) =
      llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride) := by
    rw [h1reg 26#5 (by decide) (by decide) (by decide), hs0b]; simp [readReg64_writeReg64_gpr]
  -- Helper: `reqBuf` untouched from `s` to `s1`
  have h1_reqEq : ∀ off, P.L.bundle.bss.reqBufOff ≤ off → off < P.L.bundle.bss.respBufOff →
      s1.cpu.mem.read8 (llmBssAddr P.L off) = s.cpu.mem.read8 (llmBssAddr P.L off) := fun off h1 h2 =>
    hUnch1 _ (fun k hk => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun o ho => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
  have h1_itemSlot : s1.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx)) =
      BitVec.ofNat 32 slotIdx := by
    rw [read32_eq_of_read8 (m2 := s.cpu.mem) (fun k hk => by rw [llmBssAddr_add]; exact h1_reqEq _ (by omega) (by omega)), hItemSlot]
    apply BitVec.eq_of_toNat_eq; simp [slotIdx]
  -- Shared helper to finish at `dec_item_nan` (`pcAt 446`) from any state `sN` after `fn_decode_one_core`
  let finishAtNan := fun (stage off : UInt32) (execsFin : Nat) (sN : VaneState) (trN : List VaneEffect)
      hRunN hNr hNpc hfN hUnchN hosN hdevN hExN hOpN hLdN hClN hx1N hx2N hNreg =>
    dec_item_finish_nan (stage := stage) (off := off) (execsFin := execsFin) (sN := sN) (trN := trN)
      hItemLt hBatchLe hSlotLt hinv hx24 hx25 hItemSlot hRunN hNr hNpc hfN hUnchN hosN hdevN hExN hOpN hLdN hClN hx1N hx2N hNreg hcont
  -- Case split on `decOutcome`
  cases decOutcome with
  | nanFault stage off execs0 =>
    rcases hDecOut with ⟨h1_x0, h1_x1, h1_x2, hEx1⟩
    have hRunNan : runDecodeOneToken spec srv.execCounts origSlot pos token noLogits =
        some ({ initLlmKvSlotState spec with lastTopK := some (.nanReset stage off) }, TOKEN_INVALID, execs0) := by
      unfold runDecodeOneToken; dsimp only; rw [hDecRun]
    refine ls_cbnz_true 355 446 .x0 0x16c#64 h1r h1pc h1code (by rw [h1_x0]; decide) ?_
    refine finishAtNan stage off execs0 _ tr1 hRunNan (by simp [h1r]) rfl hf1
      (fun a haLA haTop haKv => hUnch1 a haLA (fun o ho1 ho2 => haTop o (by omega) ho2) haKv)
      hos1 hdev1 hEx1 hOp1 hLd1 hCl1 (by simpa using h1_x1) (by simpa using h1_x2)
      (fun r hr1 hr2 hr26 hr27 => h1_reg_eq r hr1 hr2 hr26 hr27)
  | ok xHidden kCache' vCache' execs0 =>
    rcases hDecOut with ⟨h1_x0, hEx1, hXHiddenD, hXHiddenC, hXHiddenMem, hkSz', hvSz', hKv'⟩
    -- Steps 355 (cbnz false) .. 360: load `item.flags` into `x10`, test `cbnz` -> `dec_item_no_logits` (435)
    have hCfg6_1 := llmCfg_bss_at h1mem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    have h1_itemFlags : s1.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx + 12)) = item.flags.toBitVec := by
      rw [read32_eq_of_read8 (m2 := s.cpu.mem) (fun k hk => by rw [llmBssAddr_add]; exact h1_reqEq _ (by omega) (by omega)), hItemFlags]
    refine ls_cbnz_false 355 .x0 0x16c#64 h1r h1pc h1code h1_x0 ?_
    refine ls_ldr64 356 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
      (llmBssAddr P.L P.L.bundle.bss.reqBufOff) (by simp [h1r]) rfl h1code
      (by simp [h1_reg_eq 19#5 (by decide) (by decide) (by decide) (by decide), hinv.x19_eq]) hCfg6_1.1 hCfg6_1.2.1 ?_
    refine ls_addImm 357 .x9 .x9 32#12 false (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32))
      (by simp [h1r]) rfl h1code
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            show (9#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
            show BitVec.zeroExtend 64 32#12 = BitVec.ofNat 64 32 from rfl]
          exact llmBssAddr_add P.L _ 32) ?_
    refine ls_addRegLsl 358 .x9 .x9 (.gpr 24#5) 4 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx))
      (by simp [h1r]) rfl h1code
      (by simp [readReg64_writeReg64_gpr, h1_reg_eq 24#5 (by decide) (by decide) (by decide) (by decide), hx24, hItemShl4, llmBssAddr_add]) ?_
    refine ls_ldr32 359 .x10 .x9 12#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx + 12))
      item.flags.toBitVec (by simp [h1r]) rfl h1code
      (by simp [readReg64_writeReg64_gpr, llmBssAddr_add]) (llmBss_canRead h1mem (by omega)) h1_itemFlags ?_
    cases hNL : noLogits with
    | true =>
      have hFlagNz : item.flags.toBitVec.zeroExtend 64 ≠ 0#64 := fun h => by
        have := hNoLogitsIff.mp h; rw [hNL] at this; cases this
      -- `dec_item_no_logits` (435..445): update `slotPos[kvSlot] := pos + 1`, write `0` to `respBuf`, jump 475
      have h1_itemPos : s1.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx + 4)) = item.pos.toBitVec := by
        rw [read32_eq_of_read8 (m2 := s.cpu.mem) (fun k hk => by rw [llmBssAddr_add]; exact h1_reqEq _ (by omega) (by omega)), hItemPos]
      have hCfg9_1 := llmCfg_bss_at h1mem 9 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
      have hCfg7_1 := llmCfg_bss_at h1mem 7 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
      refine ls_cbnz_true 360 435 .x10 0x12c#64 (by simp [h1r]) rfl h1code
        (by simp [readReg64_writeReg64_gpr, hFlagNz]) ?_
      refine ls_ldr32 435 (.gpr 16#5) .x9 0#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx))
        item.kvSlot.toBitVec (by simp [h1r]) rfl h1code
        (by simp [readReg64_writeReg64_gpr]) (llmBss_canRead h1mem (by omega))
        (by change s1.cpu.mem.read32 _ = _; rw [h1_itemSlot]; apply BitVec.eq_of_toNat_eq; simp [slotIdx]) ?_
      refine ls_ldr32 436 (.gpr 18#5) .x9 4#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx + 4))
        item.pos.toBitVec (by simp [h1r]) rfl h1code
        (by simp [readReg64_writeReg64_gpr, llmBssAddr_add]) (llmBss_canRead h1mem (by omega)) h1_itemPos ?_
      refine ls_addImm 437 (.gpr 18#5) (.gpr 18#5) 1#12 false (BitVec.ofNat 64 (pos + 1)) (by simp [h1r]) rfl h1code
        (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
              show (18#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
              hZextU32, show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_pack, pos]) ?_
      refine ls_ldr64 438 .x10 (.gpr 19#5) 0x48#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x48#64)
        (llmBssAddr P.L P.L.bundle.bss.slotPosOff) (by simp [h1r]) rfl h1code
        (by simp [readReg64_writeReg64_gpr, h1_reg_eq 19#5 (by decide) (by decide) (by decide) (by decide), hinv.x19_eq])
        hCfg9_1.1 hCfg9_1.2.1 ?_
      refine ls_addRegLsl 439 .x10 .x10 (.gpr 16#5) 3 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx))
        (by simp [h1r]) rfl h1code (by simp [readReg64_writeReg64_gpr, hZextU32, slotIdx, hSlotShl3, llmBssAddr_add]) ?_
      refine ls_str64 440 (.gpr 18#5) .x10 0#64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx)) (BitVec.ofNat 64 (pos + 1))
        (by simp [h1r]) rfl h1code (by simp [readReg64_writeReg64_gpr])
        (by simp [readReg64_writeReg64_gpr]) (llmBss_canWrite h1mem (by omega)) ?_
      have hf2 := memFramePreserved_write64 (m := s1.cpu.mem) (addr := llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx))
        (BitVec.ofNat 64 (pos + 1)) (llmBss_canWrite h1mem (by omega))
      have h2mem := llmMemOk_of_frame h1mem hf2
      have h2code := h2mem.codeLoaded
      have hCfg7_2 := hCfg7_1.of_frame hf2
      refine ls_ldr64 441 .x12 (.gpr 19#5) 0x38#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x38#64)
        (llmBssAddr P.L P.L.bundle.bss.respBufOff) (by simp [h1r]) rfl h2code
        (by simp [readReg64_writeReg64_gpr, h1_reg_eq 19#5 (by decide) (by decide) (by decide) (by decide), hinv.x19_eq])
        hCfg7_2.1 hCfg7_2.2.1 ?_
      refine ls_addImm 442 .x12 .x12 20#12 false (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20))
        (by simp [h1r]) rfl h2code
        (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
              show (12#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
              show BitVec.zeroExtend 64 20#12 = BitVec.ofNat 64 20 from rfl]
            exact llmBssAddr_add P.L _ 20) ?_
      refine ls_addRegLsl 443 .x12 .x12 (.gpr 24#5) 2 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx))
        (by simp [h1r]) rfl h2code
        (by simp [readReg64_writeReg64_gpr, h1_reg_eq 24#5 (by decide) (by decide) (by decide) (by decide), hx24, hItemShl2, llmBssAddr_add]) ?_
      refine ls_str32 444 .xzr .x12 0#64 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx)) 0#32
        (by simp [h1r]) rfl h2code (by simp [readReg64_writeReg64_gpr]) rfl (llmBss_canWrite h2mem (by omega)) ?_
      have hf3 := memFramePreserved_write32 (m := s1.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx)) (BitVec.ofNat 64 (pos + 1)))
        (addr := llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx)) 0#32 (llmBss_canWrite h2mem (by omega))
      have h3code := hf3.codeLoaded h2code
      refine ls_b 445 475 0x78#64 (by simp [h1r]) rfl h3code ?_
      apply srv_with_state; intro sFin hsFin
      have hFinMem : sFin.cpu.mem = (s1.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx))
          (BitVec.ofNat 64 (pos + 1))).write32 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx)) 0#32 := by
        rw [hsFin]; rfl
      let slot' : LlmKvSlotState := { pos := pos + 1, kCache := kCache', vCache := vCache', lastTopK := origSlot.lastTopK }
      have hRunNL : runDecodeOneToken spec srv.execCounts origSlot pos token noLogits = some (slot', (0 : UInt32), execs0) := by
        unfold runDecodeOneToken; dsimp only; rw [hDecRun, hNL]; rfl
      have hSlotMatch' : LlmSlotMatchesMem P.L sFin.cpu.mem slotIdx slot' := {
        clean := ⟨hkSz', hvSz', fun l hl => (hKv' l (hkSz' ▸ hl)).2.2.1, fun l hl => (hKv' l (hvSz' ▸ hl)).2.2.2.1⟩
        kSize := hkSz', vSize := hvSz', posLe := by show pos + 1 ≤ spec.ctxLen; dsimp only [pos]; rw [hPosEq]; omega
        posEq := by
          rw [hFinMem]
          refine (read64_eq_of_read8 (m2 := s1.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx)) (BitVec.ofNat 64 (pos + 1))) fun k hk => ?_).trans (read64_write64_self _ _ _)
          exact read8_write32_ne _ _ fun j hj => by rw [llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
        kDims := fun l hl => (hKv' l hl).1
        vDims := fun l hl => (hKv' l hl).2.1
        kMem := fun l hl => by
          rw [hFinMem, ← (hKv' l hl).2.2.2.2.1]
          apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
          intro k hk1 _; have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
          rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
          have hIn := P.L.bssBounds.kvLayerSurface_in_slot slotIdx l hl false
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hIn
          rw [read8_write32_ne _ _ (fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
              read8_write64_ne _ _ (fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
        vMem := fun l hl => by
          rw [hFinMem, ← (hKv' l hl).2.2.2.2.2]
          apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
          intro k hk1 _; have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
          rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
          have hIn := P.L.bssBounds.kvLayerSurface_in_slot slotIdx l hl true
          simp only [↓reduceIte] at hIn
          rw [read8_write32_ne _ _ (fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
              read8_write64_ne _ _ (fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
      }
      have hUnchTot : ∀ a,
          (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
          (∀ k < 8, a ≠ llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx + k)) →
          (∀ k < 4, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx + k)) →
          (∀ o, P.L.bundle.bss.xBufAOff ≤ o → o < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L o) →
          (∀ o < P.L.bundle.bss.kvSlotStride,
            a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + o)) →
          sFin.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a haLA haPos haResp haScr haKv => by
        rw [hFinMem,
            read8_write32_ne _ _ (fun k hk => by rw [llmBssAddr_add]; exact haResp k hk),
            read8_write64_ne _ _ (fun k hk => by rw [llmBssAddr_add]; exact haPos k hk),
            hUnch1 a haLA haScr haKv]
      have hFreg : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 26#5 → r ≠ 27#5 →
          sFin.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 hr26 hr27 => by
        rw [hsFin]
        have hne : ∀ k, k < 19 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
          subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
        have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
        simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31,
          beq_false_of_ne (hne 18 (by omega) (by omega)), beq_false_of_ne (hne 16 (by omega) (by omega)),
          beq_false_of_ne (hne 12 (by omega) (by omega)), beq_false_of_ne (hne 10 (by omega) (by omega)),
          beq_false_of_ne (hne 9 (by omega) (by omega)), Bool.false_eq_true, ↓reduceIte]
        exact h1_reg_eq r hr1 hr2 hr26 hr27
      have hInvFin := mkInvAfter slot' sFin (by rw [hsFin]; simp [h1r]) (hf1.trans (hf2.trans (hFinMem ▸ hf3)))
        (by rw [hsFin]; exact hos1) (by rw [hsFin]; exact hdev1)
        (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hFreg _ (by decide) (by decide) (by decide) (by decide))
        (fun a haLA haPos haResp haTop haKv _ => hUnchTot a haLA haPos haResp (fun o ho1 ho2 => haTop o (by omega) ho2) haKv)
        hSlotMatch'
      refine hcont slot' (0 : UInt32) execs0 sFin tr1 hRunNL hInvFin (by rw [hsFin]; rfl)
        (by rw [hFreg 24#5 (by decide) (by decide) (by decide) (by decide), hx24])
        (by rw [hFreg 25#5 (by decide) (by decide) (by decide) (by decide), hx25])
        (by rw [hFinMem, read32_write32_self]; rfl)
        (by have hNLB : (item.flags &&& DECODE_FLAG_NO_LOGITS != 0) = true := hNL
            cases slot'.lastTopK with
            | none => exact trivial
            | some _ => simp [hNLB, show (0 : UInt32) ≠ TOKEN_INVALID by decide])
        (by
          have hNLB : (item.flags &&& DECODE_FLAG_NO_LOGITS != 0) = true := hNL
          rw [ite_eq_left_iff.mpr fun h => absurd ⟨hNLB, by decide⟩ h]
          intro shmOff hShmOff
          exact hUnchTot _ (fun k hk => (llmBss_addr_ne_shm hshm (by omega) hShmOff).symm)
            (fun k hk => (llmBss_addr_ne_shm hshm (by omega) hShmOff).symm)
            (fun k hk => (llmBss_addr_ne_shm hshm (by omega) hShmOff).symm)
            (fun o ho1 ho2 => (llmBss_addr_ne_shm hshm (by omega) hShmOff).symm)
            (fun o ho => (llmBss_addr_ne_shm hshm (by omega) hShmOff).symm))
        (fun o ho1 ho2 => hUnchTot _ (fun k hk => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun k hk => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun k hk => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun o' ho'1 ho'2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun o' ho' => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)))
        (fun k hk => read32_eq_of_read8 fun b hb => by
          rw [llmBssAddr_add]
          exact hUnchTot _ (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            (fun o' ho'1 ho'2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            (fun o' ho' => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)))
        (by rw [hsFin]; exact hos1) (by rw [hsFin]; exact hdev1) hEx1 hOp1 hLd1 hCl1
    | false =>
      have hFlag0 : item.flags.toBitVec.zeroExtend 64 = 0#64 := hNoLogitsIff.mpr hNL
      -- Continuation from `dec_lm_head_start` (`pcAt 371`) once `xNormed` is ready at `finalNormOutBssOff`
      let fromLmHeadStart := fun xNormed execs1 sL trL hXND hXNC hRunBridge hLr hLpc hfL hXNMem hLKv hUnchL hosL hdevL hExL hOpL hLdL hClL hLreg hLx26 =>
        dec_item_lmhead_from_371 (P := P) (ctx := ctx) (done := done) (σ := σ) (s := s) (sL := sL)
          (tr := tr) (trL := trL) (wBase := wBase) (shmBase := shmBase) (itemIdx := itemIdx) (batchCount := batchCount)
          (item := item) (kCache' := kCache') (vCache' := vCache') (xNormed := xNormed) (execs1 := execs1)
          hItemLt hBatchLe hSlotLt hinv hPosLt hNL hx24 hx25 hItemSlot hItemPos hkSz' hvSz'
          (fun l hl => ⟨(hKv' l hl).1, (hKv' l hl).2.1, (hKv' l hl).2.2.1, (hKv' l hl).2.2.2.1⟩)
          hXND hXNC hRunBridge hLr hLpc hfL hXNMem hLKv hUnchL hosL hdevL hExL hOpL hLdL hClL hLreg hLx26 hcont
      -- Steps 360 (cbnz false), 361..370: optional `finalNorm`
      refine ls_cbnz_false 360 .x10 0x12c#64 (by simp [h1r]) rfl h1code
        (by simp [readReg64_writeReg64_gpr, hFlag0]) ?_
      have hFnB := P.fnBound
      dsimp only at hFnB
      cases hsf : spec.finalNorm with
      | none =>
        rw [hsf] at hFnB
        rcases hFnB with ⟨hLFnNone, hXNormOffEq, _⟩
        have hCfg50 := llmCfg_at h1mem 50 (by decide) (by rw [P.L.cfg_fields_eq, hLFnNone]; rfl)
        refine ls_ldr64 361 .x0 (.gpr 19#5) 0x190#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x190#64) 0#64
          (by simp [h1r]) rfl h1code
          (by simp [readReg64_writeReg64_gpr, h1_reg_eq 19#5 (by decide) (by decide) (by decide) (by decide), hinv.x19_eq])
          hCfg50.1 hCfg50.2.1 ?_
        refine ls_cbz_true 362 371 .x0 0x24#64 (by simp [h1r]) rfl h1code (by simp [readReg64_writeReg64_gpr]) ?_
        refine fromLmHeadStart xHidden execs0 _ tr1 hXHiddenD hXHiddenC ?_
          (by simp [h1r]) rfl hf1 (by rw [hXNormOffEq]; exact hXHiddenMem)
          (fun l hl => ⟨(hKv' l hl).2.2.2.2.1, (hKv' l hl).2.2.2.2.2⟩)
          (fun a haLA haScr haKv => by change s1.cpu.mem.read8 a = s.cpu.mem.read8 a; exact hUnch1 a haLA haScr haKv) hos1 hdev1 hEx1 hOp1 hLd1 hCl1 ?_ (by simp [readReg64_writeReg64_gpr, h1_x26]; rfl)
        · intro lmOut hLmRun
          unfold runDecodeOneToken; dsimp only
          change (match runDecodeChunksAux spec srv.execCounts _ _ _ pos 0 _ _ _ 0 with
            | none => none
            | some (.nanFault stage off execs) => _
            | some (.ok xHidden kCache' vCache' execs0) => _) = _
          rw [hDecRun]; dsimp only
          have hNL' : ((item.flags &&& DECODE_FLAG_NO_LOGITS) != 0) = false := hNL
          simp only [hNL', Bool.false_eq_true, ↓reduceIte, hsf, hLmRun]; cases lmOut <;> rfl
        · intro r hr1 hr2 hr26 hr27
          have hne : ∀ k, k < 16 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
            subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
          have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
          simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31,
            beq_false_of_ne (hne 10 (by omega) (by omega)), beq_false_of_ne (hne 9 (by omega) (by omega)),
            beq_false_of_ne (hne 0 (by omega) (by omega)), Bool.false_eq_true, ↓reduceIte]
          exact h1_reg_eq r hr1 hr2 hr26 hr27
      | some fnOnnx =>
        rw [hsf] at hFnB
        rcases hFnB with ⟨rd, hLFnSome, hXNormOffEq, ⟨Bfn⟩, hFnStepsEq⟩
        have hCfg50 := llmCfg_rodata_at h1mem 50 (by decide) (by rw [P.L.cfg_fields_eq, hLFnSome]; rfl)
        have hFnDescNe0 : llmRodataAddr P.L.fnDescOff ≠ 0#64 := by
          intro h; have := congrArg BitVec.toNat h
          have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
          have hAt := (P.L.fnChunk_at rd hLFnSome).2.1
          rw [P.L.elfBytes_eq, baBytes_length, P.L.buf_size, llmChunkDescBytes_length] at hAt
          have hS1 : SEG0_VADDR + P.L.seg0Len ≤ P.L.seg1Vaddr := by rw [P.L.seg1Vaddr_eq]; exact alignUp_ge _ _
          unfold llmRodataAddr SEG0_VADDR at this
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this
        -- Steps 361..363: load `fnDescAddr`, cbz false, bl `fn_run_chunk_chain`
        refine ls_ldr64 361 .x0 (.gpr 19#5) 0x190#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x190#64)
          (llmRodataAddr P.L.fnDescOff) (by simp [h1r]) rfl h1code
          (by simp [readReg64_writeReg64_gpr, h1_reg_eq 19#5 (by decide) (by decide) (by decide) (by decide), hinv.x19_eq])
          hCfg50.1 hCfg50.2.1 ?_
        refine ls_cbz_false 362 .x0 0x24#64 (by simp [h1r]) rfl h1code
          (by simp [readReg64_writeReg64_gpr, hFnDescNe0]) ?_
        refine ls_bl 363 673 0x4d8#64 (by simp [h1r]) rfl h1code ?_
        apply srv_with_state; intro s1b hs1b
        have h1b_mem : s1b.cpu.mem = s1.cpu.mem := by rw [hs1b]; rfl
        have h1b_os : s1b.cpu.os = s1.cpu.os := by rw [hs1b]; rfl
        have h1b_dev : s1b.dev = s1.dev := by rw [hs1b]
        have hInLocs := llmFinalNormGraphInLocs_valid P (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride)
        have hDstValid := llmFinalNormDstOffs_valid P
        let xAfterDec := if spec.decodeChunks.size % 2 == 0 then P.L.bundle.bss.xBufAOff else P.L.bundle.bss.xBufBOff
        have hInLocsSz : (#[(LLM_BASE_BSS, xAfterDec, P.L.bundle.bss.xDecBytes)] : Array (Nat × Nat × Nat)).size =
            Bfn.compiled.vc.part.inputs.size := by
          have h1 := Bfn.compiled.hPartInSz; simp [llmFinalNormExpectedDims] at h1 ⊢; omega
        have hDimsIn : SurfacesHaveDims
            ((llmFinalNormExpectedDims spec).toList.map fun t => { c := t.1, h := t.2.1, w := t.2.2 }) #[xHidden] := by
          rw [llmFinalNormExpectedDims_map]; refine ⟨rfl, fun ⟨i, hi⟩ => ?_⟩
          have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0; exact hXHiddenD
        obtain ⟨hNN, hNorm⟩ := inputsClean_of_all_surfaceClean #[xHidden] fun i hi => by
          have hi0 : i = 0 := Nat.lt_one_iff.mp hi; subst hi0; exact hXHiddenC
        have h1_slotFds : ∀ j < P.L.bundle.numProgs,
            s1.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) = BitVec.ofNat 64 (5 + j) := by
          intro j hj; rw [← hinv.slotFdsMem j hj]
          refine read64_eq_of_read8 fun k hk => ?_
          rw [llmBssAddr_add]
          exact hUnch1 _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            (fun o ho => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
        refine fn_run_chunk_chain_spec (P := P) (ctx := ctx) (B := Bfn)
          (chunkDescOff := P.L.fnDescOff) (wBase := wBase)
          (kvSlotOff := P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride)
          (retPc := pcAt 364) (frame := #[xHidden])
          (P.L.fnChunk_at rd hLFnSome).2 hInLocs hInLocsSz hDstValid hDimsIn hNN hNorm
          (fun gi hgi => by
            have hgi0 : gi = 0 := by have := Bfn.compiled.hPartInSz; simp [llmFinalNormExpectedDims] at this; omega
            subst hgi0; rw [h1b_mem]; simpa [llmBaseAddr, xAfterDec] using hXHiddenMem)
          (by rw [hs1b]; simp [h1r]) (by rw [hs1b]; rfl) (by rw [h1b_mem]; exact h1mem)
          (by rw [h1b_mem]; exact h1wt) (by rw [h1b_os, hos1]; exact hinv.aneOpen)
          (by rw [h1b_mem]; exact h1_slotFds) (by rw [h1b_dev, hdev1]; exact hinv.aneSlots)
          (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
          (by rw [hs1b]; simp [readReg64_writeReg64_gpr, h1_reg_eq 20#5 (by decide) (by decide) (by decide) (by decide), hinv.x20_eq])
          (by rw [hs1b]; simp [readReg64_writeReg64_gpr, h1_reg_eq 22#5 (by decide) (by decide) (by decide) (by decide), hinv.x22_eq])
          (by rw [hs1b]; simp [readReg64_writeReg64_gpr, h1_reg_eq 23#5 (by decide) (by decide) (by decide) (by decide), hinv.x23_eq])
          (by rw [hs1b]; simp [readReg64_writeReg64_gpr, h1_x26])
          (by rw [hs1b]; simp [readReg64_writeReg64_gpr]) ?_
        intro fnOuts s2 tr2 hFnEval h2r h2pc hf2 hFnOutMem2 hFnUnch2 hos2 hdev2 hEx2 hOp2 hLd2 hCl2 h2reg
        rw [h1b_mem] at hf2 hFnUnch2; rw [h1b_os] at hos2; rw [h1b_dev] at hdev2
        have h2mem := llmMemOk_of_frame h1mem hf2
        have h2code := h2mem.codeLoaded
        have h2_reg_eq : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 26#5 → r ≠ 27#5 →
            s2.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 hr26 hr27 => by
          rw [h2reg r (by omega) hr2, hs1b]
          have hne : ∀ k, k < 16 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
            subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
          have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
          have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
          simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hne30,
            beq_false_of_ne (hne 10 (by omega) (by omega)), beq_false_of_ne (hne 9 (by omega) (by omega)),
            beq_false_of_ne (hne 0 (by omega) (by omega)), Bool.false_eq_true, ↓reduceIte]
          exact h1_reg_eq r hr1 hr2 hr26 hr27
        have h2_x26 : s2.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride) := by
          rw [h2reg 26#5 (by decide) (by decide), hs1b]; simp [readReg64_writeReg64_gpr, h1_x26]
        have hFnTot := P.chunksTotal.2.2.1; rw [hsf] at hFnTot
        have hFnDimsOut : SurfacesHaveDims [{ c := spec.hiddenSize, h := 1, w := 1 }] fnOuts := by
          rcases (hFnTot #[xHidden] (by rw [← llmFinalNormExpectedDims_map]; exact hDimsIn) hNN hNorm).2 with ⟨outs', hEv', hD'⟩
          exact (Except.ok.inj (hEv'.symm.trans hFnEval)) ▸ hD'
        rcases hFnDimsOut with ⟨hFnOutSz, hFnDimAt⟩
        simp only [List.length_cons, List.length_nil] at hFnOutSz
        have hFn0Dim : SurfaceHasDims { c := spec.hiddenSize, h := 1, w := 1 } (fnOuts[0]'(by omega)) :=
          hFnDimAt ⟨0, by simp⟩
        rcases hFnOutMem2 with ⟨_, hFnDstAt⟩
        have hFn0Mem2 : s2.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.finalNormOutBssOff) P.L.bundle.bss.xDecBytes =
            surfaceToBytes (fnOuts[0]'(by omega)) := by
          have h0 := hFnDstAt 0 (by simp)
          simpa [hXNormOffEq] using h0
        have hFnStepsEq' : srv.execCounts.finalNormSteps = Bfn.plan.stages.size := by
          rw [hFnStepsEq, Bfn.hRodata.1, Bfn.hStepsLen]
        -- Steps 364..366: `fn_check_nan_canon` on `finalNormOutBssOff`
        have hCfg51 := llmCfg_bss_at h2mem 51 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
        have hCfg44 := llmCfg_at h2mem 44 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
        have hXDecMod2 : P.L.bundle.bss.xDecBytes % 2 = 0 := by
          have := llmSurfSpan_mod64 spec.hiddenSize 1 1; rw [P.hBssFields.2.2.2.2.2.1]; omega
        have hFnOutBounds : P.L.bundle.bss.xBufAOff ≤ P.L.bundle.finalNormOutBssOff ∧
            P.L.bundle.finalNormOutBssOff + P.L.bundle.bss.xDecBytes ≤ P.L.bundle.bss.cosScratchOff := by
          have := P.L.bssBounds.xDec_le_xBuf; rw [hXNormOffEq]
          by_cases hEv : (spec.decodeChunks.size % 2 == 0) = true <;>
            simp only [hEv, ↓reduceIte, Bool.false_eq_true] <;> split <;> omega
        have hFnOutFit : P.L.bundle.finalNormOutBssOff + P.L.bundle.bss.xDecBytes ≤ P.L.seg1MemSz := by omega
        refine ls_ldr64 364 .x0 (.gpr 19#5) 0x198#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x198#64)
          (llmBssAddr P.L P.L.bundle.finalNormOutBssOff) h2r h2pc h2code
          (by rw [h2_reg_eq 19#5 (by decide) (by decide) (by decide) (by decide), hinv.x19_eq]) hCfg51.1 hCfg51.2.1 ?_
        refine ls_ldr64 365 .x1 (.gpr 19#5) 0x160#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x160#64)
          (BitVec.ofNat 64 P.L.bundle.bss.xDecBytes) (by simp [h2r]) rfl h2code
          (by simp [readReg64_writeReg64_gpr, h2_reg_eq 19#5 (by decide) (by decide) (by decide) (by decide), hinv.x19_eq])
          hCfg44.1 hCfg44.2.1 ?_
        refine ls_bl 366 589 0x37c#64 (by simp [h2r]) rfl h2code ?_
        apply srv_with_state; intro s2b hs2b
        have h2b_mem : s2b.cpu.mem = s2.cpu.mem := by rw [hs2b]; rfl
        have h2b_os : s2b.cpu.os = s2.cpu.os := by rw [hs2b]; rfl
        have h2b_dev : s2b.dev = s2.dev := by rw [hs2b]
        refine fn_check_nan_canon_spec (ptr := llmBssAddr P.L P.L.bundle.finalNormOutBssOff)
          (retPc := pcAt 367) (n := P.L.bundle.bss.xDecBytes / 2) (by omega)
          (by rw [hs2b]; simp [h2r]) (by rw [hs2b]; rfl) (by rw [h2b_mem]; exact h2code)
          (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
          (by rw [hs2b]; simp [readReg64_writeReg64_gpr, show 2 * (P.L.bundle.bss.xDecBytes / 2) = P.L.bundle.bss.xDecBytes by omega])
          (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
          (by rw [h2b_mem]; exact llmBss_canRead h2mem (by omega))
          (by rw [h2b_mem]; exact llmBss_canWrite h2mem (by omega)) ?_
        intro s3 h3r h3pc hf3 hFnUnch3 hos3 hdev3 h3reg hFnNan
        rw [h2b_mem] at hf3 hFnUnch3 hFnNan; rw [h2b_os] at hos3; rw [h2b_dev] at hdev3
        have h3mem := llmMemOk_of_frame h2mem hf3
        have h3code := h3mem.codeLoaded
        have h3_reg_eq : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 26#5 → r ≠ 27#5 →
            s3.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 hr26 hr27 => by
          have hne : ∀ k, k < 15 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
            subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
          have hne30 : r ≠ 30#5 := by intro h; subst h; simp at hr2
          have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
          rw [h3reg r (hne 0 (by omega) (by omega)) (hne 1 (by omega) (by omega)) (hne 3 (by omega) (by omega))
            (hne 4 (by omega) (by omega)) (hne 9 (by omega) (by omega)) (hne 10 (by omega) (by omega))
            (hne 11 (by omega) (by omega)) (hne 12 (by omega) (by omega)) (hne 13 (by omega) (by omega))
            (hne 14 (by omega) (by omega)), hs2b]
          simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hne30,
            beq_false_of_ne (hne 1 (by omega) (by omega)), beq_false_of_ne (hne 0 (by omega) (by omega)),
            Bool.false_eq_true, ↓reduceIte]
          exact h2_reg_eq r hr1 hr2 hr26 hr27
        have h3_x26 : s3.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride) := by
          rw [h3reg 26#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs2b]
          simp [readReg64_writeReg64_gpr, h2_x26]
        have h3_unch_s1 : ∀ a,
            (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
            (∀ o, P.L.bundle.bss.xBufAOff ≤ o → o < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L o) →
            s3.cpu.mem.read8 a = s1.cpu.mem.read8 a := fun a haLA haScr => by
          rw [hFnUnch3 a fun j hj => by
                rw [llmBssAddr_add]
                exact haScr (P.L.bundle.finalNormOutBssOff + j) (by omega) (by omega)]
          exact hFnUnch2 a haLA (fun k hk => by have := Bfn.hScratchLe; exact haScr (P.L.bundle.bss.stageScratchOff + k) (by omega) (by omega))
            (fun p hp k hk => by
              have hpV := hDstValid.1 p hp
              exact haScr (p.1 + k) (by omega) (by omega))
        have hFn0Sz : (fnOuts[0]'(by omega)).size = P.L.bundle.bss.xDecBytes / 2 := by
          rw [surfaceHasDims_size hFn0Dim]; dsimp only
          rw [← P.hBssFields.2.2.2.2.2.1]
        have hFn0BytesEq : s2.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.finalNormOutBssOff) (2 * (P.L.bundle.bss.xDecBytes / 2)) =
            surfaceToBytes (fnOuts[0]'(by omega)) := by
          rwa [show 2 * (P.L.bundle.bss.xDecBytes / 2) = P.L.bundle.bss.xDecBytes by omega]
        have hFnNanEq : firstNaNInSurface (memReadU16Surface s2.cpu.mem (llmBssAddr P.L P.L.bundle.finalNormOutBssOff) (P.L.bundle.bss.xDecBytes / 2)) =
            firstNaNInSurface (fnOuts[0]'(by omega)) := by
          rw [← hFn0Sz]; exact firstNaNInSurface_memRead_eq (hFn0Sz ▸ hFn0BytesEq)
        have hGetDFn : fnOuts.getD 0 #[] = fnOuts[0]'(by omega) := by
          simp [Array.getD, show 0 < fnOuts.size by omega]
        have hFnSzNe1 : (fnOuts.size != 1) = false := by rw [hFnOutSz]; decide
        change (match firstNaNInSurface (memReadU16Surface s2.cpu.mem (llmBssAddr P.L P.L.bundle.finalNormOutBssOff) (P.L.bundle.bss.xDecBytes / 2)) with
          | none => s3.cpu.readReg64 .x0 = 0#64 ∧
              s3.cpu.readReg64 .x1 = BitVec.ofNat 64 (P.L.bundle.bss.xDecBytes / 2) ∧
              memReadU16Surface s3.cpu.mem (llmBssAddr P.L P.L.bundle.finalNormOutBssOff) (P.L.bundle.bss.xDecBytes / 2) =
                canonicalizeNegZeroSurface (memReadU16Surface s2.cpu.mem (llmBssAddr P.L P.L.bundle.finalNormOutBssOff) (P.L.bundle.bss.xDecBytes / 2))
          | some badIdx => s3.cpu.readReg64 .x0 = 1#64 ∧ s3.cpu.readReg64 .x1 = BitVec.ofNat 64 badIdx) at hFnNan
        cases hFFn : firstNaNInSurface (fnOuts[0]'(by omega)) with
        | some badFn =>
          rw [hFnNanEq, hFFn] at hFnNan
          rcases hFnNan with ⟨h3_x0, h3_x1⟩
          have hCfg48 := llmCfg_at h3mem 48 (by decide) (by rw [P.L.cfg_fields_eq, P.decChunksLen]; rfl)
          refine ls_cbz_false 367 .x0 0x10#64 h3r h3pc h3code (by rw [h3_x0]; decide) ?_
          refine ls_movReg 368 .x2 .x1 (BitVec.ofNat 64 badFn) (by simp [h3r]) rfl h3code (by simp [h3_x1]) ?_
          refine ls_ldr64 369 .x1 (.gpr 19#5) 0x180#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x180#64)
            (BitVec.ofNat 64 spec.decodeChunks.size) (by simp [h3r]) rfl h3code
            (by simp [readReg64_writeReg64_gpr, h3_reg_eq 19#5 (by decide) (by decide) (by decide) (by decide), hinv.x19_eq])
            hCfg48.1 hCfg48.2.1 ?_
          refine ls_b 370 446 0x130#64 (by simp [h3r]) rfl h3code ?_
          have hRunFnNan : runDecodeOneToken spec srv.execCounts origSlot pos token noLogits =
              some ({ initLlmKvSlotState spec with lastTopK := some (.nanReset spec.decodeChunks.size.toUInt32 badFn.toUInt32) },
                TOKEN_INVALID, execs0 + Bfn.plan.stages.size) := by
            unfold runDecodeOneToken; dsimp only; rw [hDecRun, hNL]; dsimp only
            rw [hsf]; dsimp only; rw [hFnEval]
            simp only [hFnSzNe1, Bool.false_eq_true, ↓reduceIte, hGetDFn, hFFn, hFnStepsEq']
          refine finishAtNan spec.decodeChunks.size.toUInt32 badFn.toUInt32 (execs0 + Bfn.plan.stages.size) _ tr2
            hRunFnNan (by simp [h3r]) rfl (hf1.trans (hf2.trans hf3))
            (fun a haLA haTop haKv => by
              change s3.cpu.mem.read8 a = s.cpu.mem.read8 a
              rw [h3_unch_s1 a haLA (fun o ho1 ho2 => haTop o (by omega) ho2),
                hUnch1 a haLA (fun o ho1 ho2 => haTop o (by omega) ho2) haKv])
            (hos3.trans (hos2.trans hos1)) (hdev3.trans (hdev2.trans hdev1))
            (by omega) (hOp2.trans hOp1) (hLd2.trans hLd1) (hCl2.trans hCl1)
            (by simp [readReg64_writeReg64_gpr]; rfl) (by simp [readReg64_writeReg64_gpr]; rfl) ?_
          intro r hr1 hr2 hr26 hr27
          have hne : ∀ k, k < 16 → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
            subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1; omega
          have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
          simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31,
            beq_false_of_ne (hne 2 (by omega) (by omega)), beq_false_of_ne (hne 1 (by omega) (by omega)),
            Bool.false_eq_true, ↓reduceIte]
          exact h3_reg_eq r hr1 hr2 hr26 hr27
        | none =>
          rw [hFnNanEq, hFFn] at hFnNan
          rcases hFnNan with ⟨h3_x0, _, h3_fnCanon⟩
          have h3_fnMem : s3.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.finalNormOutBssOff) P.L.bundle.bss.xDecBytes =
              surfaceToBytes (canonicalizeNegZeroSurface (fnOuts[0]'(by omega))) := by
            have h1 := readBytes_canonicalize_of_memRead (hFn0Sz ▸ hFn0BytesEq) (hFn0Sz ▸ h3_fnCanon)
            rwa [hFn0Sz, show 2 * (P.L.bundle.bss.xDecBytes / 2) = P.L.bundle.bss.xDecBytes by omega] at h1
          refine ls_cbz_true 367 371 .x0 0x10#64 h3r h3pc h3code h3_x0 ?_
          refine fromLmHeadStart (canonicalizeNegZeroSurface (fnOuts[0]'(by omega))) (execs0 + Bfn.plan.stages.size) _ tr2
            (surfaceHasDims_canonicalize hFn0Dim) (surfaceClean_canonicalizeNegZeroSurface hFFn) ?_
            (by simp [h3r]) rfl (hf1.trans (hf2.trans hf3)) h3_fnMem ?_
            (fun a haLA haScr haKv => by
              change s3.cpu.mem.read8 a = s.cpu.mem.read8 a
              rw [h3_unch_s1 a haLA haScr, hUnch1 a haLA haScr haKv])
            (hos3.trans (hos2.trans hos1)) (hdev3.trans (hdev2.trans hdev1))
            (by omega) (hOp2.trans hOp1) (hLd2.trans hLd1) (hCl2.trans hCl1)
            (fun r hr1 hr2 hr26 hr27 => h3_reg_eq r hr1 hr2 hr26 hr27) h3_x26
          · intro lmOut hLmRun
            unfold runDecodeOneToken; dsimp only
            change (match runDecodeChunksAux spec srv.execCounts _ _ _ pos 0 _ _ _ 0 with
              | none => none
              | some (.nanFault stage off execs) => _
              | some (.ok xHidden kCache' vCache' execs0) => _) = _
            rw [hDecRun]; dsimp only
            have hNL' : ((item.flags &&& DECODE_FLAG_NO_LOGITS) != 0) = false := hNL
            simp only [hNL', Bool.false_eq_true, ↓reduceIte, hsf, hFnEval,
              hFnSzNe1, hGetDFn, hFFn, hFnStepsEq', hLmRun]
            cases lmOut <;> rfl
          · intro l hl
            have hSIdxEq : slotIdx = item.kvSlot.toNat := rfl
            have hSlotFit' : P.L.bundle.bss.kvBaseOff + item.kvSlot.toNat * P.L.bundle.bss.kvSlotStride + P.L.bundle.bss.kvSlotStride ≤ P.L.seg1MemSz := hSlotFit
            constructor
            · rw [← (hKv' l hl).2.2.2.2.1]
              apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
              intro k hk1 _; have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
              rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
              have hIn := P.L.bssBounds.kvLayerSurface_in_slot slotIdx l hl false
              simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hIn
              rw [hSIdxEq] at hIn
              exact h3_unch_s1 _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
                (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            · rw [← (hKv' l hl).2.2.2.2.2]
              apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
              intro k hk1 _; have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
              rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add]
              have hIn := P.L.bssBounds.kvLayerSurface_in_slot slotIdx l hl true
              simp only [↓reduceIte] at hIn
              rw [hSIdxEq] at hIn
              exact h3_unch_s1 _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
                (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))


end Vane.Proofs.Elf.LlmDecodeItem
