module

import all Vane.Proofs.Elf.LlmStepRules
public import Vane.Proofs.Elf.LlmRequestDispatch.Common

public import Vane.Proofs.Elf.LlmInv
import all Vane.Proofs.Elf.LlmInv
import Vane.Proofs.Elf.LlmRequestHelpers
import Vane.Proofs.Elf.LlmPrefill
import Vane.Proofs.Elf.LlmDecodeBatch
import Vane.Proofs.Elf.ServerInv
import Vane.Proofs.Elf.LlmDecodeBatchValidate
import Vane.Proofs.Elf.LlmDecodeCoreHelpers
import Vane.Proofs.Elf.LlmLeafLoopsIo

public section

/-!
# Persistent LLM `VaneServer` Per-Request Dispatch (`Vane.Proofs.Elf.LlmRequestDispatch`)

Clause (3) (`llm_responsive`): full `AsmCore.Process.Responsive`
per-request handling at `LlmServerInv` (`pcAt 96`) for all 4
`LlmServerReq` kinds (`freeSlot`, `prefillChunk`, `decodeBatch`, `badTag`)
under arbitrary short `read`/`write` splits and finite `-EINTR`.
-/

namespace Vane.Proofs.Elf.LlmRequest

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
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmInv
open Vane.Proofs.Elf.LlmDecodeCore
open Vane.Proofs.Elf.LlmPrefill
open Vane.Proofs.Elf.LlmDecodeBatch

set_option maxHeartbeats 1200000 in
private theorem llm_responsive_freeSlot {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {ctx : LlmLoadedCtx P.L} {σ : LlmServerState} {s : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {reqId : UInt64} {kvSlot : UInt32} {trailing : List (BitVec 8)}
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hpc : s.cpu.pc = pcAt 96)
    (hOpenCnt : aneOpenCount tr = P.L.bundle.numProgs)
    (hCloseCnt : aneCloseCount tr = 0)
    (hSlotsOut : ∀ fd : BitVec 64, (∀ j < P.L.bundle.numProgs, fd ≠ BitVec.ofNat 64 (5 + j)) → s.dev.ane.slots fd = none)
    (hDrop0 : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = encodeLlmServerReq (.freeSlot reqId kvSlot) ++ trailing) :
    VaneServerStepReachesTrace .h17 (llmReqDone P σ s tr (.freeSlot reqId kvSlot) trailing) s tr := by
    have hOrd := llmBss_chain_order P.L
    have hSegLt := llmBss_seg1MemSz_lt64 P.L
    have hReqGe := P.L.bssBounds.reqBuf_ge_decode
    have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
    have hMaxSlotsLt := specValid_maxSlotsLt P.specValid
    have hTIV : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl
    have hZextU32 := zext_u32_to_u64
    have hFinishErr := fun {s' errCode ev} => llm_finish_err (P := P) (ctx := ctx) (σ := σ) (s := s) (s' := s') (tr := tr)
      (wBase := wBase) (shmBase := shmBase) (req := .freeSlot reqId kvSlot) (trailing := trailing) (errCode := errCode) (ev := ev)
      hOpenCnt hCloseCnt hSlotsOut
    have hFinishOk := fun {s' tr' σ' resp expectedExecs ev} => llm_finish_ok (P := P) (ctx := ctx) (σ := σ) (σ' := σ') (s := s) (s' := s')
      (tr := tr) (tr' := tr') (wBase := wBase) (shmBase := shmBase) (req := .freeSlot reqId kvSlot) (trailing := trailing)
      (resp := resp) (expectedExecs := expectedExecs) (ev := ev) hOpenCnt hCloseCnt hSlotsOut
    have hEnc : encodeLlmServerReq (.freeSlot reqId kvSlot) ++ trailing =
        encodePacketHeader { tag := TAG_FREE_SLOT, reqId := reqId } ++ (encodeU32LE kvSlot ++ trailing) := by
      simp [encodeLlmServerReq, encodeVaneRequest, List.append_assoc]
    refine llm_read_hdr_from_96 (hdr := { tag := TAG_FREE_SLOT, reqId := reqId }) (rest := encodeU32LE kvSlot ++ trailing)
      hinv hpc (hEnc ▸ hDrop0) ?_
    intro s1 h1_inv h1pc h1Tag h1ReqId h1Drop h1Ane h1Shm ⟨ev1, h1Tr, h1Out, h1Err⟩
    have h1mem := h1_inv.memOk; have h1code := h1mem.codeLoaded
    have hCfg6_1 := llmCfg_bss_at h1mem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    -- Dispatch `tag = 4` → `handle_free (113)`
    refine ls_ldr64 103 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
      (llmBssAddr P.L P.L.bundle.bss.reqBufOff) h1_inv.running h1pc h1code (by rw [h1_inv.x19_eq]) hCfg6_1.1 hCfg6_1.2.1 ?_
    refine ls_ldr32 104 .x10 .x9 0#64 (llmBssAddr P.L P.L.bundle.bss.reqBufOff) TAG_FREE_SLOT.toBitVec
      (by simp [h1_inv.running]) rfl h1code (by simp [readReg64_writeReg64_gpr]) (llmBss_canRead h1mem (by omega)) h1Tag ?_
    refine ls_cmpImm 105 .x10 2#12 false (by simp [h1_inv.running]) rfl h1code ?_
    refine ls_bCond_false 106 .EQ 0x88#64 (by simp [h1_inv.running]) rfl h1code
      (by simp [readReg64_writeReg64_gpr]; decide) ?_
    refine ls_cmpImm 107 .x10 3#12 false (by simp [h1_inv.running]) rfl h1code ?_
    refine ls_bCond_false 108 .EQ 0x2a0#64 (by simp [h1_inv.running]) rfl h1code
      (by simp [readReg64_writeReg64_gpr]; decide) ?_
    refine ls_cmpImm 109 .x10 4#12 false (by simp [h1_inv.running]) rfl h1code ?_
    refine ls_bCond_true 110 113 .EQ 0xc#64 (by simp [h1_inv.running]) rfl h1code
      (by simp [readReg64_writeReg64_gpr]; decide) ?_
    -- Read 4 B `kvSlot` into `reqBuf + 16` (`113..118`)
    refine ls_ldr64 113 .x0 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
      (llmBssAddr P.L P.L.bundle.bss.reqBufOff) (by simp [h1_inv.running]) rfl h1code
      (by simp [readReg64_writeReg64_gpr, h1_inv.x19_eq]) hCfg6_1.1 hCfg6_1.2.1 ?_
    refine ls_addImm 114 .x0 .x0 16#12 false (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16))
      (by simp [h1_inv.running]) rfl h1code
      (by simp [readReg64_writeReg64_gpr, show BitVec.zeroExtend 64 16#12 = BitVec.ofNat 64 16 from rfl, llmBssAddr_add]) ?_
    refine ls_movz 115 .x1 4#16 0 4#64 (by simp [h1_inv.running]) rfl h1code ?_
    refine ls_movz 116 .x2 0#16 0 0#64 (by simp [h1_inv.running]) rfl h1code ?_
    refine ls_bl 117 541 0x6a0#64 (by simp [h1_inv.running]) rfl h1code ?_
    apply srv_with_state; intro s1b hs1b
    have h1b_mem : s1b.cpu.mem = s1.cpu.mem := by rw [hs1b]; rfl
    have h1b_os : s1b.cpu.os = s1.cpu.os := by rw [hs1b]; rfl
    have h1b_dev : s1b.dev = s1.dev := by rw [hs1b]
    rcases h1_inv.fd0 with ⟨d0, hfd0, hdk0, hdr0⟩
    have hReqGe := P.L.bssBounds.reqBuf_ge_decode
    have hva16 : (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)).toNat + 4 ≤ USER_VA_LIMIT := by
      unfold llmBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    refine fn_read_exact_full (dst := llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) (retPc := pcAt 118)
      (allowClean := 0#64) (len := 4) (chunk := encodeU32LE kvSlot) (rest := trailing) (d0 := d0)
      hva16 (by simp [encodeU32LE]) (by rw [hs1b]; simp [h1_inv.running]) (by rw [hs1b]; rfl) (h1b_mem ▸ h1code)
      (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
      (by rw [h1b_mem]; exact llmBss_canWrite h1mem (by omega))
      (by rw [h1b_os]; exact hfd0) hdk0 hdr0 (by rw [h1b_os]; exact h1Drop) ?_
    intro s2 h2r h2pc h2x0 hf2' h2Bytes h2Out' h2Drop h2Q h2SC h2Fd0 h2Fds h2Ane' h2Tr' h2Reg
    have hf2 : MemFramePreserved s1.cpu.mem s2.cpu.mem := h1b_mem ▸ hf2'
    have h2_inv_shm := llmExecInv_of_read_reqBuf (off := 16) (len := 4) h1_inv (by omega) h2r hf2
      (fun a ha => (h2Out' a ha).trans (by rw [h1b_mem]))
      (h2Q.trans (by rw [h1b_os])) (h2SC.trans (by rw [h1b_os])) h2Fd0
      (fun fd hfd => (h2Fds fd hfd).trans (by rw [h1b_os]))
      (h2Ane'.trans (by rw [h1b_dev]))
      (fun r hr => by
        have hne : ∀ k < 15, r ≠ BitVec.ofNat 5 k := fun k hk heq => by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
            (have := congrArg BitVec.toNat heq; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
        rw [h2Reg r (hne 0 (by omega)) (hne 1 (by omega)) (hne 2 (by omega)) (hne 8 (by omega))
            (hne 9 (by omega)) (hne 10 (by omega)) (hne 11 (by omega)) (hne 12 (by omega)) (hne 14 (by omega)), hs1b]
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr])
    have h2_inv := h2_inv_shm.1
    have h2Shm := llm_shmUnchanged_trans hinv h1_inv h2_inv h1Shm h2_inv_shm.2
    have h2Ane : s2.dev.ane = s.dev.ane := (h2Ane'.trans (by rw [h1b_dev])).trans h1Ane
    rcases h2Tr' with ⟨ev2, h2TrEq, h2Out, h2Err⟩
    rw [h1b_os] at h2TrEq
    have h2TrTot : s2.cpu.os.trace = s.cpu.os.trace ++ (ev1 ++ ev2) := by rw [h2TrEq, h1Tr, List.append_assoc]
    have h2OutTot : stdoutBytesOfTrace (ev1 ++ ev2) = [] := by rw [stdoutBytesOfTrace_append, h1Out, h2Out]; rfl
    have h2ErrTot : stderrBytesOfTrace (ev1 ++ ev2) = [] := by rw [stderrBytesOfTrace_append, h1Err, h2Err]; rfl
    have h2Slot : s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) = kvSlot.toBitVec :=
      read32_of_readBytes_u32 h2Bytes
    have h2ReqId : s2.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec := by
      rw [← h1ReqId]; refine read64_eq_of_read8 fun k hk => ?_
      rw [llmBssAddr_add]; exact (h2Out' _ fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).trans (by rw [h1b_mem])
    have h2mem := h2_inv.memOk; have h2code := h2mem.codeLoaded
    have hCfg6_2 := llmCfg_bss_at h2mem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    have hCfg15_2 := llmCfg_at h2mem 15 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    refine ls_cbnz_false 118 .x0 0x614#64 h2r h2pc h2code h2x0 ?_
    refine ls_ldr64 119 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
      (llmBssAddr P.L P.L.bundle.bss.reqBufOff) (by simp [h2r]) rfl h2code (by simp [h2_inv.x19_eq]) hCfg6_2.1 hCfg6_2.2.1 ?_
    refine ls_ldr32 120 (.gpr 24#5) .x9 0x10#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) kvSlot.toBitVec
      (by simp [h2r]) rfl h2code (by simp [readReg64_writeReg64_gpr, llmBssAddr_add]) (llmBss_canRead h2mem (by omega)) h2Slot ?_
    refine ls_ldr64 121 .x10 (.gpr 19#5) 0x78#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x78#64)
      (BitVec.ofNat 64 spec.maxSlots) (by simp [h2r]) rfl h2code
      (by simp [readReg64_writeReg64_gpr, h2_inv.x19_eq]) hCfg15_2.1 hCfg15_2.2.1 ?_
    refine ls_cmpReg 122 (.gpr 24#5) .x10 (by simp [h2r]) rfl h2code ?_
    by_cases hBadSlot : kvSlot.toNat ≥ spec.maxSlots
    · have hCondT : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 kvSlot.toNat) (~~~BitVec.ofNat 64 spec.maxSlots) true).2 = true := by
        rw [(condHolds_after_cmp64 _ _).2.2.1]
        have hx : kvSlot.toNat < 2 ^ 64 := Nat.lt_trans kvSlot.toBitVec.isLt (by decide)
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega)]
        simp [hBadSlot]
      refine ls_bCond_true 123 489 .CS 0x5b8#64 (by simp [h2r]) rfl h2code
        (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
              show (24#5 == 31#5) = false by decide, show (10#5 == 31#5) = false by decide,
              show (24#5 == 10#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
              hZextU32]; exact hCondT) ?_
      apply srv_with_state; intro s2b hs2b
      have h2b_inv : LlmExecInv P ctx σ s2b P.L.bundle.numProgs wBase shmBase :=
        llmExecInv_of_unchanged h2_inv (by rw [hs2b]; simp [h2r]) (by rw [hs2b]; rfl) (by rw [hs2b]; rfl) (by rw [hs2b])
          (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs2b, readReg64_writeReg64_gpr])
      refine llm_send_err_bad_slot (reqId := reqId) h2b_inv (by rw [hs2b]; rfl) (by rw [hs2b]; exact h2ReqId) ?_
      intro s3 h3_inv h3pc h3fs h3ane h3shm ⟨ev3, h3tr, h3out, h3err⟩
      have hStepEq : llmServerSpecStep spec srv.execCounts σ (.freeSlot reqId kvSlot) = .reject ERR_BAD_SLOT := by
        unfold llmServerSpecStep; simp [hBadSlot]
      exact hFinishErr (errCode := ERR_BAD_SLOT) (ev := (ev1 ++ ev2) ++ ev3) hStepEq h3_inv h3pc
        (by rw [h3fs, hs2b]; exact h2Drop) (h3ane.trans (by rw [hs2b]; exact h2Ane))
        (llm_shmUnchanged_trans hinv h2_inv h3_inv h2Shm (llm_shmUnchanged_trans h2_inv h2b_inv h3_inv
          (llmShmUnchanged_of_readBytes h2_inv h2b_inv fun _ _ => by rw [hs2b]; rfl) h3shm))
        (by rw [h3tr, hs2b]; change s2.cpu.os.trace ++ ev3 = _; rw [h2TrTot, List.append_assoc])
        (by rw [stdoutBytesOfTrace_append, h2OutTot, h3out]; rfl)
        (by rw [stderrBytesOfTrace_append, h2ErrTot, h3err]; rfl)
    · have hSlotLt : kvSlot.toNat < spec.maxSlots := by omega
      have hCondF : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 kvSlot.toNat) (~~~BitVec.ofNat 64 spec.maxSlots) true).2 = false := by
        rw [(condHolds_after_cmp64 _ _).2.2.1]
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        simp [show ¬(spec.maxSlots ≤ kvSlot.toNat) by omega]
      refine ls_bCond_false 123 .CS 0x5b8#64 (by simp [h2r]) rfl h2code
        (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
              show (24#5 == 31#5) = false by decide, show (10#5 == 31#5) = false by decide,
              show (24#5 == 10#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
              hZextU32]; exact hCondF) ?_
      refine ls_movReg 124 .x0 (.gpr 24#5) (BitVec.ofNat 64 kvSlot.toNat) (by simp [h2r]) rfl h2code
        (by simp [readReg64_writeReg64_gpr, hZextU32]) ?_
      refine ls_bl 125 748 0x9bc#64 (by simp [h2r]) rfl h2code ?_
      apply srv_with_state; intro s2b hs2b
      have h2b_mem : s2b.cpu.mem = s2.cpu.mem := by rw [hs2b]; rfl
      have h2b_os : s2b.cpu.os = s2.cpu.os := by rw [hs2b]; rfl
      have h2b_dev : s2b.dev = s2.dev := by rw [hs2b]
      have hSlotFit := llmBss_kvSlot_fit P.L hSlotLt
      have hStrideMod8 : P.L.bundle.bss.kvSlotStride % 8 = 0 := by
        rw [P.L.bssBounds.kvSlotStride_eq, P.hBssFields.2.1]
        have h64 := llmSurfSpan_mod64 spec.numKVHeads (spec.ctxLen - 1) spec.headDim
        have h8 : llmSurfSpan spec.numKVHeads (spec.ctxLen - 1) spec.headDim % 8 = 0 := by omega
        rw [Nat.mul_mod, h8]; simp
      have hCfg37_2 := llmCfg_bss_at h2mem 37 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
      have hCfg38_2 := llmCfg_at h2mem 38 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
      refine fn_zero_kv_slot_spec (cfgPtr := BitVec.ofNat 64 LLM_CFG_VADDR)
        (kvBaseAddr := llmBssAddr P.L P.L.bundle.bss.kvBaseOff) (retPc := pcAt 126)
        (kvSlot := kvSlot.toNat) (kvSlotStride := P.L.bundle.bss.kvSlotStride)
        hStrideMod8 (by omega) (by omega) (by rw [hs2b]; simp [h2r]) (by rw [hs2b]; rfl) (h2b_mem ▸ h2code)
        (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
        (by rw [hs2b]; simp [readReg64_writeReg64_gpr, h2_inv.x19_eq])
        (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
        (h2b_mem ▸ hCfg38_2) (h2b_mem ▸ hCfg37_2)
        (by rw [h2b_mem, llmBssAddr_add]; exact llmBss_canWrite h2mem (by omega)) ?_
      intro s3 h3r h3pc hf3' hZero3 hOut3' h3os' h3dev' h3reg
      have hf3 : MemFramePreserved s2.cpu.mem s3.cpu.mem := h2b_mem ▸ hf3'
      have h3os : s3.cpu.os = s2.cpu.os := h3os'.trans h2b_os
      have h3dev : s3.dev = s2.dev := h3dev'.trans h2b_dev
      have h3mem := llmMemOk_of_frame h2mem hf3; have h3code := h3mem.codeLoaded
      have h3_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
          s3.cpu.readReg64 (.gpr r) = s2.cpu.readReg64 (.gpr r) := fun r hr => by
        have hlo : 16 ≤ r.toNat := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        have hhi : r.toNat ≤ 28 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [h3reg r hlo hhi, hs2b]
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr]
      have h3_x24 : s3.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 kvSlot.toNat := by
        rw [h3reg 24#5 (by decide) (by decide), hs2b]; simp [readReg64_writeReg64_gpr, hZextU32]
      have hOut3 : ∀ a, (∀ j < P.L.bundle.bss.kvSlotStride,
          a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + kvSlot.toNat * P.L.bundle.bss.kvSlotStride + j)) →
          s3.cpu.mem.read8 a = s2.cpu.mem.read8 a := fun a ha =>
        (hOut3' a fun j hj => by rw [llmBssAddr_add, llmBssAddr_add]; exact ha j hj).trans (by rw [h2b_mem])
      -- Steps 126..139: `slotPos[kvSlot] := 0`, build 20 B `TAG_FREE_OK`, jump `502`
      have hSlotPosGe := P.L.bssBounds.slotPos_ge; have hRespGe := P.L.bssBounds.respBuf_ge
      have hSlotShl3 : (BitVec.ofNat 64 kvSlot.toNat) <<< 3 = BitVec.ofNat 64 (8 * kvSlot.toNat) :=
        bv64_shl_nat (by omega)
      have hCfg9_3 := llmCfg_bss_at h3mem 9 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
      have hCfg6_3 := llmCfg_bss_at h3mem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
      have hCfg7_3 := llmCfg_bss_at h3mem 7 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
      refine ls_ldr64 126 .x9 (.gpr 19#5) 0x48#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x48#64)
        (llmBssAddr P.L P.L.bundle.bss.slotPosOff) h3r h3pc h3code (by rw [h3_regs 19#5 (by simp), h2_inv.x19_eq]) hCfg9_3.1 hCfg9_3.2.1 ?_
      refine ls_addRegLsl 127 .x9 .x9 (.gpr 24#5) 3 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat))
        (by simp [h3r]) rfl h3code (by simp [readReg64_writeReg64_gpr, h3_x24, hSlotShl3, llmBssAddr_add]) ?_
      have hcwPos : s3.cpu.mem.canWrite (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat)) 8 = true :=
        llmBss_canWrite h3mem (by omega)
      refine ls_str64 128 .xzr .x9 0#64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat)) 0#64
        (by simp [h3r]) rfl h3code (by simp [readReg64_writeReg64_gpr]) rfl hcwPos ?_
      apply srv_with_state; intro s3p hs3p
      have h3p_mem : s3p.cpu.mem = s3.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat)) 0#64 := by rw [hs3p]; rfl
      have h3p_os : s3p.cpu.os = s2.cpu.os := by rw [hs3p]; exact h3os
      have h3p_dev : s3p.dev = s2.dev := by rw [hs3p]; exact h3dev
      have h3pr : s3p.cpu.status = .Running := by rw [hs3p]; simp [h3r]
      have h3p_x24 : s3p.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 kvSlot.toNat := by rw [hs3p]; simp [readReg64_writeReg64_gpr, h3_x24]
      have h3p_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
          s3p.cpu.readReg64 (.gpr r) = s2.cpu.readReg64 (.gpr r) := fun r hr => by
        rw [hs3p]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          · simp [readReg64_writeReg64_gpr]; exact h3_regs _ (by simp)
      have hfwPos := memFramePreserved_write64 0#64 hcwPos
      have h4mem := llmMemOk_of_frame h3mem hfwPos; have h4code := h4mem.codeLoaded
      let respBase := llmBssAddr P.L P.L.bundle.bss.respBufOff
      refine ls_ldr64 129 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
        (llmBssAddr P.L P.L.bundle.bss.reqBufOff) h3pr (by rw [hs3p]; rfl) (h3p_mem ▸ h4code)
        (by rw [h3p_regs 19#5 (by simp), h2_inv.x19_eq]) (h3p_mem ▸ (hCfg6_3.of_frame hfwPos).1) (h3p_mem ▸ (hCfg6_3.of_frame hfwPos).2.1) ?_
      refine ls_ldr64 130 .x10 (.gpr 19#5) 0x38#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x38#64)
        respBase (by simp [h3pr]) rfl (h3p_mem ▸ h4code)
        (by simp [readReg64_writeReg64_gpr, h3p_regs 19#5 (by simp), h2_inv.x19_eq]) (h3p_mem ▸ (hCfg7_3.of_frame hfwPos).1) (h3p_mem ▸ (hCfg7_3.of_frame hfwPos).2.1) ?_
      refine ls_movz 131 .x11 0x84#16 0 0x84#64 (by simp [h3pr]) rfl (h3p_mem ▸ h4code) ?_
      have hcw0 : (s3.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat)) 0#64).canWrite respBase 4 = true :=
        llmBss_canWrite h4mem (by omega)
      refine ls_str32 132 .x11 .x10 0#64 respBase TAG_FREE_OK.toBitVec (by simp [h3pr]) rfl (h3p_mem ▸ h4code)
        (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr]; rfl) (h3p_mem ▸ hcw0) ?_
      apply srv_with_state; intro s3a hs3a
      have h3a_mem : s3a.cpu.mem = (s3.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat)) 0#64).write32 respBase TAG_FREE_OK.toBitVec := by
        rw [hs3a, ← h3p_mem]; rfl
      have h3a_os : s3a.cpu.os = s2.cpu.os := by rw [hs3a]; exact h3p_os
      have h3a_dev : s3a.dev = s2.dev := by rw [hs3a]; exact h3p_dev
      have h3ar : s3a.cpu.status = .Running := by rw [hs3a]; simp [h3pr]
      have h3a_x9 : s3a.cpu.readReg64 .x9 = llmBssAddr P.L P.L.bundle.bss.reqBufOff := by rw [hs3a]; simp [readReg64_writeReg64_gpr]
      have h3a_x10 : s3a.cpu.readReg64 .x10 = respBase := by rw [hs3a]; simp [readReg64_writeReg64_gpr]
      have h3a_x24 : s3a.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 kvSlot.toNat := by rw [hs3a]; simp [readReg64_writeReg64_gpr, h3p_x24]
      have h3a_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
          s3a.cpu.readReg64 (.gpr r) = s2.cpu.readReg64 (.gpr r) := fun r hr => by
        rw [hs3a]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          · simp [readReg64_writeReg64_gpr]; exact h3p_regs _ (by simp)
      have hfw1 := hfwPos.trans (memFramePreserved_write32 TAG_FREE_OK.toBitVec hcw0)
      have hcw4 : ((s3.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat)) 0#64).write32 respBase TAG_FREE_OK.toBitVec).canWrite (respBase + 4#64) 4 = true := by
        have h := hfw1.canWrite (llmBss_canWrite h3mem (off := P.L.bundle.bss.respBufOff + 4) (len := 4) (by omega))
        rwa [show respBase + 4#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 4) by
          dsimp only [respBase]; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, llmBssAddr_add]]
      refine ls_str32 133 .xzr .x10 4#64 (respBase + 4#64) 0#32 h3ar (by rw [hs3a]; rfl) (h3a_mem ▸ hfw1.codeLoaded h3code)
        (by simp [h3a_x10]) rfl (h3a_mem ▸ hcw4) ?_
      apply srv_with_state; intro s3b hs3b
      have h3b_mem : s3b.cpu.mem = ((s3.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat)) 0#64).write32 respBase TAG_FREE_OK.toBitVec).write32 (respBase + 4#64) 0#32 := by
        rw [hs3b, ← h3a_mem]; rfl
      have h3b_os : s3b.cpu.os = s2.cpu.os := by rw [hs3b]; exact h3a_os
      have h3b_dev : s3b.dev = s2.dev := by rw [hs3b]; exact h3a_dev
      have h3br : s3b.cpu.status = .Running := by rw [hs3b]; simp [h3ar]
      have h3b_x9 : s3b.cpu.readReg64 .x9 = llmBssAddr P.L P.L.bundle.bss.reqBufOff := by rw [hs3b]; exact h3a_x9
      have h3b_x10 : s3b.cpu.readReg64 .x10 = respBase := by rw [hs3b]; exact h3a_x10
      have h3b_x24 : s3b.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 kvSlot.toNat := by rw [hs3b]; exact h3a_x24
      have h3b_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
          s3b.cpu.readReg64 (.gpr r) = s2.cpu.readReg64 (.gpr r) := fun r hr => by rw [hs3b]; exact h3a_regs r hr
      have hfw2 := hfw1.trans (memFramePreserved_write32 0#32 hcw4)
      have hReqId_w2 : (((s3.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat)) 0#64).write32 respBase TAG_FREE_OK.toBitVec).write32 (respBase + 4#64) 0#32).read64
          (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec := by
        rw [← h2ReqId]; refine read64_eq_of_read8 fun k hk => ?_
        have h4p : respBase + 4#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 4) := by
          dsimp only [respBase]; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, llmBssAddr_add]
        rw [h4p, llmBssAddr_add,
            read8_write32_ne _ _ (fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
            read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
            read8_write64_ne _ _ (fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
            hOut3 _ (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
      refine ls_ldr64 134 .x11 .x9 8#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) reqId.toBitVec
        h3br (by rw [hs3b]; rfl) (h3b_mem ▸ hfw2.codeLoaded h3code) (by simp [h3b_x9, llmBssAddr_add])
        (h3b_mem ▸ hfw2.canRead (llmBss_canRead h3mem (by omega))) (h3b_mem ▸ hReqId_w2) ?_
      have hcw8 : (((s3.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat)) 0#64).write32 respBase TAG_FREE_OK.toBitVec).write32 (respBase + 4#64) 0#32).canWrite (respBase + 8#64) 8 = true := by
        have h := hfw2.canWrite (llmBss_canWrite h3mem (off := P.L.bundle.bss.respBufOff + 8) (len := 8) (by omega))
        rwa [show respBase + 8#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 8) by
          dsimp only [respBase]; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, llmBssAddr_add]]
      refine ls_str64 135 .x11 .x10 8#64 (respBase + 8#64) reqId.toBitVec
        (by simp [h3br]) rfl (h3b_mem ▸ hfw2.codeLoaded h3code) (by simp [readReg64_writeReg64_gpr, h3b_x10])
        (by simp [readReg64_writeReg64_gpr]) (h3b_mem ▸ hcw8) ?_
      apply srv_with_state; intro s3c hs3c
      have h3c_mem : s3c.cpu.mem = (((s3.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat)) 0#64).write32 respBase TAG_FREE_OK.toBitVec).write32 (respBase + 4#64) 0#32).write64 (respBase + 8#64) reqId.toBitVec := by
        rw [hs3c, ← h3b_mem]; rfl
      have h3c_os : s3c.cpu.os = s2.cpu.os := by rw [hs3c]; exact h3b_os
      have h3c_dev : s3c.dev = s2.dev := by rw [hs3c]; exact h3b_dev
      have h3cr : s3c.cpu.status = .Running := by rw [hs3c]; simp [h3br]
      have h3c_x10 : s3c.cpu.readReg64 .x10 = respBase := by rw [hs3c]; simp [readReg64_writeReg64_gpr, h3b_x10]
      have h3c_x24 : s3c.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 kvSlot.toNat := by rw [hs3c]; simp [readReg64_writeReg64_gpr, h3b_x24]
      have h3c_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
          s3c.cpu.readReg64 (.gpr r) = s2.cpu.readReg64 (.gpr r) := fun r hr => by
        rw [hs3c]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          · simp [readReg64_writeReg64_gpr]; exact h3b_regs _ (by simp)
      have hfw3 := hfw2.trans (memFramePreserved_write64 reqId.toBitVec hcw8)
      have hcw16 : ((((s3.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat)) 0#64).write32 respBase TAG_FREE_OK.toBitVec).write32 (respBase + 4#64) 0#32).write64 (respBase + 8#64) reqId.toBitVec).canWrite (respBase + 16#64) 4 = true := by
        have h := hfw3.canWrite (llmBss_canWrite h3mem (off := P.L.bundle.bss.respBufOff + 16) (len := 4) (by omega))
        rwa [show respBase + 16#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 16) by
          dsimp only [respBase]; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, llmBssAddr_add]]
      have hKvTrunc : (BitVec.ofNat 64 kvSlot.toNat).truncate 32 = kvSlot.toBitVec := by
        apply BitVec.eq_of_toNat_eq; have hKvLt : kvSlot.toNat < 2 ^ 32 := kvSlot.toBitVec.isLt
        simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : kvSlot.toNat < 2 ^ 64), Nat.mod_eq_of_lt hKvLt]; rfl
      refine ls_str32 136 (.gpr 24#5) .x10 16#64 (respBase + 16#64) kvSlot.toBitVec
        h3cr (by rw [hs3c]; rfl) (h3c_mem ▸ hfw3.codeLoaded h3code) (by simp [h3c_x10])
        (by simp [h3c_x24, hKvTrunc]) (h3c_mem ▸ hcw16) ?_
      have hfw4 := hfw3.trans (memFramePreserved_write32 kvSlot.toBitVec hcw16)
      refine ls_movReg 137 .x0 .x10 respBase (by simp [h3cr]) rfl (h3c_mem ▸ hfw4.codeLoaded h3code)
        (by simp [h3c_x10]) ?_
      refine ls_movz 138 .x1 20#16 0 20#64 (by simp [h3cr]) rfl (h3c_mem ▸ hfw4.codeLoaded h3code) ?_
      refine ls_b 139 502 0x5ac#64 (by simp [h3cr]) rfl (h3c_mem ▸ hfw4.codeLoaded h3code) ?_
      apply srv_with_state; intro s4 hs4
      have h4_mem : s4.cpu.mem =
          (((((s3.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat)) 0#64).write32
            respBase TAG_FREE_OK.toBitVec).write32 (respBase + 4#64) 0#32).write64
            (respBase + 8#64) reqId.toBitVec).write32 (respBase + 16#64) kvSlot.toBitVec) := by rw [hs4, ← h3c_mem]; rfl
      have h4_unch : ∀ a,
          (∀ k < 20, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + k)) →
          (∀ k < 8, a ≠ llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat + k)) →
          (∀ j < P.L.bundle.bss.kvSlotStride,
            a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + kvSlot.toNat * P.L.bundle.bss.kvSlotStride + j)) →
          s4.cpu.mem.read8 a = s2.cpu.mem.read8 a := fun a haR haP haK => by
        rw [h4_mem,
            read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, llmBssAddr_add, llmBssAddr_add, Nat.add_assoc]; exact haR (16 + j) (by omega)),
            read8_write64_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, llmBssAddr_add, llmBssAddr_add, Nat.add_assoc]; exact haR (8 + j) (by omega)),
            read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, llmBssAddr_add, llmBssAddr_add, Nat.add_assoc]; exact haR (4 + j) (by omega)),
            read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [llmBssAddr_add]; exact haR j (by omega)),
            read8_write64_ne _ _ (fun j hj => by rw [llmBssAddr_add]; exact haP j (by omega)),
            hOut3 a haK]
      let σ' := σ.setSlot kvSlot.toNat (initLlmKvSlotState spec)
      have hKvLtSz : kvSlot.toNat < σ.slots.size := h2_inv.slotsSize.symm ▸ hSlotLt
      have h4_inv : LlmExecInv P ctx σ' s4 P.L.bundle.numProgs wBase shmBase := by
        refine llmExecInv_of_frame h2_inv (by rw [hs4]; simp [h3cr]) (hf3.trans (h4_mem ▸ hfw4))
          (by rw [hs4]; exact congrArg (·.fs) h3c_os)
          (by rw [hs4]; exact congrArg VaneDeviceState.ane h3c_dev)
          (fun r hr => by
            rw [hs4]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
              · simp [readReg64_writeReg64_gpr]; exact h3c_regs _ (by simp))
          (fun j hj => by
            rw [← h2_inv.slotFdsMem j hj]; refine read64_eq_of_read8 fun k hk => ?_
            rw [llmBssAddr_add]; exact h4_unch _ (fun m hm => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
              (fun m hm => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
              (fun m hm => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)))
          (by simp [σ', LlmServerState.setSlot, h2_inv.slotsSize, hSlotLt]) ?_
        intro si hsi
        by_cases hEq : si = kvSlot.toNat
        · subst hEq
          have hAt : σ'.slots[kvSlot.toNat]'(by simp [σ', LlmServerState.setSlot, h2_inv.slotsSize, hSlotLt]) = initLlmKvSlotState spec := by
            simp only [σ', LlmServerState.setSlot, hKvLtSz, ↓reduceDIte, Array.getElem_set_self]
          rw [hAt]
          refine llmSlotMatchesMem_init P hsi ?_ ?_
          · rw [h4_mem]
            refine (read64_eq_of_read8 (m2 := s3.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat)) 0#64) fun k hk => ?_).trans (read64_write64_self _ _ _)
            rw [read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; exact (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm),
                read8_write64_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; exact (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm),
                read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; exact (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm),
                read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [llmBssAddr_add, llmBssAddr_add]; exact (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm)]
          · intro o ho
            rw [h4_mem,
                read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, llmBssAddr_add, llmBssAddr_add]; exact (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm),
                read8_write64_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, llmBssAddr_add, llmBssAddr_add]; exact (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm),
                read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, llmBssAddr_add, llmBssAddr_add]; exact (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm),
                read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [llmBssAddr_add]; exact (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm),
                read8_write64_ne _ _ (fun j hj => by rw [llmBssAddr_add]; exact (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm)]
            have hz := hZero3 o ho; rwa [llmBssAddr_add, llmBssAddr_add] at hz
        · have hAt : σ'.slots[si]'(by simp [σ', LlmServerState.setSlot, h2_inv.slotsSize, hSlotLt, hsi]) =
              σ.slots[si]'(h2_inv.slotsSize.symm ▸ hsi) := by
            simp only [σ', LlmServerState.setSlot, hKvLtSz, ↓reduceDIte, Array.getElem_set, Ne.symm hEq, ↓reduceIte]
          rw [hAt]
          have hSiFit := llmBss_kvSlot_fit P.L hsi
          refine llmSlotMatchesMem_of_eq (h2_inv.slotsMatch si hsi)
            (fun k hk => h4_unch _ (fun m hm => (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm)
              (fun m hm => by
                by_cases hlt : si < kvSlot.toNat
                · exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
                · exact (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm)
              (fun m hm => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)))
            (fun o ho => h4_unch _ (fun m hm => (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm)
              (fun m hm => (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm)
              (fun m hm => by
                by_cases hlt : si < kvSlot.toNat
                · have h1 : (si + 1) * P.L.bundle.bss.kvSlotStride ≤ kvSlot.toNat * P.L.bundle.bss.kvSlotStride :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at h1
                  exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
                · have h1 : (kvSlot.toNat + 1) * P.L.bundle.bss.kvSlotStride ≤ si * P.L.bundle.bss.kvSlotStride :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, Nat.one_mul] at h1
                  exact (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm))
      have h4_bytes : s4.cpu.mem.readBytes respBase 20 = encodeVaneResponse (.freeOk reqId kvSlot) := by
        unfold encodeVaneResponse
        refine readBytes_20b_resp_eq ?_ ?_ ?_ ?_
        · rw [h4_mem]
          refine (read32_eq_of_read8 (m2 := (s3.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat)) 0#64).write32 respBase TAG_FREE_OK.toBitVec) fun k hk => ?_).trans (read32_write32_self _ _ _)
          rw [read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
              read8_write64_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
              read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
        · rw [h4_mem]
          refine (read32_eq_of_read8 (m2 := ((s3.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat)) 0#64).write32 respBase TAG_FREE_OK.toBitVec).write32 (respBase + 4#64) 0#32) fun k hk => ?_).trans (read32_write32_self _ _ _)
          rw [read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
              read8_write64_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
        · rw [h4_mem]
          refine (read64_eq_of_read8 (m2 := (((s3.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat)) 0#64).write32 respBase TAG_FREE_OK.toBitVec).write32 (respBase + 4#64) 0#32).write64 (respBase + 8#64) reqId.toBitVec) fun k hk => ?_).trans (read64_write64_self _ _ _)
          exact read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
        · rw [h4_mem, read32_write32_self]
      refine llm_send_resp_and_loop (len := 20) (by omega) h4_inv (by rw [hs4]; rfl)
        (by rw [hs4]; simp [readReg64_writeReg64_gpr]; rfl) (by rw [hs4]; simp [readReg64_writeReg64_gpr]) ?_
      intro s5 h5_inv h5pc h5mem h5fs h5ane ⟨ev3, h5tr, h5out, h5err⟩
      have hGetSome : (σ.getSlot? kvSlot.toNat).isNone = false := by
        unfold LlmServerState.getSlot?; rw [Array.getElem?_eq_getElem (hinv.slotsSize.symm ▸ hSlotLt)]; rfl
      have hStepEq : llmServerSpecStep spec srv.execCounts σ (.freeSlot reqId kvSlot) = .ok σ' (.freeOk reqId kvSlot) 0 := by
        unfold llmServerSpecStep; dsimp only; simp [show ¬(kvSlot.toNat ≥ spec.maxSlots) by omega, hGetSome, σ']
      have h4Shm : shmUnchanged s2 s4 := llmShmUnchanged_of_readBytes h2_inv h4_inv fun shmOff hShmOff =>
        h4_unch _ (fun m hm => (llmBss_addr_ne_shm h2_inv.shmMapped (by omega) hShmOff).symm)
          (fun m hm => (llmBss_addr_ne_shm h2_inv.shmMapped (by omega) hShmOff).symm)
          (fun m hm => (llmBss_addr_ne_shm h2_inv.shmMapped (by omega) hShmOff).symm)
      have h5Shm : shmUnchanged s s5 :=
        llm_shmUnchanged_trans hinv h4_inv h5_inv (llm_shmUnchanged_trans hinv h2_inv h4_inv h2Shm h4Shm)
          (llmShmUnchanged_of_readBytes h4_inv h5_inv fun _ _ => by rw [h5mem])
      exact hFinishOk (ev := (ev1 ++ ev2) ++ ev3) hStepEq h5_inv h5pc
        (by rw [h5fs, hs4]; change s3c.cpu.os.fs.stdin.drop s3c.cpu.os.fs.stdinPos = _; rw [h3c_os]; exact h2Drop)
        (h5ane.trans (by rw [hs4]; change s3c.dev.ane = _; rw [h3c_dev]; exact h2Ane))
        (by unfold llmServerShmPost; exact h5Shm)
        (by rw [h5tr, hs4]; change s3c.cpu.os.trace ++ ev3 = _; rw [h3c_os, h2TrTot, List.append_assoc])
        (by rw [stdoutBytesOfTrace_append, h2OutTot, h5out, h4_bytes]; rfl)
        (by rw [stderrBytesOfTrace_append, h2ErrTot, h5err]; rfl)
        (by omega) rfl rfl rfl

set_option maxHeartbeats 800000 in
private theorem llm_responsive_prefillChunk {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {ctx : LlmLoadedCtx P.L} {σ : LlmServerState} {s : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {reqId : UInt64} {kvSlot pos : UInt32} {tokens : List UInt32}
    {trailing : List (BitVec 8)}
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hpc : s.cpu.pc = pcAt 96)
    (hOpenCnt : aneOpenCount tr = P.L.bundle.numProgs)
    (hCloseCnt : aneCloseCount tr = 0)
    (hSlotsOut : ∀ fd : BitVec 64, (∀ j < P.L.bundle.numProgs, fd ≠ BitVec.ofNat 64 (5 + j)) → s.dev.ane.slots fd = none)
    (hValidReq : validLlmServerReq spec σ (.prefillChunk reqId kvSlot pos tokens))
    (hDrop0 : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = encodeLlmServerReq (.prefillChunk reqId kvSlot pos tokens) ++ trailing) :
    VaneServerStepReachesTrace .h17 (llmReqDone P σ s tr (.prefillChunk reqId kvSlot pos tokens) trailing) s tr := by
    have hOrd := llmBss_chain_order P.L
    have hSegLt := llmBss_seg1MemSz_lt64 P.L
    have hReqGe := P.L.bssBounds.reqBuf_ge_decode
    have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
    have hCtxLt := specValid_ctxLt P.specValid
    have hMaxPreLe := specValid_maxPrefillLe P.specValid
    have hPosPois : POS_POISONED.toNat = 2 ^ 32 - 1 := rfl
    have hZextU32 := zext_u32_to_u64
    have hFinishErr := fun {s' errCode ev} => llm_finish_err (P := P) (ctx := ctx) (σ := σ) (s := s) (s' := s') (tr := tr)
      (wBase := wBase) (shmBase := shmBase) (req := .prefillChunk reqId kvSlot pos tokens) (trailing := trailing) (errCode := errCode) (ev := ev)
      hOpenCnt hCloseCnt hSlotsOut
    have hFinishOk := fun {s' tr' σ' resp expectedExecs ev} => llm_finish_ok (P := P) (ctx := ctx) (σ := σ) (σ' := σ') (s := s) (s' := s')
      (tr := tr) (tr' := tr') (wBase := wBase) (shmBase := shmBase) (req := .prefillChunk reqId kvSlot pos tokens) (trailing := trailing)
      (resp := resp) (expectedExecs := expectedExecs) (ev := ev) hOpenCnt hCloseCnt hSlotsOut
    have hLenLe : tokens.length ≤ spec.maxPrefillTokens := hValidReq
    have hEnc : encodeLlmServerReq (.prefillChunk reqId kvSlot pos tokens) ++ trailing =
        encodePacketHeader { tag := TAG_PREFILL_CHUNK, reqId := reqId } ++
        ((encodeU32LE kvSlot ++ encodeU32LE pos ++ encodeU32LE tokens.length.toUInt32) ++
          (tokens.flatMap encodeU32LE ++ trailing)) := by
      simp [encodeLlmServerReq, encodeVaneRequest, List.append_assoc]
    refine llm_read_hdr_from_96 (hdr := { tag := TAG_PREFILL_CHUNK, reqId := reqId })
      (rest := (encodeU32LE kvSlot ++ encodeU32LE pos ++ encodeU32LE tokens.length.toUInt32) ++ (tokens.flatMap encodeU32LE ++ trailing))
      hinv hpc (hEnc ▸ hDrop0) ?_
    intro s1 h1_inv h1pc h1Tag h1ReqId h1Drop h1Ane h1Shm ⟨ev1, h1Tr, h1Out, h1Err⟩
    have h1mem := h1_inv.memOk; have h1code := h1mem.codeLoaded
    have hCfg6_1 := llmCfg_bss_at h1mem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    -- Dispatch `tag = 2` → `handle_prefill (140)`
    refine ls_ldr64 103 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
      (llmBssAddr P.L P.L.bundle.bss.reqBufOff) h1_inv.running h1pc h1code (by rw [h1_inv.x19_eq]) hCfg6_1.1 hCfg6_1.2.1 ?_
    refine ls_ldr32 104 .x10 .x9 0#64 (llmBssAddr P.L P.L.bundle.bss.reqBufOff) TAG_PREFILL_CHUNK.toBitVec
      (by simp [h1_inv.running]) rfl h1code (by simp [readReg64_writeReg64_gpr]) (llmBss_canRead h1mem (by omega)) h1Tag ?_
    refine ls_cmpImm 105 .x10 2#12 false (by simp [h1_inv.running]) rfl h1code ?_
    refine ls_bCond_true 106 140 .EQ 0x88#64 (by simp [h1_inv.running]) rfl h1code
      (by simp [readReg64_writeReg64_gpr]; decide) ?_
    -- Read 12 B (`kvSlot`, `pos`, `count`) into `reqBuf + 16` (`140..145`)
    refine ls_ldr64 140 .x0 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
      (llmBssAddr P.L P.L.bundle.bss.reqBufOff) (by simp [h1_inv.running]) rfl h1code
      (by simp [readReg64_writeReg64_gpr, h1_inv.x19_eq]) hCfg6_1.1 hCfg6_1.2.1 ?_
    refine ls_addImm 141 .x0 .x0 16#12 false (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16))
      (by simp [h1_inv.running]) rfl h1code
      (by simp [readReg64_writeReg64_gpr, show BitVec.zeroExtend 64 16#12 = BitVec.ofNat 64 16 from rfl, llmBssAddr_add]) ?_
    refine ls_movz 142 .x1 12#16 0 12#64 (by simp [h1_inv.running]) rfl h1code ?_
    refine ls_movz 143 .x2 0#16 0 0#64 (by simp [h1_inv.running]) rfl h1code ?_
    refine ls_bl 144 541 0x634#64 (by simp [h1_inv.running]) rfl h1code ?_
    apply srv_with_state; intro s1b hs1b
    have h1b_mem : s1b.cpu.mem = s1.cpu.mem := by rw [hs1b]; rfl
    have h1b_os : s1b.cpu.os = s1.cpu.os := by rw [hs1b]; rfl
    have h1b_dev : s1b.dev = s1.dev := by rw [hs1b]
    rcases h1_inv.fd0 with ⟨d0, hfd0, hdk0, hdr0⟩
    have hReqGe := P.L.bssBounds.reqBuf_ge_prefill
    have hva16 : (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)).toNat + 12 ≤ USER_VA_LIMIT := by
      unfold llmBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    refine fn_read_exact_full (dst := llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) (retPc := pcAt 145)
      (allowClean := 0#64) (len := 12)
      (chunk := encodeU32LE kvSlot ++ encodeU32LE pos ++ encodeU32LE tokens.length.toUInt32)
      (rest := tokens.flatMap encodeU32LE ++ trailing) (d0 := d0)
      hva16 (by simp [encodeU32LE]) (by rw [hs1b]; simp [h1_inv.running]) (by rw [hs1b]; rfl) (h1b_mem ▸ h1code)
      (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
      (by rw [h1b_mem]; exact llmBss_canWrite h1mem (by omega))
      (by rw [h1b_os]; exact hfd0) hdk0 hdr0 (by rw [h1b_os]; exact h1Drop) ?_
    intro s2 h2r h2pc h2x0 hf2' h2Bytes h2Out' h2Drop h2Q h2SC h2Fd0 h2Fds h2Ane' h2Tr' h2Reg
    have hf2 : MemFramePreserved s1.cpu.mem s2.cpu.mem := h1b_mem ▸ hf2'
    have h2_inv_shm := llmExecInv_of_read_reqBuf (off := 16) (len := 12) h1_inv (by omega) h2r hf2
      (fun a ha => (h2Out' a ha).trans (by rw [h1b_mem]))
      (h2Q.trans (by rw [h1b_os])) (h2SC.trans (by rw [h1b_os])) h2Fd0
      (fun fd hfd => (h2Fds fd hfd).trans (by rw [h1b_os]))
      (h2Ane'.trans (by rw [h1b_dev]))
      (fun r hr => by
        have hne : ∀ k < 15, r ≠ BitVec.ofNat 5 k := fun k hk heq => by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
            (have := congrArg BitVec.toNat heq; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
        rw [h2Reg r (hne 0 (by omega)) (hne 1 (by omega)) (hne 2 (by omega)) (hne 8 (by omega))
            (hne 9 (by omega)) (hne 10 (by omega)) (hne 11 (by omega)) (hne 12 (by omega)) (hne 14 (by omega)), hs1b]
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr])
    have h2_inv := h2_inv_shm.1
    have h2Shm := llm_shmUnchanged_trans hinv h1_inv h2_inv h1Shm h2_inv_shm.2
    have h2Ane : s2.dev.ane = s.dev.ane := (h2Ane'.trans (by rw [h1b_dev])).trans h1Ane
    rcases h2Tr' with ⟨ev2, h2TrEq, h2Out, h2Err⟩
    rw [h1b_os] at h2TrEq
    -- Split 12 B into `kvSlot`, `pos`, `count`
    rw [List.append_assoc] at h2Bytes
    obtain ⟨hB16, hB2024⟩ := readBytes_split_left (a := 4) (b := 8) (by simp [encodeU32LE]) h2Bytes
    obtain ⟨hB20, hB24⟩ := readBytes_split_left (a := 4) (b := 4) (by simp [encodeU32LE]) hB2024
    have h2Slot : s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) = kvSlot.toBitVec :=
      read32_of_readBytes_u32 hB16
    have h2Pos : s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) = pos.toBitVec := by
      rw [llmBssAddr_add] at hB20; exact read32_of_readBytes_u32 hB20
    have h2Cnt : s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 24)) = BitVec.ofNat 32 tokens.length := by
      rw [llmBssAddr_add, llmBssAddr_add] at hB24
      have h := read32_of_readBytes_u32 hB24
      rwa [show tokens.length.toUInt32.toBitVec = BitVec.ofNat 32 tokens.length from rfl] at h
    have h2ReqId : s2.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec := by
      rw [← h1ReqId]; refine read64_eq_of_read8 fun k hk => ?_
      rw [llmBssAddr_add]; exact (h2Out' _ fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).trans (by rw [h1b_mem])
    -- Check `count ≤ maxPrefillTokens`, then read `4 * tokens.length` B into `reqBuf + 28` (`145..155`)
    have h2mem := h2_inv.memOk; have h2code := h2mem.codeLoaded
    have hCfg6_2 := llmCfg_bss_at h2mem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    have hCfg17_2 := llmCfg_at h2mem 17 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    have hCntZE : (BitVec.ofNat 32 tokens.length).zeroExtend 64 = BitVec.ofNat 64 tokens.length := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : tokens.length < 2 ^ 32), Nat.mod_eq_of_lt (by omega : tokens.length < 2 ^ 64)]
    have hCntShl2 : (BitVec.ofNat 64 tokens.length) <<< 2 = BitVec.ofNat 64 (4 * tokens.length) :=
      bv64_shl_nat (by omega)
    have hHiF : ConditionHolds .HI (AddWithCarry64 (BitVec.ofNat 64 tokens.length) (~~~BitVec.ofNat 64 spec.maxPrefillTokens) true).2 = false := by
      rw [(condHolds_after_cmp64 _ _).2.2.2.2.1]
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      simp [show ¬(spec.maxPrefillTokens < tokens.length) by omega]
    refine ls_cbnz_false 145 .x0 0x5a8#64 h2r h2pc h2code h2x0 ?_
    refine ls_ldr64 146 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
      (llmBssAddr P.L P.L.bundle.bss.reqBufOff) (by simp [h2r]) rfl h2code (by simp [h2_inv.x19_eq]) hCfg6_2.1 hCfg6_2.2.1 ?_
    refine ls_ldr32 147 .x10 .x9 0x18#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 24)) (BitVec.ofNat 32 tokens.length)
      (by simp [h2r]) rfl h2code (by simp [readReg64_writeReg64_gpr, llmBssAddr_add]) (llmBss_canRead h2mem (by omega)) h2Cnt ?_
    refine ls_ldr64 148 .x11 (.gpr 19#5) 0x88#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x88#64)
      (BitVec.ofNat 64 spec.maxPrefillTokens) (by simp [h2r]) rfl h2code
      (by simp [readReg64_writeReg64_gpr, h2_inv.x19_eq]) hCfg17_2.1 hCfg17_2.2.1 ?_
    refine ls_cmpReg 149 .x10 .x11 (by simp [h2r]) rfl h2code ?_
    refine ls_bCond_false 150 .HI 0x594#64 (by simp [h2r]) rfl h2code
      (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
            show (10#5 == 31#5) = false by decide, show (11#5 == 31#5) = false by decide,
            show (10#5 == 11#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
            hCntZE]; exact hHiF) ?_
    refine ls_addImm 151 .x0 .x9 28#12 false (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28))
      (by simp [h2r]) rfl h2code
      (by simp [readReg64_writeReg64_gpr, show BitVec.zeroExtend 64 28#12 = BitVec.ofNat 64 28 from rfl, llmBssAddr_add]) ?_
    refine ls_addRegLsl 152 .x1 .xzr .x10 2 (BitVec.ofNat 64 (4 * tokens.length))
      (by simp [h2r]) rfl h2code (by simp [readReg64_writeReg64_gpr, hCntZE, hCntShl2]; rfl) ?_
    refine ls_movz 153 .x2 0#16 0 0#64 (by simp [h2r]) rfl h2code ?_
    refine ls_bl 154 541 0x60c#64 (by simp [h2r]) rfl h2code ?_
    apply srv_with_state; intro s2b hs2b
    have h2b_mem : s2b.cpu.mem = s2.cpu.mem := by rw [hs2b]; rfl
    have h2b_os : s2b.cpu.os = s2.cpu.os := by rw [hs2b]; rfl
    have h2b_dev : s2b.dev = s2.dev := by rw [hs2b]
    rcases h2_inv.fd0 with ⟨d0', hfd0', hdk0', hdr0'⟩
    have hva28 : (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28)).toNat + 4 * tokens.length ≤ USER_VA_LIMIT := by
      unfold llmBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    refine fn_read_exact_full (dst := llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28)) (retPc := pcAt 155)
      (allowClean := 0#64) (len := 4 * tokens.length) (chunk := tokens.flatMap encodeU32LE) (rest := trailing) (d0 := d0')
      hva28 (flatMap_encodeU32LE_len tokens)
      (by rw [hs2b]; simp [h2r]) (by rw [hs2b]; rfl) (h2b_mem ▸ h2code)
      (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
      (by rw [h2b_mem]; exact llmBss_canWrite h2mem (by omega))
      (by rw [h2b_os]; exact hfd0') hdk0' hdr0' (by rw [h2b_os]; exact h2Drop) ?_
    intro s3 h3r h3pc h3x0 hf3' h3Bytes h3Out' h3Drop h3Q h3SC h3Fd0 h3Fds h3Ane' h3Tr' h3Reg
    have hf3 : MemFramePreserved s2.cpu.mem s3.cpu.mem := h2b_mem ▸ hf3'
    have h3_inv_shm := llmExecInv_of_read_reqBuf (off := 28) (len := 4 * tokens.length) h2_inv (by omega) h3r hf3
      (fun a ha => (h3Out' a ha).trans (by rw [h2b_mem]))
      (h3Q.trans (by rw [h2b_os])) (h3SC.trans (by rw [h2b_os])) h3Fd0
      (fun fd hfd => (h3Fds fd hfd).trans (by rw [h2b_os]))
      (h3Ane'.trans (by rw [h2b_dev]))
      (fun r hr => by
        have hne : ∀ k < 15, r ≠ BitVec.ofNat 5 k := fun k hk heq => by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
            (have := congrArg BitVec.toNat heq; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
        rw [h3Reg r (hne 0 (by omega)) (hne 1 (by omega)) (hne 2 (by omega)) (hne 8 (by omega))
            (hne 9 (by omega)) (hne 10 (by omega)) (hne 11 (by omega)) (hne 12 (by omega)) (hne 14 (by omega)), hs2b]
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr])
    have h3_inv := h3_inv_shm.1
    have h3Shm := llm_shmUnchanged_trans hinv h2_inv h3_inv h2Shm h3_inv_shm.2
    have h3Ane : s3.dev.ane = s.dev.ane := (h3Ane'.trans (by rw [h2b_dev])).trans h2Ane
    rcases h3Tr' with ⟨ev3, h3TrEq, h3Out, h3Err⟩
    rw [h2b_os] at h3TrEq
    have h3TrTot : s3.cpu.os.trace = s.cpu.os.trace ++ ((ev1 ++ ev2) ++ ev3) := by
      rw [h3TrEq, h2TrEq, h1Tr]; simp [List.append_assoc]
    have h3OutTot : stdoutBytesOfTrace ((ev1 ++ ev2) ++ ev3) = [] := by
      rw [stdoutBytesOfTrace_append, stdoutBytesOfTrace_append, h1Out, h2Out, h3Out]; rfl
    have h3ErrTot : stderrBytesOfTrace ((ev1 ++ ev2) ++ ev3) = [] := by
      rw [stderrBytesOfTrace_append, stderrBytesOfTrace_append, h1Err, h2Err, h3Err]; rfl
    have h3Toks : ∀ i (hi : i < tokens.length),
        s3.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28 + 4 * i)) = (tokens[i]'hi).toBitVec := by
      have h := readBytes_u32List_decode tokens h3Bytes
      intro i hi; have := h i hi; rwa [llmBssAddr_add] at this
    have h3Pres28 : ∀ off, off + 4 ≤ 28 →
        s3.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + off)) =
        s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + off)) := fun off hle =>
      read32_eq_of_read8 fun k hk => by
        rw [llmBssAddr_add]
        exact (h3Out' _ fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).trans (by rw [h2b_mem])
    have h3ReqId : s3.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec := by
      rw [← h2ReqId]; refine read64_eq_of_read8 fun k hk => ?_
      rw [llmBssAddr_add]
      exact (h3Out' _ fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).trans (by rw [h2b_mem])
    refine ls_cbnz_false 155 .x0 0x580#64 h3r h3pc h3_inv.memOk.codeLoaded h3x0 ?_
    apply srv_with_state; intro s3b hs3b
    have h3b_inv : LlmExecInv P ctx σ s3b P.L.bundle.numProgs wBase shmBase :=
      llmExecInv_of_unchanged h3_inv (by rw [hs3b]; simp [h3r]) (by rw [hs3b]; rfl) (by rw [hs3b]; rfl) (by rw [hs3b])
        (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs3b])
    -- Invoke `LlmPrefill.llm_handle_prefill_body_spec` at `pcAt 156`!
    refine llm_handle_prefill_body_spec (P := P) (ctx := ctx) (wBase := wBase) (shmBase := shmBase)
      (reqId := reqId) (kvSlot := kvSlot) (pos := pos) (tokens := tokens)
      hLenLe h3b_inv (by rw [hs3b]; rfl)
      (by rw [hs3b]; exact h3ReqId)
      (by rw [hs3b]; change s3.cpu.mem.read32 _ = _; rw [h3Pres28 16 (by omega), h2Slot])
      (by rw [hs3b]; change s3.cpu.mem.read32 _ = _; rw [h3Pres28 20 (by omega), h2Pos])
      (by rw [hs3b]; change s3.cpu.mem.read32 _ = _; rw [h3Pres28 24 (by omega), h2Cnt])
      (by rw [hs3b]; exact h3Toks) ?_
    intro s4 tr4 hBody
    cases hStep : llmServerSpecStep spec srv.execCounts σ (.prefillChunk reqId kvSlot pos tokens) with
    | reject errCode =>
      rw [hStep] at hBody
      rcases hBody with ⟨hBranch, h4_inv, h4mem, h4os, h4dev, rfl⟩
      have h4Shm : shmUnchanged s s4 :=
        llm_shmUnchanged_trans hinv h3_inv h4_inv h3Shm
          (llmShmUnchanged_of_readBytes h3_inv h4_inv fun _ _ => by rw [h4mem, hs3b]; rfl)
      rcases hBranch with ⟨rfl, h4pc⟩ | ⟨rfl, h4pc⟩
      · refine llm_send_err_bad_slot (reqId := reqId) h4_inv h4pc (by rw [h4mem, hs3b]; exact h3ReqId) ?_
        intro s5 h5_inv h5pc h5fs h5ane h5shm ⟨ev4, h5tr, h5out, h5err⟩
        exact hFinishErr (errCode := ERR_BAD_SLOT) (ev := ((ev1 ++ ev2) ++ ev3) ++ ev4) hStep h5_inv h5pc
          (by rw [h5fs, h4os, hs3b]; exact h3Drop) (h5ane.trans (by rw [h4dev, hs3b]; exact h3Ane))
          (llm_shmUnchanged_trans hinv h4_inv h5_inv h4Shm h5shm)
          (by rw [h5tr, h4os, hs3b]; change s3.cpu.os.trace ++ ev4 = _; rw [h3TrTot, List.append_assoc])
          (by rw [stdoutBytesOfTrace_append, h3OutTot, h5out]; rfl)
          (by rw [stderrBytesOfTrace_append, h3ErrTot, h5err]; rfl)
      · refine llm_send_err_bad_pos (reqId := reqId) h4_inv h4pc (by rw [h4mem, hs3b]; exact h3ReqId) ?_
        intro s5 h5_inv h5pc h5fs h5ane h5shm ⟨ev4, h5tr, h5out, h5err⟩
        exact hFinishErr (errCode := ERR_BAD_POS) (ev := ((ev1 ++ ev2) ++ ev3) ++ ev4) hStep h5_inv h5pc
          (by rw [h5fs, h4os, hs3b]; exact h3Drop) (h5ane.trans (by rw [h4dev, hs3b]; exact h3Ane))
          (llm_shmUnchanged_trans hinv h4_inv h5_inv h4Shm h5shm)
          (by rw [h5tr, h4os, hs3b]; change s3.cpu.os.trace ++ ev4 = _; rw [h3TrTot, List.append_assoc])
          (by rw [stdoutBytesOfTrace_append, h3OutTot, h5out]; rfl)
          (by rw [stderrBytesOfTrace_append, h3ErrTot, h5err]; rfl)
    | ok σ' resp expectedExecs =>
      rw [hStep] at hBody
      rcases hBody with ⟨h4pc, h4_inv, h4x0, h4x1, h4Bytes, h4Shm3b, h4os, h4dev, h4ex, h4op, h4ld, h4cl⟩
      have hRespGe := P.L.bssBounds.respBuf_ge
      have hMaxSGe : 2 ≤ spec.maxSlots := P.specValid.2.2.2.2.2.2.2.2.2.1
      refine llm_send_resp_and_loop (len := 24) (by omega) h4_inv h4pc h4x0 h4x1 ?_
      intro s5 h5_inv h5pc h5mem h5fs h5ane ⟨ev4, h5tr, h5out, h5err⟩
      have h3bShm : shmUnchanged s3 s3b := llmShmUnchanged_of_readBytes h3_inv h3b_inv fun _ _ => by rw [hs3b]; rfl
      have h5Shm : shmUnchanged s s5 :=
        llm_shmUnchanged_trans hinv h4_inv h5_inv
          (llm_shmUnchanged_trans hinv h3b_inv h4_inv (llm_shmUnchanged_trans hinv h3_inv h3b_inv h3Shm h3bShm) h4Shm3b)
          (llmShmUnchanged_of_readBytes h4_inv h5_inv fun _ _ => by rw [h5mem])
      exact hFinishOk (ev := ((ev1 ++ ev2) ++ ev3) ++ ev4) hStep h5_inv h5pc
        (by rw [h5fs, h4os, hs3b]; exact h3Drop) (h5ane.trans (by rw [h4dev, hs3b]; exact h3Ane))
        (by unfold llmServerShmPost; exact h5Shm)
        (by rw [h5tr, h4os, hs3b]; change s3.cpu.os.trace ++ ev4 = _; rw [h3TrTot, List.append_assoc])
        (by rw [stdoutBytesOfTrace_append, h3OutTot, h5out, h4Bytes]; rfl)
        (by rw [stderrBytesOfTrace_append, h3ErrTot, h5err]; rfl)
        h4ex h4op h4ld h4cl

set_option maxHeartbeats 800000 in
private theorem llm_responsive_decodeBatch {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {ctx : LlmLoadedCtx P.L} {σ : LlmServerState} {s : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {reqId seed : UInt64} {items : List DecodeBatchItem}
    {trailing : List (BitVec 8)}
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hpc : s.cpu.pc = pcAt 96)
    (hOpenCnt : aneOpenCount tr = P.L.bundle.numProgs)
    (hCloseCnt : aneCloseCount tr = 0)
    (hSlotsOut : ∀ fd : BitVec 64, (∀ j < P.L.bundle.numProgs, fd ≠ BitVec.ofNat 64 (5 + j)) → s.dev.ane.slots fd = none)
    (hValidReq : validLlmServerReq spec σ (.decodeBatch reqId seed items))
    (hDrop0 : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = encodeLlmServerReq (.decodeBatch reqId seed items) ++ trailing) :
    VaneServerStepReachesTrace .h17 (llmReqDone P σ s tr (.decodeBatch reqId seed items) trailing) s tr := by
    have hOrd := llmBss_chain_order P.L
    have hSegLt := llmBss_seg1MemSz_lt64 P.L
    have hReqGe := P.L.bssBounds.reqBuf_ge_decode
    have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
    have hMaxSlotsLt := specValid_maxSlotsLt P.specValid
    have hTIV : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl
    have hZextU32 := zext_u32_to_u64
    have hFinishErr := fun {s' errCode ev} => llm_finish_err (P := P) (ctx := ctx) (σ := σ) (s := s) (s' := s') (tr := tr)
      (wBase := wBase) (shmBase := shmBase) (req := .decodeBatch reqId seed items) (trailing := trailing) (errCode := errCode) (ev := ev)
      hOpenCnt hCloseCnt hSlotsOut
    have hFinishOk := fun {s' tr' σ' resp expectedExecs ev} => llm_finish_ok (P := P) (ctx := ctx) (σ := σ) (σ' := σ') (s := s) (s' := s')
      (tr := tr) (tr' := tr') (wBase := wBase) (shmBase := shmBase) (req := .decodeBatch reqId seed items) (trailing := trailing)
      (resp := resp) (expectedExecs := expectedExecs) (ev := ev) hOpenCnt hCloseCnt hSlotsOut
    have hLenLe : items.length ≤ spec.maxSlots := hValidReq
    have hEnc : encodeLlmServerReq (.decodeBatch reqId seed items) ++ trailing =
        encodePacketHeader { tag := TAG_DECODE_BATCH, reqId := reqId } ++
        ((encodeU32LE items.length.toUInt32 ++ encodeU32LE 0 ++ encodeU64LE seed) ++
          (items.flatMap encodeDecodeBatchItem ++ trailing)) := by
      simp [encodeLlmServerReq, encodeVaneRequest, List.append_assoc]
    refine llm_read_hdr_from_96 (hdr := { tag := TAG_DECODE_BATCH, reqId := reqId })
      (rest := (encodeU32LE items.length.toUInt32 ++ encodeU32LE 0 ++ encodeU64LE seed) ++ (items.flatMap encodeDecodeBatchItem ++ trailing))
      hinv hpc (hEnc ▸ hDrop0) ?_
    intro s1 h1_inv h1pc h1Tag h1ReqId h1Drop h1Ane h1Shm ⟨ev1, h1Tr, h1Out, h1Err⟩
    have h1mem := h1_inv.memOk; have h1code := h1mem.codeLoaded
    have hCfg6_1 := llmCfg_bss_at h1mem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    -- Dispatch `tag = 3` → `handle_decode (276)`
    refine ls_ldr64 103 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
      (llmBssAddr P.L P.L.bundle.bss.reqBufOff) h1_inv.running h1pc h1code (by rw [h1_inv.x19_eq]) hCfg6_1.1 hCfg6_1.2.1 ?_
    refine ls_ldr32 104 .x10 .x9 0#64 (llmBssAddr P.L P.L.bundle.bss.reqBufOff) TAG_DECODE_BATCH.toBitVec
      (by simp [h1_inv.running]) rfl h1code (by simp [readReg64_writeReg64_gpr]) (llmBss_canRead h1mem (by omega)) h1Tag ?_
    refine ls_cmpImm 105 .x10 2#12 false (by simp [h1_inv.running]) rfl h1code ?_
    refine ls_bCond_false 106 .EQ 0x88#64 (by simp [h1_inv.running]) rfl h1code
      (by simp [readReg64_writeReg64_gpr]; decide) ?_
    refine ls_cmpImm 107 .x10 3#12 false (by simp [h1_inv.running]) rfl h1code ?_
    refine ls_bCond_true 108 276 .EQ 0x2a0#64 (by simp [h1_inv.running]) rfl h1code
      (by simp [readReg64_writeReg64_gpr]; decide) ?_
    -- Read 16 B (`count`, `reserved`, `seed`) into `reqBuf + 16` (`276..281`)
    refine ls_ldr64 276 .x0 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
      (llmBssAddr P.L P.L.bundle.bss.reqBufOff) (by simp [h1_inv.running]) rfl h1code
      (by simp [readReg64_writeReg64_gpr, h1_inv.x19_eq]) hCfg6_1.1 hCfg6_1.2.1 ?_
    refine ls_addImm 277 .x0 .x0 16#12 false (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16))
      (by simp [h1_inv.running]) rfl h1code
      (by simp [readReg64_writeReg64_gpr, show BitVec.zeroExtend 64 16#12 = BitVec.ofNat 64 16 from rfl, llmBssAddr_add]) ?_
    refine ls_movz 278 .x1 16#16 0 16#64 (by simp [h1_inv.running]) rfl h1code ?_
    refine ls_movz 279 .x2 0#16 0 0#64 (by simp [h1_inv.running]) rfl h1code ?_
    refine ls_bl 280 541 0x414#64 (by simp [h1_inv.running]) rfl h1code ?_
    apply srv_with_state; intro s1b hs1b
    have h1b_mem : s1b.cpu.mem = s1.cpu.mem := by rw [hs1b]; rfl
    have h1b_os : s1b.cpu.os = s1.cpu.os := by rw [hs1b]; rfl
    have h1b_dev : s1b.dev = s1.dev := by rw [hs1b]
    rcases h1_inv.fd0 with ⟨d0, hfd0, hdk0, hdr0⟩
    have hReqGe := P.L.bssBounds.reqBuf_ge_decode
    have hva16 : (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)).toNat + 16 ≤ USER_VA_LIMIT := by
      unfold llmBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    refine fn_read_exact_full (dst := llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) (retPc := pcAt 281)
      (allowClean := 0#64) (len := 16)
      (chunk := encodeU32LE items.length.toUInt32 ++ encodeU32LE 0 ++ encodeU64LE seed)
      (rest := items.flatMap encodeDecodeBatchItem ++ trailing) (d0 := d0)
      hva16 (by simp [encodeU32LE, encodeU64LE])
      (by rw [hs1b]; simp [h1_inv.running]) (by rw [hs1b]; rfl) (h1b_mem ▸ h1code)
      (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
      (by rw [h1b_mem]; exact llmBss_canWrite h1mem (by omega))
      (by rw [h1b_os]; exact hfd0) hdk0 hdr0 (by rw [h1b_os]; exact h1Drop) ?_
    intro s2 h2r h2pc h2x0 hf2' h2Bytes h2Out' h2Drop h2Q h2SC h2Fd0 h2Fds h2Ane' h2Tr' h2Reg
    have hf2 : MemFramePreserved s1.cpu.mem s2.cpu.mem := h1b_mem ▸ hf2'
    have h2_inv_shm := llmExecInv_of_read_reqBuf (off := 16) (len := 16) h1_inv (by omega) h2r hf2
      (fun a ha => (h2Out' a ha).trans (by rw [h1b_mem]))
      (h2Q.trans (by rw [h1b_os])) (h2SC.trans (by rw [h1b_os])) h2Fd0
      (fun fd hfd => (h2Fds fd hfd).trans (by rw [h1b_os]))
      (h2Ane'.trans (by rw [h1b_dev]))
      (fun r hr => by
        have hne : ∀ k < 15, r ≠ BitVec.ofNat 5 k := fun k hk heq => by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
            (have := congrArg BitVec.toNat heq; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
        rw [h2Reg r (hne 0 (by omega)) (hne 1 (by omega)) (hne 2 (by omega)) (hne 8 (by omega))
            (hne 9 (by omega)) (hne 10 (by omega)) (hne 11 (by omega)) (hne 12 (by omega)) (hne 14 (by omega)), hs1b]
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr])
    have h2_inv := h2_inv_shm.1
    have h2Shm := llm_shmUnchanged_trans hinv h1_inv h2_inv h1Shm h2_inv_shm.2
    have h2Ane : s2.dev.ane = s.dev.ane := (h2Ane'.trans (by rw [h1b_dev])).trans h1Ane
    rcases h2Tr' with ⟨ev2, h2TrEq, h2Out, h2Err⟩
    rw [h1b_os] at h2TrEq
    rw [List.append_assoc] at h2Bytes
    obtain ⟨hB16, _⟩ := readBytes_split_left (a := 4) (b := 12) (by simp [encodeU32LE]) h2Bytes
    have h2Cnt : s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) = BitVec.ofNat 32 items.length := by
      have h := read32_of_readBytes_u32 hB16
      rwa [show items.length.toUInt32.toBitVec = BitVec.ofNat 32 items.length from rfl] at h
    have h2ReqId : s2.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec := by
      rw [← h1ReqId]; refine read64_eq_of_read8 fun k hk => ?_
      rw [llmBssAddr_add]; exact (h2Out' _ fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).trans (by rw [h1b_mem])
    -- Check `count ≤ maxSlots`, read `16 * items.length` B into `reqBuf + 32` (`281..291`)
    have h2mem := h2_inv.memOk; have h2code := h2mem.codeLoaded
    have hCfg6_2 := llmCfg_bss_at h2mem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    have hCfg15_2 := llmCfg_at h2mem 15 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    have hCntZE : (BitVec.ofNat 32 items.length).zeroExtend 64 = BitVec.ofNat 64 items.length := by
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : items.length < 2 ^ 32), Nat.mod_eq_of_lt (by omega : items.length < 2 ^ 64)]
    have hCntShl4 : (BitVec.ofNat 64 items.length) <<< 4 = BitVec.ofNat 64 (16 * items.length) :=
      bv64_shl_nat (by omega)
    have hHiF : ConditionHolds .HI (AddWithCarry64 (BitVec.ofNat 64 items.length) (~~~BitVec.ofNat 64 spec.maxSlots) true).2 = false := by
      rw [(condHolds_after_cmp64 _ _).2.2.2.2.1]
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      simp [show ¬(spec.maxSlots < items.length) by omega]
    refine ls_cbnz_false 281 .x0 0x388#64 h2r h2pc h2code h2x0 ?_
    refine ls_ldr64 282 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
      (llmBssAddr P.L P.L.bundle.bss.reqBufOff) (by simp [h2r]) rfl h2code (by simp [h2_inv.x19_eq]) hCfg6_2.1 hCfg6_2.2.1 ?_
    refine ls_ldr32 283 .x10 .x9 0x10#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) (BitVec.ofNat 32 items.length)
      (by simp [h2r]) rfl h2code (by simp [readReg64_writeReg64_gpr, llmBssAddr_add]) (llmBss_canRead h2mem (by omega)) h2Cnt ?_
    refine ls_ldr64 284 .x11 (.gpr 19#5) 0x78#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x78#64)
      (BitVec.ofNat 64 spec.maxSlots) (by simp [h2r]) rfl h2code
      (by simp [readReg64_writeReg64_gpr, h2_inv.x19_eq]) hCfg15_2.1 hCfg15_2.2.1 ?_
    refine ls_cmpReg 285 .x10 .x11 (by simp [h2r]) rfl h2code ?_
    refine ls_bCond_false 286 .HI 0x374#64 (by simp [h2r]) rfl h2code
      (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
            show (10#5 == 31#5) = false by decide, show (11#5 == 31#5) = false by decide,
            show (10#5 == 11#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
            hCntZE]; exact hHiF) ?_
    refine ls_addImm 287 .x0 .x9 32#12 false (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32))
      (by simp [h2r]) rfl h2code
      (by simp [readReg64_writeReg64_gpr, show BitVec.zeroExtend 64 32#12 = BitVec.ofNat 64 32 from rfl, llmBssAddr_add]) ?_
    refine ls_addRegLsl 288 .x1 .xzr .x10 4 (BitVec.ofNat 64 (16 * items.length))
      (by simp [h2r]) rfl h2code (by simp [readReg64_writeReg64_gpr, hCntZE, hCntShl4]; rfl) ?_
    refine ls_movz 289 .x2 0#16 0 0#64 (by simp [h2r]) rfl h2code ?_
    refine ls_bl 290 541 0x3ec#64 (by simp [h2r]) rfl h2code ?_
    apply srv_with_state; intro s2b hs2b
    have h2b_mem : s2b.cpu.mem = s2.cpu.mem := by rw [hs2b]; rfl
    have h2b_os : s2b.cpu.os = s2.cpu.os := by rw [hs2b]; rfl
    have h2b_dev : s2b.dev = s2.dev := by rw [hs2b]
    rcases h2_inv.fd0 with ⟨d0', hfd0', hdk0', hdr0'⟩
    have hva32 : (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32)).toNat + 16 * items.length ≤ USER_VA_LIMIT := by
      unfold llmBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    refine fn_read_exact_full (dst := llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32)) (retPc := pcAt 291)
      (allowClean := 0#64) (len := 16 * items.length) (chunk := items.flatMap encodeDecodeBatchItem) (rest := trailing) (d0 := d0')
      hva32 (flatMap_encodeDecodeBatchItem_len items)
      (by rw [hs2b]; simp [h2r]) (by rw [hs2b]; rfl) (h2b_mem ▸ h2code)
      (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
      (by rw [h2b_mem]; exact llmBss_canWrite h2mem (by omega))
      (by rw [h2b_os]; exact hfd0') hdk0' hdr0' (by rw [h2b_os]; exact h2Drop) ?_
    intro s3 h3r h3pc h3x0 hf3' h3Bytes h3Out' h3Drop h3Q h3SC h3Fd0 h3Fds h3Ane' h3Tr' h3Reg
    have hf3 : MemFramePreserved s2.cpu.mem s3.cpu.mem := h2b_mem ▸ hf3'
    have h3_inv_shm := llmExecInv_of_read_reqBuf (off := 32) (len := 16 * items.length) h2_inv (by omega) h3r hf3
      (fun a ha => (h3Out' a ha).trans (by rw [h2b_mem]))
      (h3Q.trans (by rw [h2b_os])) (h3SC.trans (by rw [h2b_os])) h3Fd0
      (fun fd hfd => (h3Fds fd hfd).trans (by rw [h2b_os]))
      (h3Ane'.trans (by rw [h2b_dev]))
      (fun r hr => by
        have hne : ∀ k < 15, r ≠ BitVec.ofNat 5 k := fun k hk heq => by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
            (have := congrArg BitVec.toNat heq; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
        rw [h3Reg r (hne 0 (by omega)) (hne 1 (by omega)) (hne 2 (by omega)) (hne 8 (by omega))
            (hne 9 (by omega)) (hne 10 (by omega)) (hne 11 (by omega)) (hne 12 (by omega)) (hne 14 (by omega)), hs2b]
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr])
    have h3_inv := h3_inv_shm.1
    have h3Shm := llm_shmUnchanged_trans hinv h2_inv h3_inv h2Shm h3_inv_shm.2
    have h3Ane : s3.dev.ane = s.dev.ane := (h3Ane'.trans (by rw [h2b_dev])).trans h2Ane
    rcases h3Tr' with ⟨ev3, h3TrEq, h3Out, h3Err⟩
    rw [h2b_os] at h3TrEq
    have h3TrTot : s3.cpu.os.trace = s.cpu.os.trace ++ ((ev1 ++ ev2) ++ ev3) := by
      rw [h3TrEq, h2TrEq, h1Tr]; simp [List.append_assoc]
    have h3OutTot : stdoutBytesOfTrace ((ev1 ++ ev2) ++ ev3) = [] := by
      rw [stdoutBytesOfTrace_append, stdoutBytesOfTrace_append, h1Out, h2Out, h3Out]; rfl
    have h3ErrTot : stderrBytesOfTrace ((ev1 ++ ev2) ++ ev3) = [] := by
      rw [stderrBytesOfTrace_append, stderrBytesOfTrace_append, h1Err, h2Err, h3Err]; rfl
    have h3Items : ∀ i (hi : i < items.length),
        s3.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i)) = (items[i]'hi).kvSlot.toBitVec ∧
        s3.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 4)) = (items[i]'hi).pos.toBitVec ∧
        s3.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 8)) = (items[i]'hi).token.toBitVec ∧
        s3.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 12)) = (items[i]'hi).flags.toBitVec := by
      have h := readBytes_decodeItems_decode items h3Bytes
      intro i hi; have hi' := h i hi
      simp only [llmBssAddr_add, ← Nat.add_assoc] at hi'; exact hi'
    have h3ReqId : s3.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec := by
      rw [← h2ReqId]; refine read64_eq_of_read8 fun k hk => ?_
      rw [llmBssAddr_add]
      exact (h3Out' _ fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).trans (by rw [h2b_mem])
    have h3Cnt : s3.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) = BitVec.ofNat 32 items.length := by
      rw [← h2Cnt]; refine read32_eq_of_read8 fun k hk => ?_
      rw [llmBssAddr_add]
      exact (h3Out' _ fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).trans (by rw [h2b_mem])
    refine ls_cbnz_false 291 .x0 0x360#64 h3r h3pc h3_inv.memOk.codeLoaded h3x0 ?_
    apply srv_with_state; intro s3b hs3b
    have h3b_inv : LlmExecInv P ctx σ s3b P.L.bundle.numProgs wBase shmBase :=
      llmExecInv_of_unchanged h3_inv (by rw [hs3b]; simp [h3r]) (by rw [hs3b]; rfl) (by rw [hs3b]; rfl) (by rw [hs3b])
        (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs3b])
    have h3bShmTot : shmUnchanged s s3b :=
      llm_shmUnchanged_trans hinv h3_inv h3b_inv h3Shm (llmShmUnchanged_of_readBytes h3_inv h3b_inv fun _ _ => by rw [hs3b]; rfl)
    -- Invoke `LlmDecodeBatch.llm_handle_decode_body_spec` at `pcAt 292`!
    refine llm_handle_decode_body_spec (P := P) (ctx := ctx) (wBase := wBase) (shmBase := shmBase)
      (reqId := reqId) (seed := seed) (items := items)
      hLenLe h3b_inv (by rw [hs3b]; rfl) (by rw [hs3b]; exact h3ReqId) (by rw [hs3b]; exact h3Cnt)
      (by rw [hs3b]; exact h3Items) ?_
    intro s4 tr4 hBody
    cases hStep : llmServerSpecStep spec srv.execCounts σ (.decodeBatch reqId seed items) with
    | reject errCode =>
      rw [hStep] at hBody
      rcases hBody with ⟨hBranch, h4_inv, h4ReqId, h4Shm3b, h4os, h4dev, rfl⟩
      have h4Shm : shmUnchanged s s4 := llm_shmUnchanged_trans hinv h3b_inv h4_inv h3bShmTot h4Shm3b
      rcases hBranch with ⟨rfl, h4pc⟩ | ⟨rfl, h4pc⟩
      · refine llm_send_err_bad_slot h4_inv h4pc h4ReqId ?_
        intro s5 h5_inv h5pc h5fs h5ane h5shm ⟨ev4, h5tr, h5out, h5err⟩
        exact hFinishErr (errCode := ERR_BAD_SLOT) (ev := ((ev1 ++ ev2) ++ ev3) ++ ev4) hStep h5_inv h5pc
          (by rw [h5fs, h4os, hs3b]; exact h3Drop) (h5ane.trans (by rw [h4dev, hs3b]; exact h3Ane))
          (llm_shmUnchanged_trans hinv h4_inv h5_inv h4Shm h5shm)
          (by rw [h5tr, h4os, hs3b]; change s3.cpu.os.trace ++ ev4 = _; rw [h3TrTot, List.append_assoc])
          (by rw [stdoutBytesOfTrace_append, h3OutTot, h5out]; rfl)
          (by rw [stderrBytesOfTrace_append, h3ErrTot, h5err]; rfl)
      · refine llm_send_err_bad_pos h4_inv h4pc h4ReqId ?_
        intro s5 h5_inv h5pc h5fs h5ane h5shm ⟨ev4, h5tr, h5out, h5err⟩
        exact hFinishErr (errCode := ERR_BAD_POS) (ev := ((ev1 ++ ev2) ++ ev3) ++ ev4) hStep h5_inv h5pc
          (by rw [h5fs, h4os, hs3b]; exact h3Drop) (h5ane.trans (by rw [h4dev, hs3b]; exact h3Ane))
          (llm_shmUnchanged_trans hinv h4_inv h5_inv h4Shm h5shm)
          (by rw [h5tr, h4os, hs3b]; change s3.cpu.os.trace ++ ev4 = _; rw [h3TrTot, List.append_assoc])
          (by rw [stdoutBytesOfTrace_append, h3OutTot, h5out]; rfl)
          (by rw [stderrBytesOfTrace_append, h3ErrTot, h5err]; rfl)
    | ok σ' resp expectedExecs =>
      rw [hStep] at hBody
      rcases hBody with ⟨h4pc, h4_inv, h4x0, h4x1, h4Bytes, h4ShmPost, h4os, h4dev, h4ex, h4op, h4ld, h4cl⟩
      have hRespGe := P.L.bssBounds.respBuf_ge
      refine llm_send_resp_and_loop (len := 20 + 4 * items.length) (by omega) h4_inv h4pc h4x0 h4x1 ?_
      intro s5 h5_inv h5pc h5mem h5fs h5ane ⟨ev4, h5tr, h5out, h5err⟩
      -- Transfer `llmServerShmPost` from `(s3b, s4)` to `(s, s5)` using `shmUnchanged s s3b` and `s5.cpu.mem = s4.cpu.mem`!
      have h5ShmPost : llmServerShmPost spec srv.execCounts P.L.bundle.shmLayout σ (.decodeBatch reqId seed items) resp s s5 := by
        have hSliceEq : ∀ {σa σb sa sb}, LlmExecInv P ctx σa sa P.L.bundle.numProgs wBase shmBase →
            LlmExecInv P ctx σb sb P.L.bundle.numProgs wBase shmBase →
            shmUnchanged sa sb →
            ∀ j < P.L.bundle.shmLayout.numSlots, ∀ off len, off + len ≤ P.L.bundle.shmLayout.slotStride →
              readShmSlice sb P.L.bundle.shmLayout j off len = readShmSlice sa P.L.bundle.shmLayout j off len := by
          intro σa σb sa sb ha hb hu j hj off len hfit
          have hWf : shmSlotLayoutWellFormed P.L.bundle.shmLayout := P.L.shmLayout_eq ▸ P.shmWf
          have hTotLe := hWf.2.2.2.2.2.2.1
          rcases ha.shmState with ⟨shma, hshma, _, htota, _, _, _, _, _⟩
          unfold shmUnchanged at hu; rw [hshma] at hu; dsimp only [] at hu
          rw [htota, llmReadShmRegion_mapped ha (by omega), llmReadShmRegion_mapped hb (by omega), Option.some.injEq] at hu
          rw [llmReadShmSlice_mapped ha hj hfit, llmReadShmSlice_mapped hb hj hfit]; congr 1
          apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
          intro k hk1 _; have hk : k < len := by rw [readBytes_len] at hk1; exact hk1
          rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, bv64_add_ofNat_eq]
          have h1 : (j + 1) * P.L.bundle.shmLayout.slotStride ≤ P.L.bundle.shmLayout.numSlots * P.L.bundle.shmLayout.slotStride :=
            Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1
          have hg := congrArg (fun l => l[j * P.L.bundle.shmLayout.slotStride + off + k]?) hu
          rw [List.getElem?_eq_getElem (by rw [readBytes_len]; omega),
              List.getElem?_eq_getElem (by rw [readBytes_len]; omega), Option.some.injEq,
              readBytes_getElem _ _ _ _ (by omega), readBytes_getElem _ _ _ _ (by omega)] at hg
          simpa using hg
        have h45Unch : shmUnchanged s4 s5 := llmShmUnchanged_of_readBytes h4_inv h5_inv fun _ _ => by rw [h5mem]
        cases resp with
        | decodeTokens id' toks' =>
          unfold llmServerShmPost at h4ShmPost ⊢; dsimp only at h4ShmPost ⊢; rw [hStep] at h4ShmPost ⊢; dsimp only at h4ShmPost ⊢
          have hWf : shmSlotLayoutWellFormed P.L.bundle.shmLayout := P.L.shmLayout_eq ▸ P.shmWf
          refine ⟨fun p hp hCond => ?_, fun j hj hNotMem => ?_⟩
          · rcases h4ShmPost.1 p hp hCond with ⟨slP, outP, hGetP, hTopP, hSlP⟩
            refine ⟨slP, outP, hGetP, hTopP, ?_⟩
            by_cases hPLt : p.1.kvSlot.toNat < P.L.bundle.shmLayout.numSlots
            · rw [hSliceEq h4_inv h5_inv h45Unch _ hPLt _ _ hWf.2.2.2.2.2.1]; exact hSlP
            · unfold readShmSlice at hSlP; simp [hPLt] at hSlP
          · rw [hSliceEq h4_inv h5_inv h45Unch j hj 0 _ (by omega),
                h4ShmPost.2 j hj hNotMem,
                hSliceEq hinv h3b_inv h3bShmTot j hj 0 _ (by omega)]
        | _ =>
          unfold llmServerShmPost at h4ShmPost ⊢
          exact llm_shmUnchanged_trans hinv h4_inv h5_inv
            (llm_shmUnchanged_trans hinv h3b_inv h4_inv h3bShmTot h4ShmPost) h45Unch
      exact hFinishOk (ev := ((ev1 ++ ev2) ++ ev3) ++ ev4) hStep h5_inv h5pc
        (by rw [h5fs, h4os, hs3b]; exact h3Drop) (h5ane.trans (by rw [h4dev, hs3b]; exact h3Ane))
        h5ShmPost
        (by rw [h5tr, h4os, hs3b]; change s3.cpu.os.trace ++ ev4 = _; rw [h3TrTot, List.append_assoc])
        (by rw [stdoutBytesOfTrace_append, h3OutTot, h5out, h4Bytes]; rfl)
        (by rw [stderrBytesOfTrace_append, h3ErrTot, h5err]; rfl)
        h4ex h4op h4ld h4cl

theorem llm_responsive {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    (σ : LlmServerState) (s : VaneState) (tr : List VaneEffect) :
    AsmCore.Process.Responsive (vaneServerMachine .h17) ()
      (Request := LlmServerReq × List (BitVec 8))
      (requestReady := fun s0 tr0 (req, trailing) =>
        LlmServerInv P σ s0 tr0 ∧
        s0.cpu.status = .Running ∧
        validLlmServerReq spec σ req ∧
        s0.cpu.os.fs.unreadStdin = encodeLlmServerReq req ++ trailing ∧
        True)
      (requestHandled := fun s0 tr0 (req, trailing) s1 tr1 =>
        s1.cpu.status = .Running ∧
        s1.cpu.os.fs.unreadStdin = trailing ∧
        stderrDelta s0.cpu.os s1.cpu.os = [] ∧
        aneLoadCount (tr1.drop tr0.length) = 0 ∧
        match llmServerSpecStep spec srv.execCounts σ req with
        | .ok σ' resp expectedExecs =>
          LlmServerInv P σ' s1 tr1 ∧
          stdoutDelta s0.cpu.os s1.cpu.os = encodeVaneResponse resp ∧
          accelExecCount (tr1.drop tr0.length) = expectedExecs ∧
          llmServerShmPost spec srv.execCounts P.L.bundle.shmLayout σ req resp s0 s1
        | .reject errCode =>
          LlmServerInv P σ s1 tr1 ∧
          stdoutDelta s0.cpu.os s1.cpu.os = encodeErrResponse (LlmServerReq.reqId req) errCode ∧
          accelExecCount (tr1.drop tr0.length) = 0 ∧
          shmUnchanged s0 s1)
      s tr := by
  rintro ⟨req, trailing⟩ ⟨hInvS, _hRun, hValidReq, hUnread, _⟩
  apply srv_reaches_with_prefix
  rcases hInvS with ⟨ctx, wBase, shmBase, hinv, hpc, hOpenCnt, hCloseCnt, hSlotsOut⟩
  have hDrop0 : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = encodeLlmServerReq req ++ trailing := by
    rwa [unreadStdin_eq_drop hinv.stdinQueueNil] at hUnread
  cases req with
  | badTag hdr =>
    exact llm_responsive_badTag P hinv hpc hOpenCnt hCloseCnt hSlotsOut hValidReq hDrop0
  | freeSlot reqId kvSlot =>
    exact llm_responsive_freeSlot P hinv hpc hOpenCnt hCloseCnt hSlotsOut hDrop0
  | prefillChunk reqId kvSlot pos tokens =>
    exact llm_responsive_prefillChunk P hinv hpc hOpenCnt hCloseCnt hSlotsOut hValidReq hDrop0
  | decodeBatch reqId seed items =>
    exact llm_responsive_decodeBatch P hinv hpc hOpenCnt hCloseCnt hSlotsOut hValidReq hDrop0


end Vane.Proofs.Elf.LlmRequest
