module


import all Vane.Proofs.Elf.Llm.StepRules
public import Vane.Proofs.Elf.Llm.Inv
import Vane.Proofs.Elf.ServerStepComb
import all Vane.Proofs.Elf.Llm.TopK.Props
import Vane.Proofs.Elf.Llm.SurfaceBridge
import Vane.Proofs.Elf.Llm.Decode.CoreHelpers
import Vane.Proofs.Elf.Llm.Request.Helpers
import Vane.Proofs.Elf.Core.VaneSep.StructPack

public section

/-!
# Prefill Response Construction and Error Paths (`Vane.Proofs.Elf.LlmPrefill`)

Response-byte construction and the send / NaN-poison / all-ok paths used by
the prefill body: `readBytes_prefillOk_eq`, `prefill_send_ok_264`,
`prefill_nan_poison_247`, and `prefill_all_ok_256`.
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
open Vane.Proofs.Elf.LlmInv
open Vane.Proofs.Elf.LlmSurfaceBridge
open Vane.Proofs.Elf.LlmDecodeCore
open Vane.Proofs.Elf.LlmRequest
open Vane.Proofs.Elf.Core.VaneSep

theorem readBytes_prefillOk_eq {m : Arm64.Memory} {respBuf : BitVec 64}
    {reqId : UInt64} {kvSlot newPos : UInt32}
    (h0 : m.read32 respBuf = TAG_PREFILL_OK.toBitVec)
    (h4 : m.read32 (respBuf + 4#64) = 0#32)
    (h8 : m.read64 (respBuf + 8#64) = reqId.toBitVec)
    (h16 : m.read32 (respBuf + 16#64) = kvSlot.toBitVec)
    (h20 : m.read32 (respBuf + 20#64) = newPos.toBitVec) :
    m.readBytes respBuf 24 = encodeVaneResponse (.prefillOk reqId kvSlot newPos) := by
  unfold encodeVaneResponse
  rw [show (24 : Nat) = 20 + 4 from rfl, readBytes_add,
      readBytes_20b_resp_eq h0 h4 h8 h16, readBytes4_eq_encodeU32LE m (respBuf + 20#64) newPos h20]

private theorem prefill_zext_u32 (x : UInt32) : x.toBitVec.zeroExtend 64 = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq; have hlt : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]

theorem prefill_send_ok_264 {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s sF : VaneState} {tr trF : List VaneEffect}
    {wBase shmBase : BitVec 64} {reqId : UInt64} {kvSlot : UInt32}
    {slot' : LlmKvSlotState} {newPos : UInt32} {expectedExecs : Nat}
    (hSlotLt : kvSlot.toNat < spec.maxSlots)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hReqId : s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec)
    (hFr : sF.cpu.status = .Running) (hFpc : sF.cpu.pc = pcAt 264)
    (hfF : MemFramePreserved s.cpu.mem sF.cpu.mem)
    (hMatchF : LlmSlotMatchesMem P.L sF.cpu.mem kvSlot.toNat slot')
    (hUnchF : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ k < 8, a ≠ llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat + k)) →
      (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
      (∀ off < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + kvSlot.toNat * P.L.bundle.bss.kvSlotStride + off)) →
      sF.cpu.mem.read8 a = s.cpu.mem.read8 a)
    (hFos : sF.cpu.os = s.cpu.os) (hFdev : sF.dev = s.dev)
    (hFex : accelExecCount trF = accelExecCount tr + expectedExecs)
    (hFop : aneOpenCount trF = aneOpenCount tr)
    (hFld : aneLoadCount trF = aneLoadCount tr)
    (hFcl : aneCloseCount trF = aneCloseCount tr)
    (hFregs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      sF.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hFx24 : sF.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 kvSlot.toNat)
    (hFx12 : (sF.cpu.readReg64 .x12).truncate 32 = newPos.toBitVec)
    (hcont : ∀ sEnd,
      sEnd.cpu.pc = pcAt 502 →
      LlmExecInv P ctx (σ.setSlot kvSlot.toNat slot') sEnd P.L.bundle.numProgs wBase shmBase →
      sEnd.cpu.readReg64 .x0 = llmBssAddr P.L P.L.bundle.bss.respBufOff →
      sEnd.cpu.readReg64 .x1 = 24#64 →
      sEnd.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.respBufOff) 24 =
        encodeVaneResponse (.prefillOk reqId kvSlot newPos) →
      shmUnchanged s sEnd →
      sEnd.cpu.os = s.cpu.os → sEnd.dev = s.dev →
      accelExecCount trF = accelExecCount tr + expectedExecs →
      aneOpenCount trF = aneOpenCount tr →
      aneLoadCount trF = aneLoadCount tr →
      aneCloseCount trF = aneCloseCount tr →
      VaneServerStepReachesTrace .h17 done sEnd trF) :
    VaneServerStepReachesTrace .h17 done sF trF := by
  have hOrd := llmBss_chain_order P.L; have hmem := hinv.memOk; have hshm := hinv.shmMapped
  have hReqGe := P.L.bssBounds.reqBuf_ge_prefill; have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hRespGe : 24 ≤ P.L.bssBounds.respBufBytes := by have := P.L.bssBounds.respBuf_ge; omega
  have hSlotFit := llmBss_kvSlot_fit P.L hSlotLt; have hFmem := llmMemOk_of_frame hmem hfF; have hFcode := hFmem.codeLoaded
  have hUnchFBss : ∀ off, off < P.L.seg1MemSz →
      (off < P.L.bundle.bss.loadArgsOff + 320 ∨ P.L.bundle.bss.loadArgsOff + 400 ≤ off) →
      (off < P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat ∨ P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat + 8 ≤ off) →
      (off < P.L.bundle.bss.xBufAOff ∨ P.L.bundle.bss.kvBaseOff ≤ off) →
      (off < P.L.bundle.bss.kvBaseOff + kvSlot.toNat * P.L.bundle.bss.kvSlotStride ∨
       P.L.bundle.bss.kvBaseOff + kvSlot.toNat * P.L.bundle.bss.kvSlotStride + P.L.bundle.bss.kvSlotStride ≤ off) →
      sF.cpu.mem.read8 (llmBssAddr P.L off) = s.cpu.mem.read8 (llmBssAddr P.L off) := fun off hlt h1 h2 h3 h4 =>
    hUnchF _ (fun b hb => llmBss_addr_ne_of_lt P.L hlt (by omega) (by omega))
      (fun b hb => llmBss_addr_ne_of_lt P.L hlt (by omega) (by omega))
      (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L hlt (by omega) (by omega))
      (fun o ho => llmBss_addr_ne_of_lt P.L hlt (by omega) (by omega))
  have hF_reqId : sF.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec := by
    rw [← hReqId]; exact read64_eq_of_read8 fun k hk => by rw [llmBssAddr_add]; exact hUnchFBss _ (by omega) (by omega) (by omega) (by omega) (by omega)
  have hSlot32 : (BitVec.ofNat 64 kvSlot.toNat).truncate 32 = kvSlot.toBitVec := by
    apply BitVec.eq_of_toNat_eq; have hlt32 : kvSlot.toNat < 2 ^ 32 := kvSlot.toBitVec.isLt
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : kvSlot.toNat < 2 ^ 64), Nat.mod_eq_of_lt hlt32]; rfl
  let respBase := llmBssAddr P.L P.L.bundle.bss.respBufOff
  have hcw24 : sF.cpu.mem.canWrite respBase 24 = true := llmBss_canWrite hFmem (by omega)
  obtain ⟨hfw5, hBytes24, hOut24⟩ := packResp24_mem sF.cpu.mem respBase TAG_PREFILL_OK kvSlot newPos reqId hcw24
  refine llm_pack_resp20_hdr (idx0 := 264) (tmp := 11#5) (v16 := 24#5) (imm := 0x82#16)
    (tag := TAG_PREFILL_OK) (v16Val := kvSlot) (reqId := reqId)
    hFr hFpc hFmem (by rw [hFregs 19#5 (Or.inl rfl), hinv.x19_eq]) hF_reqId (by rw [hFx24, hSlot32]) ?_
  intro s4 h4r h4pc h4_mem hfw4 _ _ h4_os h4_dev h4_x10 h4_regs
  have hcw20 : s4.cpu.mem.canWrite (respBase + 20#64) 4 = true := hfw4.canWrite (canWrite_subrange hcw24 (off := 20) (sub := 4) (by omega))
  refine ls_str32 272 .x12 .x10 20#64 (respBase + 20#64) newPos.toBitVec
    h4r h4pc (hfw4.codeLoaded hFcode) (by simp [h4_x10]; rfl) (by rw [h4_regs 12#5 (by decide) (by decide) (by decide), hFx12]) hcw20 ?_
  have hfw5' : MemFramePreserved sF.cpu.mem (s4.cpu.mem.write32 (respBase + 20#64) newPos.toBitVec) := h4_mem ▸ hfw5
  refine ls_movReg 273 .x0 .x10 respBase (by simp [h4r]) rfl (hfw5'.codeLoaded hFcode) (by simp [h4_x10]; rfl) ?_
  refine ls_movz 274 .x1 0x18#16 0 24#64 (by simp [h4r]) rfl (hfw5'.codeLoaded hFcode) ?_
  refine ls_b 275 502 0x38c#64 (by simp [h4r]) rfl (hfw5'.codeLoaded hFcode) ?_
  apply srv_with_state; intro sEnd hsEnd
  have hEnd_mem : sEnd.cpu.mem = (((((sF.cpu.mem.write32 respBase TAG_PREFILL_OK.toBitVec).write32 (respBase + 4#64) 0#32).write64
      (respBase + 8#64) reqId.toBitVec).write32 (respBase + 16#64) kvSlot.toBitVec).write32 (respBase + 20#64) newPos.toBitVec) := by rw [hsEnd, ← h4_mem]; rfl
  have hEnd_unch_resp : ∀ a, (∀ k < 24, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + k)) → sEnd.cpu.mem.read8 a = sF.cpu.mem.read8 a := fun a ha => by
    rw [hEnd_mem]; exact hOut24 a fun j hj => by dsimp only [respBase]; rw [llmBssAddr_add]; exact ha j hj
  have hEnd_inv : LlmExecInv P ctx (σ.setSlot kvSlot.toNat slot') sEnd P.L.bundle.numProgs wBase shmBase :=
    llmExecInv_setSlot_of_frame hSlotLt hinv (by rw [hsEnd]; simp [h4r]) (hfF.trans (hEnd_mem ▸ hfw5))
      (by rw [hsEnd]; change s4.cpu.os.fs = _; rw [h4_os, hFos]) (by rw [hsEnd]; change s4.dev.ane = _; rw [h4_dev, hFdev])
      (fun r hr => by rw [hsEnd]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> · simp [readReg64_writeReg64_gpr]; rw [h4_regs _ (by decide) (by decide) (by decide)]; exact hFregs _ (by simp))
      (fun j hj k hk => by rw [hEnd_unch_resp _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]; exact hUnchFBss _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun other hOther heq k hk => by rw [hEnd_unch_resp _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]; exact hUnchFBss _ (by omega) (by omega) (by omega) (by omega) (by omega))
      (fun other hOther heq o ho => by
        have hOFit := llmBss_kvSlot_fit P.L hOther
        rw [hEnd_unch_resp _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
        exact hUnchF _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)) (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)) (fun o' ho' => llmBss_kvSlot_ne_other P.L hOther hSlotLt heq ho ho'))
      (llmSlotMatchesMem_of_eq hMatchF
        (fun k hk => hEnd_unch_resp _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)))
        (fun o ho => hEnd_unch_resp _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))))
  exact hcont sEnd (by rw [hsEnd]; rfl) hEnd_inv (by rw [hsEnd]; simp [readReg64_writeReg64_gpr]; rfl) (by rw [hsEnd]; simp [readReg64_writeReg64_gpr])
    (by rw [hEnd_mem]; exact hBytes24)
    (llmShmUnchanged_of_readBytes hinv hEnd_inv fun off hoff => by
      rw [hEnd_unch_resp _ (fun b hb => (llmBss_addr_ne_shm hshm (by omega) hoff).symm)]
      exact hUnchF _ (fun b hb => (llmBss_addr_ne_shm hshm (by omega) hoff).symm) (fun b hb => (llmBss_addr_ne_shm hshm (by omega) hoff).symm)
        (fun o ho1 ho2 => (llmBss_addr_ne_shm hshm (by omega) hoff).symm) (fun o ho => (llmBss_addr_ne_shm hshm (by omega) hoff).symm))
    (by rw [hsEnd]; exact h4_os.trans hFos) (by rw [hsEnd]; exact h4_dev.trans hFdev) hFex hFop hFld hFcl

theorem prefill_nan_poison_247 {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s sN : VaneState} {tr trN : List VaneEffect}
    {wBase shmBase : BitVec 64} {reqId : UInt64} {kvSlot : UInt32}
    {origLastTopK : Option SlotTopKOut} {expectedExecs : Nat}
    (hSlotLt : kvSlot.toNat < spec.maxSlots)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hReqId : s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec)
    (hReqSlot : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) = kvSlot.toBitVec)
    (hNr : sN.cpu.status = .Running) (hNpc : sN.cpu.pc = pcAt 247)
    (hfN : MemFramePreserved s.cpu.mem sN.cpu.mem)
    (hUnchN : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
      (∀ off < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + kvSlot.toNat * P.L.bundle.bss.kvSlotStride + off)) →
      sN.cpu.mem.read8 a = s.cpu.mem.read8 a)
    (hNos : sN.cpu.os = s.cpu.os) (hNdev : sN.dev = s.dev)
    (hNex : accelExecCount trN = accelExecCount tr + expectedExecs)
    (hNop : aneOpenCount trN = aneOpenCount tr)
    (hNld : aneLoadCount trN = aneLoadCount tr)
    (hNcl : aneCloseCount trN = aneCloseCount tr)
    (hNregs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      sN.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hcont : ∀ sEnd,
      sEnd.cpu.pc = pcAt 502 →
      LlmExecInv P ctx (σ.setSlot kvSlot.toNat { initLlmKvSlotState spec with lastTopK := origLastTopK }) sEnd P.L.bundle.numProgs wBase shmBase →
      sEnd.cpu.readReg64 .x0 = llmBssAddr P.L P.L.bundle.bss.respBufOff →
      sEnd.cpu.readReg64 .x1 = 24#64 →
      sEnd.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.respBufOff) 24 =
        encodeVaneResponse (.prefillOk reqId kvSlot POS_POISONED) →
      shmUnchanged s sEnd →
      sEnd.cpu.os = s.cpu.os → sEnd.dev = s.dev →
      accelExecCount trN = accelExecCount tr + expectedExecs →
      aneOpenCount trN = aneOpenCount tr →
      aneLoadCount trN = aneLoadCount tr →
      aneCloseCount trN = aneCloseCount tr →
      VaneServerStepReachesTrace .h17 done sEnd trN) :
    VaneServerStepReachesTrace .h17 done sN trN := by
  have hOrd := llmBss_chain_order P.L; have hReqGe := P.L.bssBounds.reqBuf_ge_prefill
  have hSlotPosGe := P.L.bssBounds.slotPos_ge; have hSlotFit := llmBss_kvSlot_fit P.L hSlotLt
  have hZext := prefill_zext_u32 kvSlot
  have hNmem := llmMemOk_of_frame hinv.memOk hfN; have hNcode := hNmem.codeLoaded
  have hCfg6_N := llmCfg_bss_at hNmem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hN_reqSlot : sN.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) = kvSlot.toBitVec := by
    rw [← hReqSlot]; refine read32_eq_of_read8 fun k hk => ?_; rw [llmBssAddr_add]
    exact hUnchN _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun o ho => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
  refine ls_ldr64 247 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
    (llmBssAddr P.L P.L.bundle.bss.reqBufOff) hNr hNpc hNcode
    (by rw [hNregs 19#5 (Or.inl rfl), hinv.x19_eq]) hCfg6_N.1 hCfg6_N.2.1 ?_
  refine ls_ldr32 248 (.gpr 24#5) .x9 0x10#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) kvSlot.toBitVec
    (by simp [hNr]) rfl hNcode (by simp [readReg64_writeReg64_gpr, llmBssAddr_add])
    (llmBss_canRead hNmem (by omega)) hN_reqSlot ?_
  apply srv_with_state; intro sNa hsNa
  have hNa_mem : sNa.cpu.mem = sN.cpu.mem := by rw [hsNa]; rfl
  refine llm_zero_kv_slot_at (idx0 := 249) (slotReg := 24#5) (blImm := 0x7c8#64) hSlotLt
    (by rw [hsNa]; simp [hNr]) (by rw [hsNa]; rfl) (hNa_mem ▸ hNmem)
    (by rw [hsNa]; simp [readReg64_writeReg64_gpr, hZext])
    (by rw [hsNa]; simp [readReg64_writeReg64_gpr, hNregs 19#5 (Or.inl rfl), hinv.x19_eq]) ?_
  intro sZ hZr hZpc hfZ hZeroZ hOutZ hZos hZdev hZreg
  have hZmem := llmMemOk_of_frame hNmem (hNa_mem ▸ hfZ)
  have hZ_x24 : sZ.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 kvSlot.toNat := by
    rw [hZreg 24#5 (by decide) (by decide), hsNa]; simp [readReg64_writeReg64_gpr, hZext]
  have hZ_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      sZ.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr => by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [hZreg _ (by decide) (by decide), hsNa]; simp [readReg64_writeReg64_gpr]; exact hNregs _ (by simp)
  refine llm_write_slotPos_at (idx0 := 251) (tmpReg := 10#5) (slotReg := 24#5) (valReg := .xzr) (val := 0#64)
    hSlotLt hZr hZpc hZmem (by rw [hZ_regs 19#5 (Or.inl rfl), hinv.x19_eq]) hZ_x24 rfl ?_
  intro sP0 hP0r hP0pc hfP hPosP hOutP hP0os hP0dev hP0reg
  have hP0code := hfP.codeLoaded hZmem.codeLoaded
  refine ls_movn 254 .x12 0#16 0 0xffffffffffffffff#64 hP0r hP0pc hP0code ?_
  refine ls_b 255 264 0x24#64 (by simp [hP0r]) rfl hP0code ?_
  have hP_match : LlmSlotMatchesMem P.L sP0.cpu.mem kvSlot.toNat { initLlmKvSlotState spec with lastTopK := origLastTopK } := by
    have hInit := llmSlotMatchesMem_init P (m := sP0.cpu.mem) hSlotLt hPosP fun off hoff => by
      rw [hOutP _ fun j hj => (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm]; exact hZeroZ off hoff
    exact { hInit with }
  exact prefill_send_ok_264 hSlotLt hinv hReqId (by simp [hP0r]) rfl
    ((hfN.trans (hNa_mem ▸ hfZ)).trans hfP) hP_match
    (fun a haLA haPos haScr haKv => by change sP0.cpu.mem.read8 a = _; rw [hOutP a haPos, hOutZ a haKv, hNa_mem]; exact hUnchN a haLA haScr haKv)
    (hP0os.trans (hZos.trans (by rw [hsNa]; exact hNos))) (hP0dev.trans (hZdev.trans (by rw [hsNa]; exact hNdev)))
    hNex hNop hNld hNcl
    (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp [readReg64_writeReg64_gpr]; rw [hP0reg _ (by decide)]; exact hZ_regs _ (by simp))
    (by simp [readReg64_writeReg64_gpr, hP0reg 24#5 (by decide), hZ_x24])
    (by simp [readReg64_writeReg64_gpr]; rfl) hcont

theorem prefill_all_ok_256 {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s sK : VaneState} {tr trK : List VaneEffect}
    {wBase shmBase : BitVec 64} {reqId : UInt64} {kvSlot pos : UInt32} {count : Nat}
    {origLastTopK : Option SlotTopKOut} {kFin vFin : Array (Machine.Surface UInt16)}
    {expectedExecs : Nat}
    (hSlotLt : kvSlot.toNat < spec.maxSlots)
    (hPosFit : pos.toNat + count ≤ spec.ctxLen)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hReqId : s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec)
    (hReqSlot : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) = kvSlot.toBitVec)
    (hReqPos : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) = pos.toBitVec)
    (hReqCnt : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 24)) = BitVec.ofNat 32 count)
    (hKr : sK.cpu.status = .Running) (hKpc : sK.cpu.pc = pcAt 256)
    (hfK : MemFramePreserved s.cpu.mem sK.cpu.mem)
    (hkSzF : kFin.size = spec.numLayers) (hvSzF : vFin.size = spec.numLayers)
    (hKvF : ∀ l (hl : l < spec.numLayers),
      SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (kFin[l]'(hkSzF.symm ▸ hl)) ∧
      SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (vFin[l]'(hvSzF.symm ▸ hl)) ∧
      SurfaceClean (kFin[l]'(hkSzF.symm ▸ hl)) ∧ SurfaceClean (vFin[l]'(hvSzF.symm ▸ hl)) ∧
      sK.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + kvSlot.toNat * P.L.bundle.bss.kvSlotStride +
        (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
        surfaceToBytes (kFin[l]'(hkSzF.symm ▸ hl)) ∧
      sK.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + kvSlot.toNat * P.L.bundle.bss.kvSlotStride +
        (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
        surfaceToBytes (vFin[l]'(hvSzF.symm ▸ hl)))
    (hUnchK : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
      (∀ off < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + kvSlot.toNat * P.L.bundle.bss.kvSlotStride + off)) →
      sK.cpu.mem.read8 a = s.cpu.mem.read8 a)
    (hKos : sK.cpu.os = s.cpu.os) (hKdev : sK.dev = s.dev)
    (hKex : accelExecCount trK = accelExecCount tr + expectedExecs)
    (hKop : aneOpenCount trK = aneOpenCount tr)
    (hKld : aneLoadCount trK = aneLoadCount tr)
    (hKcl : aneCloseCount trK = aneCloseCount tr)
    (hKregs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      sK.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hcont : ∀ sEnd,
      let slot' : LlmKvSlotState := { pos := pos.toNat + count, kCache := kFin, vCache := vFin, lastTopK := origLastTopK }
      sEnd.cpu.pc = pcAt 502 →
      LlmExecInv P ctx (σ.setSlot kvSlot.toNat slot') sEnd P.L.bundle.numProgs wBase shmBase →
      sEnd.cpu.readReg64 .x0 = llmBssAddr P.L P.L.bundle.bss.respBufOff →
      sEnd.cpu.readReg64 .x1 = 24#64 →
      sEnd.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.respBufOff) 24 =
        encodeVaneResponse (.prefillOk reqId kvSlot (pos.toNat + count).toUInt32) →
      shmUnchanged s sEnd →
      sEnd.cpu.os = s.cpu.os → sEnd.dev = s.dev →
      accelExecCount trK = accelExecCount tr + expectedExecs →
      aneOpenCount trK = aneOpenCount tr →
      aneLoadCount trK = aneLoadCount tr →
      aneCloseCount trK = aneCloseCount tr →
      VaneServerStepReachesTrace .h17 done sEnd trK) :
    VaneServerStepReachesTrace .h17 done sK trK := by
  have hOrd := llmBss_chain_order P.L; have hCtxLt32 := specValid_ctxLt P.specValid
  have hPosPoisonV : POS_POISONED.toNat = 2 ^ 32 - 1 := rfl
  have hReqGe := P.L.bssBounds.reqBuf_ge_prefill; have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hSlotFit := llmBss_kvSlot_fit P.L hSlotLt; have hZext := prefill_zext_u32
  have hCntZE : (BitVec.ofNat 32 count).zeroExtend 64 = BitVec.ofNat 64 count := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : count < 2 ^ 32), Nat.mod_eq_of_lt (by omega : count < 2 ^ 64)]
  have hKmem := llmMemOk_of_frame hinv.memOk hfK; have hKcode := hKmem.codeLoaded
  have hCfg6_K := llmCfg_bss_at hKmem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hK_rd32 : ∀ off, off + 4 ≤ 28 →
      sK.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + off)) =
      s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + off)) := fun off hle =>
    read32_eq_of_read8 fun k hk => by
      rw [llmBssAddr_add]
      exact hUnchK _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
        (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
        (fun o ho => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
  refine ls_ldr64 256 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
    (llmBssAddr P.L P.L.bundle.bss.reqBufOff) hKr hKpc hKcode
    (by rw [hKregs 19#5 (Or.inl rfl), hinv.x19_eq]) hCfg6_K.1 hCfg6_K.2.1 ?_
  refine ls_ldr32 257 (.gpr 24#5) .x9 0x10#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) kvSlot.toBitVec
    (by simp [hKr]) rfl hKcode (by simp [readReg64_writeReg64_gpr, llmBssAddr_add])
    (llmBss_canRead hKmem (by omega)) (by change sK.cpu.mem.read32 _ = _; rw [hK_rd32 16 (by omega), hReqSlot]) ?_
  refine ls_ldr32 258 .x11 .x9 0x14#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) pos.toBitVec
    (by simp [hKr]) rfl hKcode (by simp [readReg64_writeReg64_gpr, llmBssAddr_add])
    (llmBss_canRead hKmem (by omega)) (by change sK.cpu.mem.read32 _ = _; rw [hK_rd32 20 (by omega), hReqPos]) ?_
  refine ls_ldr32 259 .x12 .x9 0x18#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 24)) (BitVec.ofNat 32 count)
    (by simp [hKr]) rfl hKcode (by simp [readReg64_writeReg64_gpr, llmBssAddr_add])
    (llmBss_canRead hKmem (by omega)) (by change sK.cpu.mem.read32 _ = _; rw [hK_rd32 24 (by omega), hReqCnt]) ?_
  refine ls_addRegLsl 260 .x12 .x11 .x12 0 (BitVec.ofNat 64 (pos.toNat + count))
    (by simp [hKr]) rfl hKcode
    (by have hZPos := hZext pos
        simp [readReg64_writeReg64_gpr, hZPos, hCntZE, show (0 : Nat) % 64 = 0 from rfl, BitVec.shiftLeft_zero, bv64_add_ofNat_pack]) ?_
  apply srv_with_state; intro sKa hsKa
  have hKa_mem : sKa.cpu.mem = sK.cpu.mem := by rw [hsKa]; rfl
  refine llm_write_slotPos_at (idx0 := 261) (tmpReg := 10#5) (slotReg := 24#5) (valReg := .x12)
    (val := BitVec.ofNat 64 (pos.toNat + count)) hSlotLt
    (by rw [hsKa]; simp [hKr]) (by rw [hsKa]; rfl) (hKa_mem ▸ hKmem)
    (by rw [hsKa]; simp [readReg64_writeReg64_gpr, hKregs 19#5 (Or.inl rfl), hinv.x19_eq])
    (by rw [hsKa]; simp [readReg64_writeReg64_gpr, hZext])
    (by rw [hsKa]; simp [readReg64_writeReg64_gpr]) ?_
  intro sP hPr hPpc hfwP hPosP hOutP hPos hPdev hPreg
  let slot' : LlmKvSlotState := { pos := pos.toNat + count, kCache := kFin, vCache := vFin, lastTopK := origLastTopK }
  have hKvPres : ∀ (isV : Bool) (l : Nat) (hl : l < spec.numLayers),
      let off := P.L.bundle.bss.kvBaseOff + kvSlot.toNat * P.L.bundle.bss.kvSlotStride + (2 * l + if isV then 1 else 0) * P.L.bundle.bss.kvPersistBytes
      sP.cpu.mem.readBytes (llmBssAddr P.L off) P.L.bundle.bss.kvPersistBytes =
      sK.cpu.mem.readBytes (llmBssAddr P.L off) P.L.bundle.bss.kvPersistBytes := fun isV l hl => by
    apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
    intro k hk1 _; have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, llmBssAddr_add, ← hKa_mem]
    have hIn := P.L.bssBounds.kvLayerSurface_in_slot kvSlot.toNat l hl isV
    exact hOutP _ fun j hj => (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm
  have hP_match : LlmSlotMatchesMem P.L sP.cpu.mem kvSlot.toNat slot' := {
    clean := ⟨hkSzF, hvSzF, fun l hl => (hKvF l (hkSzF ▸ hl)).2.2.1, fun l hl => (hKvF l (hvSzF ▸ hl)).2.2.2.1⟩
    kSize := hkSzF, vSize := hvSzF, posLe := hPosFit, posEq := hPosP
    kDims := fun l hl => (hKvF l hl).1, vDims := fun l hl => (hKvF l hl).2.1
    kMem := fun l hl => by rw [← (hKvF l hl).2.2.2.2.1]; simpa using hKvPres false l hl
    vMem := fun l hl => by rw [← (hKvF l hl).2.2.2.2.2]; simpa using hKvPres true l hl
  }
  exact prefill_send_ok_264 hSlotLt hinv hReqId hPr hPpc (hfK.trans (hKa_mem ▸ hfwP)) hP_match
    (fun a haLA haPos haScr haKv => by rw [hOutP a haPos, hKa_mem]; exact hUnchK a haLA haScr haKv)
    (hPos.trans (by rw [hsKa]; exact hKos)) (hPdev.trans (by rw [hsKa]; exact hKdev))
    hKex hKop hKld hKcl
    (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · rw [hPreg _ (by decide), hsKa]; simp [readReg64_writeReg64_gpr]; exact hKregs _ (by simp))
    (by rw [hPreg 24#5 (by decide), hsKa]; simp [readReg64_writeReg64_gpr, hZext])
    (by rw [hPreg 12#5 (by decide), hsKa]; simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          show (12#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        rw [show (pos.toNat + count).toUInt32.toBitVec = BitVec.ofNat 32 (pos.toNat + count) from rfl]
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : pos.toNat + count < 2 ^ 64)]) hcont

end Vane.Proofs.Elf.LlmPrefill
