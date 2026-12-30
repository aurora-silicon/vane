module


import all Vane.Proofs.Elf.Llm.StepRules
public import Vane.Proofs.Elf.Llm.Inv
import Vane.Proofs.Elf.ServerStepComb
import all Vane.Proofs.Elf.Llm.TopKProps
import Vane.Proofs.Elf.Llm.SurfaceBridge
import Vane.Proofs.Elf.Llm.DecodeCoreHelpers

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

theorem readBytes_prefillOk_eq {m : Arm64.Memory} {respBuf : BitVec 64}
    {reqId : UInt64} {kvSlot newPos : UInt32}
    (h0 : m.read32 respBuf = TAG_PREFILL_OK.toBitVec)
    (h4 : m.read32 (respBuf + 4#64) = 0#32)
    (h8 : m.read64 (respBuf + 8#64) = reqId.toBitVec)
    (h16 : m.read32 (respBuf + 16#64) = kvSlot.toBitVec)
    (h20 : m.read32 (respBuf + 20#64) = newPos.toBitVec) :
    m.readBytes respBuf 24 = encodeVaneResponse (.prefillOk reqId kvSlot newPos) := by
  unfold encodeVaneResponse encodePacketHeader
  have hS1 : m.readBytes respBuf 24 = m.readBytes respBuf 4 ++ m.readBytes (respBuf + 4#64) 20 := by
    simpa [show BitVec.ofNat 64 4 = 4#64 from rfl] using readBytes_add m respBuf 4 20
  have hS2 : m.readBytes (respBuf + 4#64) 20 = m.readBytes (respBuf + 4#64) 4 ++ m.readBytes (respBuf + 8#64) 16 := by
    have hA : respBuf + 4#64 + BitVec.ofNat 64 4 = respBuf + 8#64 := by rw [BitVec.add_assoc]; congr 1
    simpa [hA] using readBytes_add m (respBuf + 4#64) 4 16
  have hS3 : m.readBytes (respBuf + 8#64) 16 = m.readBytes (respBuf + 8#64) 8 ++ m.readBytes (respBuf + 16#64) 8 := by
    have hA : respBuf + 8#64 + BitVec.ofNat 64 8 = respBuf + 16#64 := by rw [BitVec.add_assoc]; congr 1
    simpa [hA] using readBytes_add m (respBuf + 8#64) 8 8
  have hS4 : m.readBytes (respBuf + 16#64) 8 = m.readBytes (respBuf + 16#64) 4 ++ m.readBytes (respBuf + 20#64) 4 := by
    have hA : respBuf + 16#64 + BitVec.ofNat 64 4 = respBuf + 20#64 := by rw [BitVec.add_assoc]; congr 1
    simpa [hA] using readBytes_add m (respBuf + 16#64) 4 4
  rw [hS1, hS2, hS3, hS4,
      readBytes4_eq_encodeU32LE m respBuf TAG_PREFILL_OK h0,
      readBytes4_eq_encodeU32LE m (respBuf + 4#64) 0 h4,
      readBytes8_eq_encodeU64LE m (respBuf + 8#64) reqId h8,
      readBytes4_eq_encodeU32LE m (respBuf + 16#64) kvSlot h16,
      readBytes4_eq_encodeU32LE m (respBuf + 20#64) newPos h20]
  simp [List.append_assoc]

private theorem prefill_send_ok_resp_mem {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    (hRespGe : 24 ≤ P.L.bssBounds.respBufBytes)
    (m0 : Arm64.Memory) (reqId : UInt64) (kvSlot newPos : UInt32) :
    let respBase := llmBssAddr P.L P.L.bundle.bss.respBufOff
    let mEnd :=
      ((((m0.write32 respBase TAG_PREFILL_OK.toBitVec).write32 (respBase + 4#64) 0#32).write64
        (respBase + 8#64) reqId.toBitVec).write32 (respBase + 16#64) kvSlot.toBitVec).write32
        (respBase + 20#64) newPos.toBitVec
    (∀ a, (∀ k < 24, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + k)) → mEnd.read8 a = m0.read8 a) ∧
    mEnd.readBytes respBase 24 = encodeVaneResponse (.prefillOk reqId kvSlot newPos) := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  intro respBase mEnd
  have hRAdd : ∀ n : Nat, respBase + BitVec.ofNat 64 n = llmBssAddr P.L (P.L.bundle.bss.respBufOff + n) :=
    fun n => llmBssAddr_add P.L P.L.bundle.bss.respBufOff n
  refine ⟨fun a ha => ?_, ?_⟩
  · dsimp only [mEnd]
    rw [read8_write32_ne _ _ (fun j hj => by rw [show respBase + 20#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20) from hRAdd 20, llmBssAddr_add, Nat.add_assoc]; exact ha (20 + j) (by omega)),
        read8_write32_ne _ _ (fun j hj => by rw [show respBase + 16#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 16) from hRAdd 16, llmBssAddr_add, Nat.add_assoc]; exact ha (16 + j) (by omega)),
        read8_write64_ne _ _ (fun j hj => by rw [show respBase + 8#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 8) from hRAdd 8, llmBssAddr_add, Nat.add_assoc]; exact ha (8 + j) (by omega)),
        read8_write32_ne _ _ (fun j hj => by rw [show respBase + 4#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 4) from hRAdd 4, llmBssAddr_add, Nat.add_assoc]; exact ha (4 + j) (by omega)),
        read8_write32_ne _ _ (fun j hj => by rw [hRAdd j]; exact ha j (by omega))]
  · refine readBytes_prefillOk_eq ?_ ?_ ?_ ?_ ?_
    · have h1 : ∀ k < 4, mEnd.read8 (respBase + BitVec.ofNat 64 k) =
          (m0.write32 respBase TAG_PREFILL_OK.toBitVec).read8 (respBase + BitVec.ofNat 64 k) := fun k hk => by
        dsimp only [mEnd]
        rw [read8_write32_ne _ _ (fun j hj => by rw [hRAdd k, show respBase + 20#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20) from hRAdd 20, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
            read8_write32_ne _ _ (fun j hj => by rw [hRAdd k, show respBase + 16#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 16) from hRAdd 16, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
            read8_write64_ne _ _ (fun j hj => by rw [hRAdd k, show respBase + 8#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 8) from hRAdd 8, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
            read8_write32_ne _ _ (fun j hj => by rw [hRAdd k, show respBase + 4#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 4) from hRAdd 4, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
      rw [read32_eq_of_read8 h1, read32_write32_self]
    · have h1 : ∀ k < 4, mEnd.read8 (respBase + 4#64 + BitVec.ofNat 64 k) =
          ((m0.write32 respBase TAG_PREFILL_OK.toBitVec).write32 (respBase + 4#64) 0#32).read8
            (respBase + 4#64 + BitVec.ofNat 64 k) := fun k hk => by
        dsimp only [mEnd]
        rw [read8_write32_ne _ _ (fun j hj => by rw [show respBase + 4#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 4) from hRAdd 4, llmBssAddr_add, show respBase + 20#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20) from hRAdd 20, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
            read8_write32_ne _ _ (fun j hj => by rw [show respBase + 4#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 4) from hRAdd 4, llmBssAddr_add, show respBase + 16#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 16) from hRAdd 16, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
            read8_write64_ne _ _ (fun j hj => by rw [show respBase + 4#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 4) from hRAdd 4, llmBssAddr_add, show respBase + 8#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 8) from hRAdd 8, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
      rw [read32_eq_of_read8 h1, read32_write32_self]
    · have h1 : ∀ k < 8, mEnd.read8 (respBase + 8#64 + BitVec.ofNat 64 k) =
          (((m0.write32 respBase TAG_PREFILL_OK.toBitVec).write32 (respBase + 4#64) 0#32).write64
            (respBase + 8#64) reqId.toBitVec).read8 (respBase + 8#64 + BitVec.ofNat 64 k) := fun k hk => by
        dsimp only [mEnd]
        rw [read8_write32_ne _ _ (fun j hj => by rw [show respBase + 8#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 8) from hRAdd 8, llmBssAddr_add, show respBase + 20#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20) from hRAdd 20, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
            read8_write32_ne _ _ (fun j hj => by rw [show respBase + 8#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 8) from hRAdd 8, llmBssAddr_add, show respBase + 16#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 16) from hRAdd 16, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
      rw [read64_eq_of_read8 h1, read64_write64_self]
    · have h1 : ∀ k < 4, mEnd.read8 (respBase + 16#64 + BitVec.ofNat 64 k) =
          ((((m0.write32 respBase TAG_PREFILL_OK.toBitVec).write32 (respBase + 4#64) 0#32).write64
            (respBase + 8#64) reqId.toBitVec).write32 (respBase + 16#64) kvSlot.toBitVec).read8
            (respBase + 16#64 + BitVec.ofNat 64 k) := fun k hk => by
        dsimp only [mEnd]
        rw [read8_write32_ne _ _ (fun j hj => by rw [show respBase + 16#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 16) from hRAdd 16, llmBssAddr_add, show respBase + 20#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20) from hRAdd 20, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
      rw [read32_eq_of_read8 h1, read32_write32_self]
    · dsimp only [mEnd]; rw [read32_write32_self]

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
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hmem := hinv.memOk
  have hshm := hinv.shmMapped
  have hReqGe := P.L.bssBounds.reqBuf_ge_prefill
  have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hRespGe : 24 ≤ P.L.bssBounds.respBufBytes := by
    have := P.L.bssBounds.respBuf_ge; omega
  have hSlotFit := llmBss_kvSlot_fit P.L hSlotLt
  have hFmem := llmMemOk_of_frame hmem hfF
  have hFcode := hFmem.codeLoaded
  have hCfg6_F := llmCfg_bss_at hFmem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg7_F := llmCfg_bss_at hFmem 7 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hF_reqId : sF.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec := by
    rw [← hReqId]; refine read64_eq_of_read8 fun k hk => ?_; rw [llmBssAddr_add]
    exact hUnchF _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun o ho => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
  have hSlot32 : (BitVec.ofNat 64 kvSlot.toNat).truncate 32 = kvSlot.toBitVec := by
    apply BitVec.eq_of_toNat_eq
    have hlt32 : kvSlot.toNat < 2 ^ 32 := kvSlot.toBitVec.isLt
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (by omega : kvSlot.toNat < 2 ^ 64), Nat.mod_eq_of_lt hlt32]
    rfl
  let respBase := llmBssAddr P.L P.L.bundle.bss.respBufOff
  refine ls_ldr64 264 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
    (llmBssAddr P.L P.L.bundle.bss.reqBufOff) hFr hFpc hFcode
    (by rw [hFregs 19#5 (Or.inl rfl), hinv.x19_eq]) hCfg6_F.1 hCfg6_F.2.1 ?_
  refine ls_ldr64 265 .x10 (.gpr 19#5) 0x38#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x38#64)
    respBase (by simp [hFr]) rfl hFcode
    (by simp [readReg64_writeReg64_gpr, hFregs 19#5 (Or.inl rfl), hinv.x19_eq]) hCfg7_F.1 hCfg7_F.2.1 ?_
  refine ls_movz 266 .x11 0x82#16 0 0x82#64 (by simp [hFr]) rfl hFcode ?_
  have hcw0 : sF.cpu.mem.canWrite respBase 4 = true := llmBss_canWrite hFmem (by omega)
  refine ls_str32 267 .x11 .x10 0#64 respBase TAG_PREFILL_OK.toBitVec (by simp [hFr]) rfl hFcode
    (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr]; rfl) hcw0 ?_
  apply srv_with_state; intro s1 hs1
  have h1_mem : s1.cpu.mem = sF.cpu.mem.write32 respBase TAG_PREFILL_OK.toBitVec := by rw [hs1]; rfl
  have h1_os : s1.cpu.os = sF.cpu.os := by rw [hs1]; rfl
  have h1_dev : s1.dev = sF.dev := by rw [hs1]
  have h1r : s1.cpu.status = .Running := by rw [hs1]; simp [hFr]
  have h1_x9 : s1.cpu.readReg64 .x9 = llmBssAddr P.L P.L.bundle.bss.reqBufOff := by rw [hs1]; simp [readReg64_writeReg64_gpr]
  have h1_x10 : s1.cpu.readReg64 .x10 = respBase := by rw [hs1]; simp [readReg64_writeReg64_gpr]
  have h1_x12 : (s1.cpu.readReg64 .x12).truncate 32 = newPos.toBitVec := by rw [hs1]; simp [readReg64_writeReg64_gpr, hFx12]
  have h1_x24 : s1.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 kvSlot.toNat := by rw [hs1]; simp [readReg64_writeReg64_gpr, hFx24]
  have h1_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr => by
    rw [hs1]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp [readReg64_writeReg64_gpr]; exact hFregs _ (by simp)
  have hfw1 := memFramePreserved_write32 TAG_PREFILL_OK.toBitVec hcw0
  have hcw4 : (sF.cpu.mem.write32 respBase TAG_PREFILL_OK.toBitVec).canWrite (respBase + 4#64) 4 = true := by
    have h := hfw1.canWrite (llmBss_canWrite hFmem (off := P.L.bundle.bss.respBufOff + 4) (len := 4) (by omega))
    rwa [show respBase + 4#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 4) by
      dsimp only [respBase]; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, llmBssAddr_add]]
  refine ls_str32 268 .xzr .x10 4#64 (respBase + 4#64) 0#32 h1r (by rw [hs1]; rfl) (h1_mem ▸ hfw1.codeLoaded hFcode)
    (by simp [h1_x10]) rfl (h1_mem ▸ hcw4) ?_
  apply srv_with_state; intro s2 hs2
  have h2_mem : s2.cpu.mem = (sF.cpu.mem.write32 respBase TAG_PREFILL_OK.toBitVec).write32 (respBase + 4#64) 0#32 := by rw [hs2, ← h1_mem]; rfl
  have h2_os : s2.cpu.os = sF.cpu.os := by rw [hs2]; exact h1_os
  have h2_dev : s2.dev = sF.dev := by rw [hs2]; exact h1_dev
  have h2r : s2.cpu.status = .Running := by rw [hs2]; simp [h1r]
  have h2_x9 : s2.cpu.readReg64 .x9 = llmBssAddr P.L P.L.bundle.bss.reqBufOff := by rw [hs2]; exact h1_x9
  have h2_x10 : s2.cpu.readReg64 .x10 = respBase := by rw [hs2]; exact h1_x10
  have h2_x12 : (s2.cpu.readReg64 .x12).truncate 32 = newPos.toBitVec := by rw [hs2]; exact h1_x12
  have h2_x24 : s2.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 kvSlot.toNat := by rw [hs2]; exact h1_x24
  have h2_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      s2.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr => by rw [hs2]; exact h1_regs r hr
  have hfw2 := hfw1.trans (memFramePreserved_write32 0#32 hcw4)
  have hReqId_w2 : ((sF.cpu.mem.write32 respBase TAG_PREFILL_OK.toBitVec).write32 (respBase + 4#64) 0#32).read64
      (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec := by
    rw [← hF_reqId]; refine read64_eq_of_read8 fun k hk => ?_
    have h4 : respBase + 4#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 4) := by
      dsimp only [respBase]; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, llmBssAddr_add]
    rw [h4, llmBssAddr_add,
        read8_write32_ne _ _ (fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
        read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
  refine ls_ldr64 269 .x11 .x9 8#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) reqId.toBitVec
    h2r (by rw [hs2]; rfl) (h2_mem ▸ hfw2.codeLoaded hFcode) (by simp [h2_x9, llmBssAddr_add])
    (h2_mem ▸ hfw2.canRead (llmBss_canRead hFmem (by omega))) (h2_mem ▸ hReqId_w2) ?_
  have hcw8 : ((sF.cpu.mem.write32 respBase TAG_PREFILL_OK.toBitVec).write32 (respBase + 4#64) 0#32).canWrite (respBase + 8#64) 8 = true := by
    have h := hfw2.canWrite (llmBss_canWrite hFmem (off := P.L.bundle.bss.respBufOff + 8) (len := 8) (by omega))
    rwa [show respBase + 8#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 8) by
      dsimp only [respBase]; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, llmBssAddr_add]]
  refine ls_str64 270 .x11 .x10 8#64 (respBase + 8#64) reqId.toBitVec
    (by simp [h2r]) rfl (h2_mem ▸ hfw2.codeLoaded hFcode) (by simp [readReg64_writeReg64_gpr, h2_x10])
    (by simp [readReg64_writeReg64_gpr]) (h2_mem ▸ hcw8) ?_
  apply srv_with_state; intro s3 hs3
  have h3_mem : s3.cpu.mem = ((sF.cpu.mem.write32 respBase TAG_PREFILL_OK.toBitVec).write32 (respBase + 4#64) 0#32).write64 (respBase + 8#64) reqId.toBitVec := by
    rw [hs3, ← h2_mem]; rfl
  have h3_os : s3.cpu.os = sF.cpu.os := by rw [hs3]; exact h2_os
  have h3_dev : s3.dev = sF.dev := by rw [hs3]; exact h2_dev
  have h3r : s3.cpu.status = .Running := by rw [hs3]; simp [h2r]
  have h3_x10 : s3.cpu.readReg64 .x10 = respBase := by rw [hs3]; simp [readReg64_writeReg64_gpr, h2_x10]
  have h3_x12 : (s3.cpu.readReg64 .x12).truncate 32 = newPos.toBitVec := by rw [hs3]; simp [readReg64_writeReg64_gpr, h2_x12]
  have h3_x24 : s3.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 kvSlot.toNat := by rw [hs3]; simp [readReg64_writeReg64_gpr, h2_x24]
  have h3_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      s3.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr => by
    rw [hs3]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp [readReg64_writeReg64_gpr]; exact h2_regs _ (by simp)
  have hfw3 := hfw2.trans (memFramePreserved_write64 reqId.toBitVec hcw8)
  have hcw16 : (((sF.cpu.mem.write32 respBase TAG_PREFILL_OK.toBitVec).write32 (respBase + 4#64) 0#32).write64 (respBase + 8#64) reqId.toBitVec).canWrite (respBase + 16#64) 4 = true := by
    have h := hfw3.canWrite (llmBss_canWrite hFmem (off := P.L.bundle.bss.respBufOff + 16) (len := 4) (by omega))
    rwa [show respBase + 16#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 16) by
      dsimp only [respBase]; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, llmBssAddr_add]]
  refine ls_str32 271 (.gpr 24#5) .x10 16#64 (respBase + 16#64) kvSlot.toBitVec
    h3r (by rw [hs3]; rfl) (h3_mem ▸ hfw3.codeLoaded hFcode) (by simp [h3_x10])
    (by simp [h3_x24, hSlot32]) (h3_mem ▸ hcw16) ?_
  apply srv_with_state; intro s4 hs4
  have h4_mem : s4.cpu.mem = (((sF.cpu.mem.write32 respBase TAG_PREFILL_OK.toBitVec).write32 (respBase + 4#64) 0#32).write64 (respBase + 8#64) reqId.toBitVec).write32 (respBase + 16#64) kvSlot.toBitVec := by
    rw [hs4, ← h3_mem]; rfl
  have h4_os : s4.cpu.os = sF.cpu.os := by rw [hs4]; exact h3_os
  have h4_dev : s4.dev = sF.dev := by rw [hs4]; exact h3_dev
  have h4r : s4.cpu.status = .Running := by rw [hs4]; simp [h3r]
  have h4_x10 : s4.cpu.readReg64 .x10 = respBase := by rw [hs4]; exact h3_x10
  have h4_x12 : (s4.cpu.readReg64 .x12).truncate 32 = newPos.toBitVec := by rw [hs4]; exact h3_x12
  have h4_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      s4.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr => by rw [hs4]; exact h3_regs r hr
  have hfw4 := hfw3.trans (memFramePreserved_write32 kvSlot.toBitVec hcw16)
  have hcw20 : ((((sF.cpu.mem.write32 respBase TAG_PREFILL_OK.toBitVec).write32 (respBase + 4#64) 0#32).write64 (respBase + 8#64) reqId.toBitVec).write32 (respBase + 16#64) kvSlot.toBitVec).canWrite (respBase + 20#64) 4 = true := by
    have h := hfw4.canWrite (llmBss_canWrite hFmem (off := P.L.bundle.bss.respBufOff + 20) (len := 4) (by omega))
    rwa [show respBase + 20#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20) by
      dsimp only [respBase]; rw [show (20#64 : BitVec 64) = BitVec.ofNat 64 20 from rfl, llmBssAddr_add]]
  refine ls_str32 272 .x12 .x10 20#64 (respBase + 20#64) newPos.toBitVec
    h4r (by rw [hs4]; rfl) (h4_mem ▸ hfw4.codeLoaded hFcode) (by simp [h4_x10])
    (by simp [h4_x12]) (h4_mem ▸ hcw20) ?_
  have hfw5 := hfw4.trans (memFramePreserved_write32 newPos.toBitVec hcw20)
  refine ls_movReg 273 .x0 .x10 respBase (by simp [h4r]) rfl (h4_mem ▸ hfw5.codeLoaded hFcode)
    (by simp [h4_x10]) ?_
  refine ls_movz 274 .x1 0x18#16 0 24#64 (by simp [h4r]) rfl (h4_mem ▸ hfw5.codeLoaded hFcode) ?_
  refine ls_b 275 502 0x38c#64 (by simp [h4r]) rfl (h4_mem ▸ hfw5.codeLoaded hFcode) ?_
  apply srv_with_state; intro sEnd hsEnd
  have hEnd_mem : sEnd.cpu.mem =
      (((((sF.cpu.mem.write32 respBase TAG_PREFILL_OK.toBitVec).write32 (respBase + 4#64) 0#32).write64
        (respBase + 8#64) reqId.toBitVec).write32 (respBase + 16#64) kvSlot.toBitVec).write32
        (respBase + 20#64) newPos.toBitVec) := by rw [hsEnd, ← h4_mem]; rfl
  have hRespMem := prefill_send_ok_resp_mem P hRespGe sF.cpu.mem reqId kvSlot newPos
  have hEnd_unch_resp : ∀ a, (∀ k < 24, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + k)) →
      sEnd.cpu.mem.read8 a = sF.cpu.mem.read8 a := fun a ha => by
    rw [hEnd_mem]; exact hRespMem.1 a ha
  have hEnd_respBytes : sEnd.cpu.mem.readBytes respBase 24 =
      encodeVaneResponse (.prefillOk reqId kvSlot newPos) := by
    rw [hEnd_mem]; exact hRespMem.2
  have hSz' : (σ.setSlot kvSlot.toNat slot').slots.size = spec.maxSlots := by
    unfold LlmServerState.setSlot; split <;> simp [hinv.slotsSize]
  have hEnd_inv : LlmExecInv P ctx (σ.setSlot kvSlot.toNat slot') sEnd P.L.bundle.numProgs wBase shmBase := by
    refine llmExecInv_of_frame hinv (by rw [hsEnd]; simp [h4r]) (hfF.trans (hEnd_mem ▸ hfw5))
      (by rw [hsEnd]; change s4.cpu.os.fs = _; rw [h4_os, hFos])
      (by rw [hsEnd]; change s4.dev.ane = _; rw [h4_dev, hFdev])
      (fun r hr => by
        rw [hsEnd]
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [setPC_readReg64, readReg64_writeReg64_gpr, setMem_readReg64,
            show (19#5 == 31#5) = false by decide, show (20#5 == 31#5) = false by decide,
            show (21#5 == 31#5) = false by decide, show (22#5 == 31#5) = false by decide,
            show (23#5 == 31#5) = false by decide, show (28#5 == 31#5) = false by decide,
            show (19#5 == 0#5) = false by decide, show (19#5 == 1#5) = false by decide,
            show (20#5 == 0#5) = false by decide, show (20#5 == 1#5) = false by decide,
            show (21#5 == 0#5) = false by decide, show (21#5 == 1#5) = false by decide,
            show (22#5 == 0#5) = false by decide, show (22#5 == 1#5) = false by decide,
            show (23#5 == 0#5) = false by decide, show (23#5 == 1#5) = false by decide,
            show (28#5 == 0#5) = false by decide, show (28#5 == 1#5) = false by decide,
            Bool.false_eq_true, ↓reduceIte] <;>
          exact h4_regs _ (by simp))
      (fun j hj => by
        rw [← hinv.slotFdsMem j hj]; refine read64_eq_of_read8 fun k hk => ?_
        rw [llmBssAddr_add,
            hEnd_unch_resp _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
        exact hUnchF _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
          (fun o ho => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)))
      hSz' (fun other hOther => by
        by_cases heq : other = kvSlot.toNat
        · subst heq
          have hSetEq : (σ.setSlot kvSlot.toNat slot').slots[kvSlot.toNat]'(hSz'.symm ▸ hOther) = slot' := by
            unfold LlmServerState.setSlot
            have hlt : kvSlot.toNat < σ.slots.size := hinv.slotsSize.symm ▸ hOther; simp [hlt]
          rw [hSetEq]
          refine llmSlotMatchesMem_of_eq hMatchF
            (fun k hk => hEnd_unch_resp _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)))
            (fun o ho => hEnd_unch_resp _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)))
        · have hSetNe : (σ.setSlot kvSlot.toNat slot').slots[other]'(hSz'.symm ▸ hOther) =
              σ.slots[other]'(hinv.slotsSize.symm ▸ hOther) := by
            unfold LlmServerState.setSlot
            have hlt : kvSlot.toNat < σ.slots.size := hinv.slotsSize.symm ▸ hSlotLt
            simp only [hlt, ↓reduceDIte]
            exact Array.getElem_set_ne hlt (hinv.slotsSize.symm ▸ hOther) (Ne.symm heq)
          rw [hSetNe]
          have hOFit := llmBss_kvSlot_fit P.L hOther
          refine llmSlotMatchesMem_of_eq (hinv.slotsMatch other hOther)
            (fun k hk => by
              rw [hEnd_unch_resp _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
              exact hUnchF _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
                (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
                (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
                (fun o ho => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)))
            (fun o ho => by
              rw [hEnd_unch_resp _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
              exact hUnchF _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
                (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
                (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
                (fun o' ho' => llmBss_kvSlot_ne_other P.L hOther hSlotLt heq ho ho')))
  have hEnd_shm : shmUnchanged s sEnd :=
    llmShmUnchanged_of_readBytes hinv hEnd_inv fun off hoff => by
      rw [hEnd_unch_resp _ (fun b hb => (llmBss_addr_ne_shm hshm (by omega) hoff).symm)]
      exact hUnchF _
        (fun b hb => (llmBss_addr_ne_shm hshm (by omega) hoff).symm)
        (fun b hb => (llmBss_addr_ne_shm hshm (by omega) hoff).symm)
        (fun o ho1 ho2 => (llmBss_addr_ne_shm hshm (by omega) hoff).symm)
        (fun o ho => (llmBss_addr_ne_shm hshm (by omega) hoff).symm)
  exact hcont sEnd (by rw [hsEnd]; rfl) hEnd_inv
    (by rw [hsEnd]; simp [readReg64_writeReg64_gpr]; rfl)
    (by rw [hsEnd]; simp [readReg64_writeReg64_gpr])
    hEnd_respBytes hEnd_shm (by rw [hsEnd]; exact h4_os.trans hFos) (by rw [hsEnd]; exact h4_dev.trans hFdev)
    hFex hFop hFld hFcl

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
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hReqGe := P.L.bssBounds.reqBuf_ge_prefill
  have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hSlotFit := llmBss_kvSlot_fit P.L hSlotLt
  have hZext : kvSlot.toBitVec.zeroExtend 64 = BitVec.ofNat 64 kvSlot.toNat := by
    apply BitVec.eq_of_toNat_eq
    have hlt : kvSlot.toNat < 2 ^ 32 := kvSlot.toBitVec.isLt
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : kvSlot.toNat < 2 ^ 64)]
  have hSlotShl3 : (BitVec.ofNat 64 kvSlot.toNat) <<< 3 = BitVec.ofNat 64 (8 * kvSlot.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have hlt : kvSlot.toNat < 2 ^ 32 := kvSlot.toBitVec.isLt
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
        show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hNmem := llmMemOk_of_frame hinv.memOk hfN
  have hNcode := hNmem.codeLoaded
  have hCfg6_N := llmCfg_bss_at hNmem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg37_N := llmCfg_bss_at hNmem 37 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg38_N := llmCfg_at hNmem 38 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hN_reqSlot : sN.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) = kvSlot.toBitVec := by
    rw [← hReqSlot]; refine read32_eq_of_read8 fun k hk => ?_; rw [llmBssAddr_add]
    exact hUnchN _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun o ho => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
  have hStrideMod8 : P.L.bundle.bss.kvSlotStride % 8 = 0 := by
    rw [P.L.bssBounds.kvSlotStride_eq, P.hBssFields.2.1]
    have h64 := llmSurfSpan_mod64 spec.numKVHeads (spec.ctxLen - 1) spec.headDim
    have h8 : llmSurfSpan spec.numKVHeads (spec.ctxLen - 1) spec.headDim % 8 = 0 := by omega
    rw [Nat.mul_mod, h8]; simp
  refine ls_ldr64 247 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
    (llmBssAddr P.L P.L.bundle.bss.reqBufOff) hNr hNpc hNcode
    (by rw [hNregs 19#5 (Or.inl rfl), hinv.x19_eq]) hCfg6_N.1 hCfg6_N.2.1 ?_
  refine ls_ldr32 248 (.gpr 24#5) .x9 0x10#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) kvSlot.toBitVec
    (by simp [hNr]) rfl hNcode (by simp [readReg64_writeReg64_gpr, llmBssAddr_add])
    (llmBss_canRead hNmem (by omega)) hN_reqSlot ?_
  refine ls_movReg 249 .x0 (.gpr 24#5) (BitVec.ofNat 64 kvSlot.toNat) (by simp [hNr]) rfl hNcode
    (by simp [readReg64_writeReg64_gpr, hZext]) ?_
  refine ls_bl 250 748 0x7c8#64 (by simp [hNr]) rfl hNcode ?_
  apply srv_with_state; intro sNb hsNb
  have hNb_mem : sNb.cpu.mem = sN.cpu.mem := by rw [hsNb]; rfl
  have hNb_os : sNb.cpu.os = sN.cpu.os := by rw [hsNb]; rfl
  have hNb_dev : sNb.dev = sN.dev := by rw [hsNb]
  refine fn_zero_kv_slot_spec (cfgPtr := BitVec.ofNat 64 LLM_CFG_VADDR)
    (kvBaseAddr := llmBssAddr P.L P.L.bundle.bss.kvBaseOff) (retPc := pcAt 251)
    (kvSlot := kvSlot.toNat) (kvSlotStride := P.L.bundle.bss.kvSlotStride)
    hStrideMod8 (by omega) (by omega) (by rw [hsNb]; simp [hNr]) (by rw [hsNb]; rfl) (hNb_mem ▸ hNcode)
    (by rw [hsNb]; simp [readReg64_writeReg64_gpr])
    (by rw [hsNb]; simp [readReg64_writeReg64_gpr, hNregs 19#5 (Or.inl rfl), hinv.x19_eq])
    (by rw [hsNb]; simp [readReg64_writeReg64_gpr])
    (hNb_mem ▸ hCfg38_N) (hNb_mem ▸ hCfg37_N)
    (by rw [hNb_mem, llmBssAddr_add]; exact llmBss_canWrite hNmem (by omega)) ?_
  intro sZ hZr hZpc hfZ' hZeroZ hOutZ' hZos' hZdev' hZreg
  have hfZ : MemFramePreserved sN.cpu.mem sZ.cpu.mem := hNb_mem ▸ hfZ'
  have hOutZ : ∀ a, (∀ j < P.L.bundle.bss.kvSlotStride,
      a ≠ llmBssAddr P.L P.L.bundle.bss.kvBaseOff + BitVec.ofNat 64 (kvSlot.toNat * P.L.bundle.bss.kvSlotStride) + BitVec.ofNat 64 j) →
      sZ.cpu.mem.read8 a = sN.cpu.mem.read8 a := fun a ha => (hOutZ' a ha).trans (by rw [hNb_mem])
  have hZos : sZ.cpu.os = sN.cpu.os := hZos'.trans hNb_os
  have hZdev : sZ.dev = sN.dev := hZdev'.trans hNb_dev
  have hZmem := llmMemOk_of_frame hNmem hfZ
  have hZcode := hZmem.codeLoaded
  have hCfg9_Z := llmCfg_bss_at hZmem 9 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hZ_x24 : sZ.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 kvSlot.toNat := by
    rw [hZreg 24#5 (by decide) (by decide), hsNb]; simp [readReg64_writeReg64_gpr, hZext]
  have hZ_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      sZ.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr => by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · rw [hZreg _ (by decide) (by decide), hsNb]; simp [readReg64_writeReg64_gpr]; exact hNregs _ (by simp)
  refine ls_ldr64 251 .x10 (.gpr 19#5) 0x48#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x48#64)
    (llmBssAddr P.L P.L.bundle.bss.slotPosOff) hZr hZpc hZcode
    (by rw [hZ_regs 19#5 (Or.inl rfl), hinv.x19_eq]) hCfg9_Z.1 hCfg9_Z.2.1 ?_
  refine ls_addRegLsl 252 .x10 .x10 (.gpr 24#5) 3 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat))
    (by simp [hZr]) rfl hZcode (by simp [readReg64_writeReg64_gpr, hZ_x24, hSlotShl3, llmBssAddr_add]) ?_
  have hcwPos : sZ.cpu.mem.canWrite (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat)) 8 = true :=
    llmBss_canWrite hZmem (by omega)
  refine ls_str64 253 .xzr .x10 0#64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat)) 0#64
    (by simp [hZr]) rfl hZcode (by simp [readReg64_writeReg64_gpr]) rfl hcwPos ?_
  have hfwP := memFramePreserved_write64 0#64 hcwPos
  refine ls_movn 254 .x12 0#16 0 0xffffffffffffffff#64 (by simp [hZr]) rfl (hfwP.codeLoaded hZcode) ?_
  refine ls_b 255 264 0x24#64 (by simp [hZr]) rfl (hfwP.codeLoaded hZcode) ?_
  apply srv_with_state; intro sP hsP
  have hP_mem : sP.cpu.mem = sZ.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat)) 0#64 := by
    rw [hsP]; rfl
  have hP_match : LlmSlotMatchesMem P.L sP.cpu.mem kvSlot.toNat
      { initLlmKvSlotState spec with lastTopK := origLastTopK } := by
    have hInit := llmSlotMatchesMem_init P (m := sP.cpu.mem) hSlotLt
      (by rw [hP_mem, read64_write64_self])
      (fun off hoff => by
        rw [hP_mem, read8_write64_ne _ _ (fun j hj => by rw [llmBssAddr_add]; exact (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm)]
        have hz := hZeroZ off hoff
        simpa [llmBssAddr_add] using hz)
    exact { clean := hInit.clean, kSize := hInit.kSize, vSize := hInit.vSize,
            posLe := hInit.posLe, posEq := hInit.posEq, kDims := hInit.kDims,
            vDims := hInit.vDims, kMem := hInit.kMem, vMem := hInit.vMem }
  exact prefill_send_ok_264 hSlotLt hinv hReqId
    (by rw [hsP]; simp [hZr]) (by rw [hsP]; rfl)
    ((hfN.trans hfZ).trans (hP_mem ▸ hfwP)) hP_match
    (fun a haLA haPos haScr haKv => by
      rw [hP_mem, read8_write64_ne _ _ (fun j hj => by rw [llmBssAddr_add]; exact haPos j hj),
          hOutZ a (fun j hj => by rw [llmBssAddr_add, llmBssAddr_add]; exact haKv j hj)]
      exact hUnchN a haLA haScr haKv)
    (by rw [hsP]; exact hZos.trans hNos) (by rw [hsP]; exact hZdev.trans hNdev)
    hNex hNop hNld hNcl
    (fun r hr => by
      rw [hsP]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp [readReg64_writeReg64_gpr]; exact hZ_regs _ (by simp))
    (by rw [hsP]; simp [readReg64_writeReg64_gpr, hZ_x24])
    (by rw [hsP]; simp [readReg64_writeReg64_gpr]; rfl) hcont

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
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hCtxLt32 := specValid_ctxLt P.specValid
  have hPosPoisonV : POS_POISONED.toNat = 2 ^ 32 - 1 := rfl
  have hReqGe := P.L.bssBounds.reqBuf_ge_prefill
  have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hSlotFit := llmBss_kvSlot_fit P.L hSlotLt
  have hZext : ∀ x : UInt32, x.toBitVec.zeroExtend 64 = BitVec.ofNat 64 x.toNat := fun x => by
    apply BitVec.eq_of_toNat_eq
    have hlt : x.toNat < 2 ^ 32 := x.toBitVec.isLt
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]
  have hCntZE : (BitVec.ofNat 32 count).zeroExtend 64 = BitVec.ofNat 64 count := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : count < 2 ^ 32), Nat.mod_eq_of_lt (by omega : count < 2 ^ 64)]
  have hSlotShl3 : (BitVec.ofNat 64 kvSlot.toNat) <<< 3 = BitVec.ofNat 64 (8 * kvSlot.toNat) := by
    apply BitVec.eq_of_toNat_eq
    have hlt : kvSlot.toNat < 2 ^ 32 := kvSlot.toBitVec.isLt
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
        show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  have hKmem := llmMemOk_of_frame hinv.memOk hfK
  have hKcode := hKmem.codeLoaded
  have hCfg6_K := llmCfg_bss_at hKmem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg9_K := llmCfg_bss_at hKmem 9 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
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
  refine ls_ldr64 261 .x10 (.gpr 19#5) 0x48#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x48#64)
    (llmBssAddr P.L P.L.bundle.bss.slotPosOff) (by simp [hKr]) rfl hKcode
    (by simp [readReg64_writeReg64_gpr, hKregs 19#5 (Or.inl rfl), hinv.x19_eq]) hCfg9_K.1 hCfg9_K.2.1 ?_
  refine ls_addRegLsl 262 .x10 .x10 (.gpr 24#5) 3 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat))
    (by simp [hKr]) rfl hKcode (by simp [readReg64_writeReg64_gpr, hZext, hSlotShl3, llmBssAddr_add]) ?_
  have hcwPos : sK.cpu.mem.canWrite (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat)) 8 = true :=
    llmBss_canWrite hKmem (by omega)
  refine ls_str64 263 .x12 .x10 0#64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat))
    (BitVec.ofNat 64 (pos.toNat + count))
    (by simp [hKr]) rfl hKcode (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr]) hcwPos ?_
  have hfwP := memFramePreserved_write64 (BitVec.ofNat 64 (pos.toNat + count)) hcwPos
  apply srv_with_state; intro sP hsP
  have hP_mem : sP.cpu.mem = sK.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * kvSlot.toNat))
      (BitVec.ofNat 64 (pos.toNat + count)) := by rw [hsP]; rfl
  let slot' : LlmKvSlotState := { pos := pos.toNat + count, kCache := kFin, vCache := vFin, lastTopK := origLastTopK }
  have hP_match : LlmSlotMatchesMem P.L sP.cpu.mem kvSlot.toNat slot' := {
    clean := ⟨hkSzF, hvSzF, fun l hl => (hKvF l (hkSzF ▸ hl)).2.2.1, fun l hl => (hKvF l (hvSzF ▸ hl)).2.2.2.1⟩
    kSize := hkSzF
    vSize := hvSzF
    posLe := hPosFit
    posEq := by rw [hP_mem, read64_write64_self]
    kDims := fun l hl => (hKvF l hl).1
    vDims := fun l hl => (hKvF l hl).2.1
    kMem := fun l hl => by
      rw [← (hKvF l hl).2.2.2.2.1]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
      intro k hk1 _; have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
      rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, hP_mem, llmBssAddr_add]
      have hIn := P.L.bssBounds.kvLayerSurface_in_slot kvSlot.toNat l hl false
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at hIn
      exact read8_write64_ne _ _ fun j hj => by rw [llmBssAddr_add]; exact (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm
    vMem := fun l hl => by
      rw [← (hKvF l hl).2.2.2.2.2]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
      intro k hk1 _; have hk : k < P.L.bundle.bss.kvPersistBytes := by rw [readBytes_len] at hk1; exact hk1
      rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk, hP_mem, llmBssAddr_add]
      have hIn := P.L.bssBounds.kvLayerSurface_in_slot kvSlot.toNat l hl true
      simp only [↓reduceIte] at hIn
      exact read8_write64_ne _ _ fun j hj => by rw [llmBssAddr_add]; exact (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm
  }
  exact prefill_send_ok_264 hSlotLt hinv hReqId
    (by rw [hsP]; simp [hKr]) (by rw [hsP]; rfl) (hfK.trans (hP_mem ▸ hfwP)) hP_match
    (fun a haLA haPos haScr haKv => by
      rw [hP_mem, read8_write64_ne _ _ (fun j hj => by rw [llmBssAddr_add]; exact haPos j hj)]
      exact hUnchK a haLA haScr haKv)
    (by rw [hsP]; exact hKos) (by rw [hsP]; exact hKdev)
    hKex hKop hKld hKcl
    (fun r hr => by
      rw [hsP]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp [readReg64_writeReg64_gpr]; exact hKregs _ (by simp))
    (by rw [hsP]; simp [readReg64_writeReg64_gpr, hZext])
    (by rw [hsP]; simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr,
          show (12#5 == 31#5) = false by decide, show (12#5 == 10#5) = false by decide,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        rw [show (pos.toNat + count).toUInt32.toBitVec = BitVec.ofNat 32 (pos.toNat + count) from rfl]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : pos.toNat + count < 2 ^ 64)]) hcont

end Vane.Proofs.Elf.LlmPrefill
