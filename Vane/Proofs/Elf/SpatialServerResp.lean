module

public import Vane.Proofs.Elf.SpatialServerInv
import all Vane.Proofs.Elf.SpatialServerDecode
import all Vane.Proofs.Elf.SpatialServerLayout
import all Vane.Proofs.Elf.Decode
import all Vane.Proofs.Elf.Plan
import Vane.Proofs.Elf.SpatialServerIo
import Vane.Proofs.Elf.SpatialServerPayloadIo
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.ServerResp
import Vane.Proofs.Elf.ServerStartupShutdown

public section

/-!
# Spatial-Tile `VaneServer` Packet Readers & Response Writers (`Vane.Proofs.Elf.SpatialServerResp`)

Proves `sp_send_resp_20_run` (`219 → 56`), `sp_build_err_and_send_run` (`212 → 56`),
`sp_build_slot_done_and_send_run` (`198 → 56`), `sp_read_hdr_from_56` (`56 → 78`),
and `sp_read_payload_from_78` (`78 → 97`).
-/

namespace Vane.Proofs.Elf.SpatialServerResp

open AsmCore
open Arm64
open Vane.Elf
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Decode
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.ServerResp
open Vane.Proofs.Elf.ServerStartupShutdown
open Vane.Proofs.Elf.SpatialServerDecode
open Vane.Proofs.Elf.SpatialServerLayout
open Vane.Proofs.Elf.SpatialServerLoader
open Vane.Proofs.Elf.SpatialServerInv
open Vane.Proofs.Elf.SpatialServerIo
open Vane.Proofs.Elf.SpatialServerPayloadIo

-- ============================================================================
-- 3. Packet Readers (`56 → 78`, `78 → 97`) & Response Writers (`219`, `212`, `198`)
-- ============================================================================

private theorem read8_write8_eq (m : Arm64.Memory) (a : BitVec 64) (v : BitVec 8) :
    (m.write8 a v).read8 a = v := by unfold Mem.read8 Mem.write8; simp
private theorem read8_write8_ne (m : Arm64.Memory) (a b : BitVec 64) (v : BitVec 8) (h : b ≠ a) :
    (m.write8 a v).read8 b = m.read8 b := by unfold Mem.read8 Mem.write8; simp [h]

private theorem extractLsb_eq_u32 (v : UInt32) (k : Nat) :
    v.toBitVec.extractLsb' (8 * k) 8 = BitVec.ofNat 8 ((v.toNat >>> (8 * k)) &&& 0xff) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hmask : (0xff : Nat).testBit i = true := by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, Nat.testBit_and, Nat.testBit_shiftRight, hmask, Bool.and_true]
  simp only [hi, decide_true, Bool.true_and]; rfl

private theorem extractLsb_eq_u64 (v : UInt64) (k : Nat) :
    v.toBitVec.extractLsb' (8 * k) 8 = BitVec.ofNat 8 ((v.toNat >>> (8 * k)) &&& 0xff) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hmask : (0xff : Nat).testBit i = true := by match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_ofNat, Nat.testBit_and, Nat.testBit_shiftRight, hmask, Bool.and_true]
  simp only [hi, decide_true, Bool.true_and]; rfl

private theorem sp_write32_readBytes4 (m : Arm64.Memory) (base : BitVec 64) (v : UInt32) :
    (m.write32 base v.toBitVec).readBytes base 4 = encodeU32LE v := by
  apply List.ext_getElem (by rw [readBytes_len, encodeU32LE_len])
  intro k hk1 _; have hk : k < 4 := by rw [readBytes_len] at hk1; exact hk1
  rw [readBytes_getElem _ base 4 k hk]
  have hne : ∀ i j : Nat, i < 4 → j < 4 → i ≠ j → base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j :=
    fun i j hi hj h => bv64_add_ofNat_ne (by omega) (by omega) h
  unfold Mem.write32 encodeU32LE
  match k with
  | 0 => rw [read8_write8_ne _ _ _ _ (hne 0 3 (by omega) (by omega) (by omega)), read8_write8_ne _ _ _ _ (hne 0 2 (by omega) (by omega) (by omega)), read8_write8_ne _ _ _ _ (hne 0 1 (by omega) (by omega) (by omega)), read8_write8_eq]; simpa using extractLsb_eq_u32 v 0
  | 1 => rw [read8_write8_ne _ _ _ _ (hne 1 3 (by omega) (by omega) (by omega)), read8_write8_ne _ _ _ _ (hne 1 2 (by omega) (by omega) (by omega)), read8_write8_eq]; simpa using extractLsb_eq_u32 v 1
  | 2 => rw [read8_write8_ne _ _ _ _ (hne 2 3 (by omega) (by omega) (by omega)), read8_write8_eq]; simpa using extractLsb_eq_u32 v 2
  | 3 => rw [read8_write8_eq]; simpa using extractLsb_eq_u32 v 3
  | _ + 4 => omega

private theorem sp_write64_readBytes8 (m : Arm64.Memory) (base : BitVec 64) (v : UInt64) :
    (m.write64 base v.toBitVec).readBytes base 8 = encodeU64LE v := by
  apply List.ext_getElem (by rw [readBytes_len, encodeU64LE_len])
  intro k hk1 _; have hk : k < 8 := by rw [readBytes_len] at hk1; exact hk1
  rw [readBytes_getElem _ base 8 k hk, read8_write64_at _ _ _ hk, extractLsb_eq_u64 v k]
  unfold encodeU64LE; match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega

private theorem sp_write_resp20_readBytes (m : Arm64.Memory) (base : BitVec 64)
    (tag payload : UInt32) (reqId : UInt64) :
    let m1 := m.write32 base tag.toBitVec
    let m2 := m1.write32 (base + 4#64) 0#32
    let m3 := m2.write64 (base + 8#64) reqId.toBitVec
    let m4 := m3.write32 (base + 16#64) payload.toBitVec
    m4.readBytes base 20 = encodePacketHeader { tag := tag, flags := 0, reqId := reqId } ++ encodeU32LE payload := by
  intro m1 m2 m3 m4
  have ha8 : base + 4#64 + 4#64 = base + 8#64 := by rw [BitVec.add_assoc]; rfl
  have ha16 : base + 8#64 + 8#64 = base + 16#64 := by rw [BitVec.add_assoc]; rfl
  have hSplit : m4.readBytes base 20 =
      m4.readBytes base 4 ++ m4.readBytes (base + 4#64) 4 ++ m4.readBytes (base + 8#64) 8 ++ m4.readBytes (base + 16#64) 4 := by
    rw [show (20 : Nat) = 4 + 16 by decide, readBytes_append_split, show (16 : Nat) = 4 + 12 by decide, readBytes_append_split,
        show (12 : Nat) = 8 + 4 by decide, readBytes_append_split, show (BitVec.ofNat 64 4) = 4#64 from rfl,
        show (BitVec.ofNat 64 8) = 8#64 from rfl, ha8, ha16, List.append_assoc, List.append_assoc]
  have hne : ∀ i j : Nat, i < 20 → j < 20 → i ≠ j → base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j :=
    fun i j hi hj h => bv64_add_ofNat_ne (by omega) (by omega) h
  have h1 : m4.readBytes base 4 = encodeU32LE tag := by
    have heq : m4.readBytes base 4 = m1.readBytes base 4 := by
      apply readBytes_eq_of_read8; intro k hk
      rw [read8_write32_ne _ _ (fun j hj => by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_add_add_ofNat]; exact hne k (16 + j) (by omega) (by omega) (by omega)),
          read8_write64_ne _ _ (fun j hj => by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_add_ofNat]; exact hne k (8 + j) (by omega) (by omega) (by omega)),
          read8_write32_ne _ _ (fun j hj => by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_add_ofNat]; exact hne k (4 + j) (by omega) (by omega) (by omega))]
    rw [heq]; exact sp_write32_readBytes4 m base tag
  have h2 : m4.readBytes (base + 4#64) 4 = encodeU32LE 0 := by
    have heq : m4.readBytes (base + 4#64) 4 = m2.readBytes (base + 4#64) 4 := by
      apply readBytes_eq_of_read8; intro k hk
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_add_ofNat,
          read8_write32_ne _ _ (fun j hj => by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_add_add_ofNat]; exact hne (4 + k) (16 + j) (by omega) (by omega) (by omega)),
          read8_write64_ne _ _ (fun j hj => by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_add_ofNat]; exact hne (4 + k) (8 + j) (by omega) (by omega) (by omega))]
    rw [heq]; exact sp_write32_readBytes4 m1 (base + 4#64) 0
  have h3 : m4.readBytes (base + 8#64) 8 = encodeU64LE reqId := by
    have heq : m4.readBytes (base + 8#64) 8 = m3.readBytes (base + 8#64) 8 := by
      apply readBytes_eq_of_read8; intro k hk
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_add_ofNat,
          read8_write32_ne _ _ (fun j hj => by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_add_add_ofNat]; exact hne (8 + k) (16 + j) (by omega) (by omega) (by omega))]
    rw [heq]; exact sp_write64_readBytes8 m2 (base + 8#64) reqId
  have h4 : m4.readBytes (base + 16#64) 4 = encodeU32LE payload := sp_write32_readBytes4 m3 (base + 16#64) payload
  rw [hSplit, h1, h2, h3, h4]; simp [encodePacketHeader, List.append_assoc]

private theorem spExecInv_writeResp32 {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {s : VaneState} {shmBase : BitVec 64} {off : Nat}
    (hInv : SpatialExecInv P ctx s P.L.numSlots shmBase) (hoff : off + 4 ≤ 64) (v : BitVec 32) :
    let m' := s.cpu.mem.write32 (spBssAddr P.L (P.L.reqBufBssOff + off)) v
    SpatialMemOk P ctx m' ∧ SpatialShmMappedOk P m' shmBase P.L.shmLayout.totalSize ∧
    (∀ k < P.L.numSlots, m'.read64 (spBssAddr P.L (P.L.slotFdsBssOff + 8 * k)) = BitVec.ofNat 64 (4 + k)) ∧
    (∀ bOff < P.L.seg1MemSz, (bOff < P.L.reqBufBssOff + off ∨ P.L.reqBufBssOff + off + 4 ≤ bOff) →
      m'.read8 (spBssAddr P.L bOff) = s.cpu.mem.read8 (spBssAddr P.L bOff)) ∧
    (∀ k < P.L.shmLayout.totalSize, m'.read8 (shmBase + BitVec.ofNat 64 k) = s.cpu.mem.read8 (shmBase + BitVec.ofNat 64 k)) := by
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hw : s.cpu.mem.canWrite (spBssAddr P.L (P.L.reqBufBssOff + off)) 4 = true := hInv.memOk.canWrite_bss (by omega)
  refine ⟨hInv.memOk.write32 v hw, hInv.shmMapped.write32 v, ?_, ?_, ?_⟩
  · intro k hk; rw [← hInv.slotFdsMem k hk]; apply read64_eq_of_read8; intro b hb
    rw [spBssAddr_add]; exact read8_write32_ne _ _ fun j hj => by rw [spBssAddr_add]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)
  · intro bOff hb hout; exact read8_write32_ne _ _ fun j hj => by rw [spBssAddr_add]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)
  · intro k hk; exact read8_write32_ne _ _ fun j hj => by rw [spBssAddr_add]; exact sp_shm_bss_addr_ne hInv.shmMapped hk (by omega)

private theorem spExecInv_writeResp64 {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {s : VaneState} {shmBase : BitVec 64} {off : Nat}
    (hInv : SpatialExecInv P ctx s P.L.numSlots shmBase) (hoff : off + 8 ≤ 64) (v : BitVec 64) :
    let m' := s.cpu.mem.write64 (spBssAddr P.L (P.L.reqBufBssOff + off)) v
    SpatialMemOk P ctx m' ∧ SpatialShmMappedOk P m' shmBase P.L.shmLayout.totalSize ∧
    (∀ k < P.L.numSlots, m'.read64 (spBssAddr P.L (P.L.slotFdsBssOff + 8 * k)) = BitVec.ofNat 64 (4 + k)) ∧
    (∀ bOff < P.L.seg1MemSz, (bOff < P.L.reqBufBssOff + off ∨ P.L.reqBufBssOff + off + 8 ≤ bOff) →
      m'.read8 (spBssAddr P.L bOff) = s.cpu.mem.read8 (spBssAddr P.L bOff)) ∧
    (∀ k < P.L.shmLayout.totalSize, m'.read8 (shmBase + BitVec.ofNat 64 k) = s.cpu.mem.read8 (shmBase + BitVec.ofNat 64 k)) := by
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hw : s.cpu.mem.canWrite (spBssAddr P.L (P.L.reqBufBssOff + off)) 8 = true := hInv.memOk.canWrite_bss (by omega)
  refine ⟨hInv.memOk.write64 v hw, hInv.shmMapped.write64 v, ?_, ?_, ?_⟩
  · intro k hk; rw [← hInv.slotFdsMem k hk]; apply read64_eq_of_read8; intro b hb
    rw [spBssAddr_add]; exact read8_write64_ne _ _ fun j hj => by rw [spBssAddr_add]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)
  · intro bOff hb hout; exact read8_write64_ne _ _ fun j hj => by rw [spBssAddr_add]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)
  · intro k hk; exact read8_write64_ne _ _ fun j hj => by rw [spBssAddr_add]; exact sp_shm_bss_addr_ne hInv.shmMapped hk (by omega)

theorem sp_send_resp_20_run {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {s : VaneState} {tr : List VaneEffect} {respBytes : List (BitVec 8)}
    (hInv : SpatialExecInv P ctx s P.L.numSlots shmBase)
    (hPc : s.cpu.pc = pcAt 219)
    (hx15 : s.cpu.readReg64 .x15 = spBssAddr P.L P.L.reqBufBssOff)
    (hResp : s.cpu.mem.readBytes (spBssAddr P.L (P.L.reqBufBssOff + 32)) 20 = respBytes)
    (hcont : ∀ s',
      SpatialExecInv P ctx s' P.L.numSlots shmBase →
      s'.cpu.pc = pcAt 56 → s'.cpu.mem = s.cpu.mem → s'.cpu.os.fs = s.cpu.os.fs → s'.dev.ane = s.dev.ane →
      (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = respBytes ∧ stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  refine sp_addImm 219 .x9 .x15 32#12 false (spBssAddr P.L (P.L.reqBufBssOff + 32))
    hInv.running hPc hInv.memOk.codeLoaded (by simp [hx15]; exact spBssAddr_add P.L P.L.reqBufBssOff 32) ?_
  refine sp_movz 220 .x10 20#16 0 20#64 hInv.running rfl hInv.memOk.codeLoaded ?_
  refine sp_movn 221 .x14 3#16 0 (-EINTR) hInv.running rfl hInv.memOk.codeLoaded (hv := neg_eintr_eq_movn3.symm) ?_
  apply srv_with_state; intro sW hsW
  have hW_inv : SpatialExecInv P ctx sW P.L.numSlots shmBase :=
    spatialExecInv_of_unchanged hInv (by rw [hsW]; exact hInv.running) (by rw [hsW]; rfl) (by rw [hsW]; rfl)
      (by rw [hsW]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsW, readReg64_writeReg64_gpr])
  refine sp_write_resp_loop_run (sW.dev.eintrBudget + 20) (written := 0) (rem := 20) (tail := respBytes)
    (Nat.le_refl _) (by omega) (by rw [hsW]; simpa using hResp) hW_inv
    (by rw [hsW]; rfl) (by rw [hsW]; simp [readReg64_writeReg64_gpr])
    (by rw [hsW]; simp [readReg64_writeReg64_gpr]) (by rw [hsW]; simp [readReg64_writeReg64_gpr]) ?_
  intro s' hInv' hPc' hMem' hFs' hAne' ⟨ev, hTr', hOut', hErr'⟩
  exact hcont s' hInv' hPc' (hMem'.trans (by rw [hsW]; rfl)) (hFs'.trans (by rw [hsW]; rfl))
    (hAne'.trans (by rw [hsW])) ⟨ev, by rw [hTr', hsW]; rfl, hOut', hErr'⟩

theorem sp_build_err_and_send_run {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {s : VaneState} {tr : List VaneEffect} {reqId : UInt64} {errCode : UInt32}
    (hInv : SpatialExecInv P ctx s P.L.numSlots shmBase)
    (hPc : s.cpu.pc = pcAt 212)
    (hx11 : s.cpu.readReg64 .x11 = errCode.toBitVec.zeroExtend 64)
    (hReqId : s.cpu.mem.read64 (spBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec)
    (hcont : ∀ s',
      SpatialExecInv P ctx s' P.L.numSlots shmBase →
      s'.cpu.pc = pcAt 56 → s'.cpu.os.fs = s.cpu.os.fs → s'.dev.ane = s.dev.ane → shmUnchanged s s' →
      (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧
        stdoutBytesOfTrace ev = encodeErrResponse reqId errCode ∧ stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hB := spBss_bounds P; have hcfg15 := spCfg_read64_at hInv.memOk 15 (P.L.seg1Vaddr + P.L.reqBufBssOff)
  refine sp_ldr64 212 .x15 .x19 0x78#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 15)) (spBssAddr P.L P.L.reqBufBssOff)
    hInv.running hPc hInv.memOk.codeLoaded (by rw [hInv.x19_eq]; unfold CFG_VADDR; decide) hcfg15.2 hcfg15.1 ?_
  refine sp_movz 213 .x10 0xff#16 0 0xff#64 hInv.running rfl hInv.memOk.codeLoaded ?_
  have hw32 : s.cpu.mem.canWrite (spBssAddr P.L (P.L.reqBufBssOff + 32)) 4 = true := hInv.memOk.canWrite_bss (by omega)
  let m1 := s.cpu.mem.write32 (spBssAddr P.L (P.L.reqBufBssOff + 32)) TAG_ERR.toBitVec
  rcases spExecInv_writeResp32 hInv (off := 32) (by omega) TAG_ERR.toBitVec with ⟨hMem1, hShm1, hFds1, hBss1, hShmRd1⟩
  refine sp_str32 214 .x10 .x15 0x20#64 (spBssAddr P.L (P.L.reqBufBssOff + 32)) TAG_ERR.toBitVec
    hInv.running rfl hInv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr]; exact spBssAddr_add P.L P.L.reqBufBssOff 32)
    (by simp [readReg64_writeReg64_gpr]; rfl) hw32 ?_
  apply srv_with_state; intro s215 hs215
  have h215_mem : s215.cpu.mem = m1 := by rw [hs215]; rfl
  have h215_x15 : s215.cpu.readReg64 .x15 = spBssAddr P.L P.L.reqBufBssOff := by rw [hs215]; simp [readReg64_writeReg64_gpr]
  have h215_x11 : s215.cpu.readReg64 .x11 = errCode.toBitVec.zeroExtend 64 := by rw [hs215]; simp [readReg64_writeReg64_gpr, hx11]
  have hInv215 : SpatialExecInv P ctx s215 P.L.numSlots shmBase :=
    spatialExecInv_of_mem_change hInv (by rw [hs215]; exact hInv.running) (h215_mem ▸ hMem1) (h215_mem ▸ hShm1)
      (h215_mem ▸ hFds1) (by rw [hs215]; rfl) (by rw [hs215])
      (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs215, readReg64_writeReg64_gpr])
  have hw36 : s215.cpu.mem.canWrite (spBssAddr P.L (P.L.reqBufBssOff + 36)) 4 = true := hInv215.memOk.canWrite_bss (by omega)
  let m2 := s215.cpu.mem.write32 (spBssAddr P.L (P.L.reqBufBssOff + 36)) 0#32
  rcases spExecInv_writeResp32 hInv215 (off := 36) (by omega) 0#32 with ⟨hMem2, hShm2, hFds2, hBss2, hShmRd2⟩
  refine sp_str32 215 .xzr .x15 0x24#64 (spBssAddr P.L (P.L.reqBufBssOff + 36)) 0#32
    hInv215.running (by rw [hs215]; rfl) hInv215.memOk.codeLoaded (by rw [h215_x15]; exact spBssAddr_add P.L P.L.reqBufBssOff 36) rfl hw36 ?_
  have hReqId2 : m2.read64 (spBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec := by
    rw [← hReqId]; apply read64_eq_of_read8; intro b hb
    rw [spBssAddr_add, hBss2 _ (by omega) (Or.inl (by omega)), h215_mem, hBss1 _ (by omega) (Or.inl (by omega))]
  refine sp_ldr64 216 .x10 .x15 8#64 (spBssAddr P.L (P.L.reqBufBssOff + 8)) reqId.toBitVec
    hInv215.running rfl hMem2.codeLoaded (by simp [h215_x15]; exact spBssAddr_add P.L P.L.reqBufBssOff 8)
    (hMem2.canRead_bss (by omega)) hReqId2 ?_
  apply srv_with_state; intro s217 hs217
  have h217_mem : s217.cpu.mem = m2 := by rw [hs217]; rfl
  have hInv217 : SpatialExecInv P ctx s217 P.L.numSlots shmBase :=
    spatialExecInv_of_mem_change hInv215 (by rw [hs217]; exact hInv215.running) (h217_mem ▸ hMem2) (h217_mem ▸ hShm2)
      (h217_mem ▸ hFds2) (by rw [hs217]; rfl) (by rw [hs217])
      (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs217, readReg64_writeReg64_gpr])
  have hw40 : s217.cpu.mem.canWrite (spBssAddr P.L (P.L.reqBufBssOff + 40)) 8 = true := hInv217.memOk.canWrite_bss (by omega)
  let m3 := s217.cpu.mem.write64 (spBssAddr P.L (P.L.reqBufBssOff + 40)) reqId.toBitVec
  rcases spExecInv_writeResp64 hInv217 (off := 40) (by omega) reqId.toBitVec with ⟨hMem3, hShm3, hFds3, _, hShmRd3⟩
  refine sp_str64 217 .x10 .x15 0x28#64 (spBssAddr P.L (P.L.reqBufBssOff + 40)) reqId.toBitVec
    hInv217.running (by rw [hs217]; rfl) hInv217.memOk.codeLoaded
    (by rw [hs217]; simp [readReg64_writeReg64_gpr, h215_x15]; exact spBssAddr_add P.L P.L.reqBufBssOff 40)
    (by rw [hs217]; simp [readReg64_writeReg64_gpr]) hw40 ?_
  apply srv_with_state; intro s218 hs218
  have h218_mem : s218.cpu.mem = m3 := by rw [hs218]; rfl
  have hInv218 : SpatialExecInv P ctx s218 P.L.numSlots shmBase :=
    spatialExecInv_of_mem_change hInv217 (by rw [hs218]; exact hInv217.running) (h218_mem ▸ hMem3) (h218_mem ▸ hShm3)
      (h218_mem ▸ hFds3) (by rw [hs218]; rfl) (by rw [hs218]) (fun _ _ => by rw [hs218]; rfl)
  have hw48 : s218.cpu.mem.canWrite (spBssAddr P.L (P.L.reqBufBssOff + 48)) 4 = true := hInv218.memOk.canWrite_bss (by omega)
  let m4 := s218.cpu.mem.write32 (spBssAddr P.L (P.L.reqBufBssOff + 48)) errCode.toBitVec
  rcases spExecInv_writeResp32 hInv218 (off := 48) (by omega) errCode.toBitVec with ⟨hMem4, hShm4, hFds4, _, hShmRd4⟩
  refine sp_str32 218 .x11 .x15 0x30#64 (spBssAddr P.L (P.L.reqBufBssOff + 48)) errCode.toBitVec
    hInv218.running (by rw [hs218]; rfl) hInv218.memOk.codeLoaded
    (by rw [hs218, hs217]; simp [readReg64_writeReg64_gpr, h215_x15]; exact spBssAddr_add P.L P.L.reqBufBssOff 48)
    (by rw [hs218, hs217]; simp [readReg64_writeReg64_gpr, h215_x11]) hw48 ?_
  apply srv_with_state; intro s219 hs219
  have h219_mem : s219.cpu.mem = m4 := by rw [hs219]; rfl
  have h219_inv : SpatialExecInv P ctx s219 P.L.numSlots shmBase :=
    spatialExecInv_of_mem_change hInv218 (by rw [hs219]; exact hInv218.running) (h219_mem ▸ hMem4) (h219_mem ▸ hShm4)
      (h219_mem ▸ hFds4) (by rw [hs219]; rfl) (by rw [hs219]) (fun _ _ => by rw [hs219]; rfl)
  have h219_resp : s219.cpu.mem.readBytes (spBssAddr P.L (P.L.reqBufBssOff + 32)) 20 = encodeErrResponse reqId errCode := by
    rw [h219_mem]; simpa [m4, m3, m2, m1, h218_mem, h217_mem, h215_mem, spBssAddr_add, encodeErrResponse, encodeVaneResponse] using
      sp_write_resp20_readBytes s.cpu.mem (spBssAddr P.L (P.L.reqBufBssOff + 32)) TAG_ERR errCode reqId
  refine sp_send_resp_20_run h219_inv (by rw [hs219]; rfl)
    (by rw [hs219, hs218, hs217]; simp [readReg64_writeReg64_gpr, h215_x15]) h219_resp ?_
  intro s' hInv' hPc' hMem' hFs' hAne' ⟨ev, hTr', hOut', hErr'⟩
  have hShmUnch : shmUnchanged s s' :=
    sp_shmUnchanged_of_readBytes hInv hInv' fun k hk => by
      rw [hMem', h219_mem, hShmRd4 k hk, h218_mem, hShmRd3 k hk, h217_mem, hShmRd2 k hk, h215_mem, hShmRd1 k hk]
  exact hcont s' hInv' hPc' (hFs'.trans (by rw [hs219, hs218, hs217, hs215]; rfl))
    (hAne'.trans (by rw [hs219, hs218, hs217, hs215])) hShmUnch
    ⟨ev, by rw [hTr', hs219, hs218, hs217, hs215]; rfl, hOut', hErr'⟩

theorem sp_build_slot_done_and_send_run {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {s : VaneState} {tr : List VaneEffect} {reqId : UInt64} {shmSlotIdx : UInt32}
    (hInv : SpatialExecInv P ctx s P.L.numSlots shmBase)
    (hPc : s.cpu.pc = pcAt 198)
    (hx15 : s.cpu.readReg64 .x15 = spBssAddr P.L P.L.reqBufBssOff)
    (hx9 : s.cpu.readReg64 .x9 = shmSlotIdx.toBitVec.zeroExtend 64)
    (hReqId : s.cpu.mem.read64 (spBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec)
    (hcont : ∀ s',
      SpatialExecInv P ctx s' P.L.numSlots shmBase →
      s'.cpu.pc = pcAt 56 → s'.cpu.os.fs = s.cpu.os.fs → s'.dev.ane = s.dev.ane → shmUnchanged s s' →
      (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧
        stdoutBytesOfTrace ev = encodeVaneResponse (.slotDone reqId shmSlotIdx) ∧ stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hB := spBss_bounds P
  refine sp_movz 198 .x10 0x81#16 0 0x81#64 hInv.running hPc hInv.memOk.codeLoaded ?_
  have hw32 : s.cpu.mem.canWrite (spBssAddr P.L (P.L.reqBufBssOff + 32)) 4 = true := hInv.memOk.canWrite_bss (by omega)
  let m1 := s.cpu.mem.write32 (spBssAddr P.L (P.L.reqBufBssOff + 32)) TAG_SLOT_DONE.toBitVec
  rcases spExecInv_writeResp32 hInv (off := 32) (by omega) TAG_SLOT_DONE.toBitVec with ⟨hMem1, hShm1, hFds1, hBss1, hShmRd1⟩
  refine sp_str32 199 .x10 .x15 0x20#64 (spBssAddr P.L (P.L.reqBufBssOff + 32)) TAG_SLOT_DONE.toBitVec
    hInv.running rfl hInv.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr, hx15]; exact spBssAddr_add P.L P.L.reqBufBssOff 32)
    (by simp [readReg64_writeReg64_gpr]; rfl) hw32 ?_
  apply srv_with_state; intro s200 hs200
  have h200_mem : s200.cpu.mem = m1 := by rw [hs200]; rfl
  have h200_x15 : s200.cpu.readReg64 .x15 = spBssAddr P.L P.L.reqBufBssOff := by rw [hs200]; simp [readReg64_writeReg64_gpr, hx15]
  have h200_x9 : s200.cpu.readReg64 .x9 = shmSlotIdx.toBitVec.zeroExtend 64 := by rw [hs200]; simp [readReg64_writeReg64_gpr, hx9]
  have hInv200 : SpatialExecInv P ctx s200 P.L.numSlots shmBase :=
    spatialExecInv_of_mem_change hInv (by rw [hs200]; exact hInv.running) (h200_mem ▸ hMem1) (h200_mem ▸ hShm1)
      (h200_mem ▸ hFds1) (by rw [hs200]; rfl) (by rw [hs200])
      (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs200, readReg64_writeReg64_gpr])
  have hw36 : s200.cpu.mem.canWrite (spBssAddr P.L (P.L.reqBufBssOff + 36)) 4 = true := hInv200.memOk.canWrite_bss (by omega)
  let m2 := s200.cpu.mem.write32 (spBssAddr P.L (P.L.reqBufBssOff + 36)) 0#32
  rcases spExecInv_writeResp32 hInv200 (off := 36) (by omega) 0#32 with ⟨hMem2, hShm2, hFds2, hBss2, hShmRd2⟩
  refine sp_str32 200 .xzr .x15 0x24#64 (spBssAddr P.L (P.L.reqBufBssOff + 36)) 0#32
    hInv200.running (by rw [hs200]; rfl) hInv200.memOk.codeLoaded (by rw [h200_x15]; exact spBssAddr_add P.L P.L.reqBufBssOff 36) rfl hw36 ?_
  have hReqId2 : m2.read64 (spBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec := by
    rw [← hReqId]; apply read64_eq_of_read8; intro b hb
    rw [spBssAddr_add, hBss2 _ (by omega) (Or.inl (by omega)), h200_mem, hBss1 _ (by omega) (Or.inl (by omega))]
  refine sp_ldr64 201 .x10 .x15 8#64 (spBssAddr P.L (P.L.reqBufBssOff + 8)) reqId.toBitVec
    hInv200.running rfl hMem2.codeLoaded (by simp [h200_x15]; exact spBssAddr_add P.L P.L.reqBufBssOff 8)
    (hMem2.canRead_bss (by omega)) hReqId2 ?_
  apply srv_with_state; intro s202 hs202
  have h202_mem : s202.cpu.mem = m2 := by rw [hs202]; rfl
  have hInv202 : SpatialExecInv P ctx s202 P.L.numSlots shmBase :=
    spatialExecInv_of_mem_change hInv200 (by rw [hs202]; exact hInv200.running) (h202_mem ▸ hMem2) (h202_mem ▸ hShm2)
      (h202_mem ▸ hFds2) (by rw [hs202]; rfl) (by rw [hs202])
      (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs202, readReg64_writeReg64_gpr])
  have hw40 : s202.cpu.mem.canWrite (spBssAddr P.L (P.L.reqBufBssOff + 40)) 8 = true := hInv202.memOk.canWrite_bss (by omega)
  let m3 := s202.cpu.mem.write64 (spBssAddr P.L (P.L.reqBufBssOff + 40)) reqId.toBitVec
  rcases spExecInv_writeResp64 hInv202 (off := 40) (by omega) reqId.toBitVec with ⟨hMem3, hShm3, hFds3, _, hShmRd3⟩
  refine sp_str64 202 .x10 .x15 0x28#64 (spBssAddr P.L (P.L.reqBufBssOff + 40)) reqId.toBitVec
    hInv202.running (by rw [hs202]; rfl) hInv202.memOk.codeLoaded
    (by rw [hs202]; simp [readReg64_writeReg64_gpr, h200_x15]; exact spBssAddr_add P.L P.L.reqBufBssOff 40)
    (by rw [hs202]; simp [readReg64_writeReg64_gpr]) hw40 ?_
  apply srv_with_state; intro s203 hs203
  have h203_mem : s203.cpu.mem = m3 := by rw [hs203]; rfl
  have hInv203 : SpatialExecInv P ctx s203 P.L.numSlots shmBase :=
    spatialExecInv_of_mem_change hInv202 (by rw [hs203]; exact hInv202.running) (h203_mem ▸ hMem3) (h203_mem ▸ hShm3)
      (h203_mem ▸ hFds3) (by rw [hs203]; rfl) (by rw [hs203]) (fun _ _ => by rw [hs203]; rfl)
  have hw48 : s203.cpu.mem.canWrite (spBssAddr P.L (P.L.reqBufBssOff + 48)) 4 = true := hInv203.memOk.canWrite_bss (by omega)
  let m4 := s203.cpu.mem.write32 (spBssAddr P.L (P.L.reqBufBssOff + 48)) shmSlotIdx.toBitVec
  rcases spExecInv_writeResp32 hInv203 (off := 48) (by omega) shmSlotIdx.toBitVec with ⟨hMem4, hShm4, hFds4, _, hShmRd4⟩
  refine sp_str32 203 .x9 .x15 0x30#64 (spBssAddr P.L (P.L.reqBufBssOff + 48)) shmSlotIdx.toBitVec
    hInv203.running (by rw [hs203]; rfl) hInv203.memOk.codeLoaded
    (by rw [hs203, hs202]; simp [readReg64_writeReg64_gpr, h200_x15]; exact spBssAddr_add P.L P.L.reqBufBssOff 48)
    (by rw [hs203, hs202]; simp [readReg64_writeReg64_gpr, h200_x9]) hw48 ?_
  refine sp_b 204 219 0x3c#64 hInv203.running rfl hMem4.codeLoaded ?_
  apply srv_with_state; intro s219 hs219
  have h219_mem : s219.cpu.mem = m4 := by rw [hs219]; rfl
  have h219_inv : SpatialExecInv P ctx s219 P.L.numSlots shmBase :=
    spatialExecInv_of_mem_change hInv203 (by rw [hs219]; exact hInv203.running) (h219_mem ▸ hMem4) (h219_mem ▸ hShm4)
      (h219_mem ▸ hFds4) (by rw [hs219]; rfl) (by rw [hs219]) (fun _ _ => by rw [hs219]; rfl)
  have h219_resp : s219.cpu.mem.readBytes (spBssAddr P.L (P.L.reqBufBssOff + 32)) 20 =
      encodeVaneResponse (.slotDone reqId shmSlotIdx) := by
    rw [h219_mem]; simpa [m4, m3, m2, m1, h203_mem, h202_mem, h200_mem, spBssAddr_add, encodeVaneResponse] using
      sp_write_resp20_readBytes s.cpu.mem (spBssAddr P.L (P.L.reqBufBssOff + 32)) TAG_SLOT_DONE shmSlotIdx reqId
  refine sp_send_resp_20_run h219_inv (by rw [hs219]; rfl)
    (by rw [hs219, hs203, hs202]; simp [readReg64_writeReg64_gpr, h200_x15]) h219_resp ?_
  intro s' hInv' hPc' hMem' hFs' hAne' ⟨ev, hTr', hOut', hErr'⟩
  have hShmUnch : shmUnchanged s s' :=
    sp_shmUnchanged_of_readBytes hInv hInv' fun k hk => by
      rw [hMem', h219_mem, hShmRd4 k hk, h203_mem, hShmRd3 k hk, h202_mem, hShmRd2 k hk, h200_mem, hShmRd1 k hk]
  exact hcont s' hInv' hPc' (hFs'.trans (by rw [hs219, hs203, hs202, hs200]; rfl))
    (hAne'.trans (by rw [hs219, hs203, hs202, hs200])) hShmUnch
    ⟨ev, by rw [hTr', hs219, hs203, hs202, hs200]; rfl, hOut', hErr'⟩

private theorem sp_readBytes16_parts {m : Arm64.Memory} {base : BitVec 64} {hdr : VanePacketHeader}
    (hr : m.readBytes base 16 = encodePacketHeader hdr) :
    m.read32 base = hdr.tag.toBitVec ∧ m.read64 (base + 8#64) = hdr.reqId.toBitVec := by
  have ha8 : base + 4#64 + 4#64 = base + 8#64 := by rw [BitVec.add_assoc]; rfl
  have hsp : m.readBytes base 16 = (m.readBytes base 4 ++ m.readBytes (base + 4#64) 4) ++ m.readBytes (base + 8#64) 8 := by
    rw [show (16 : Nat) = 4 + 12 by decide, readBytes_append_split, show (12 : Nat) = 4 + 8 by decide, readBytes_append_split,
        show (BitVec.ofNat 64 4) = 4#64 from rfl, ha8, List.append_assoc]
  have htag4 : m.readBytes base 4 = encodeU32LE hdr.tag := by
    have h := congrArg (List.take 4) hr
    rw [hsp, List.append_assoc, List.take_append_of_le_length (by rw [readBytes_len]; omega),
        List.take_of_length_le (by rw [readBytes_len]; omega), encodePacketHeader, List.append_assoc,
        List.take_append_of_le_length (by rw [encodeU32LE_len]; omega),
        List.take_of_length_le (by rw [encodeU32LE_len]; omega)] at h
    exact h
  have hreq8 : m.readBytes (base + 8#64) 8 = encodeU64LE hdr.reqId := by
    have h := congrArg (List.drop 8) hr
    have h8 : (m.readBytes base 4 ++ m.readBytes (base + 4#64) 4).length = 8 := by simp [readBytes_len]
    have h8e : (encodeU32LE hdr.tag ++ encodeU32LE hdr.flags).length = 8 := by simp [encodeU32LE_len]
    rw [hsp, List.drop_append, h8, Nat.sub_self, List.drop_zero,
        show (m.readBytes base 4 ++ m.readBytes (base + 4#64) 4).drop 8 = [] by simp [List.drop_eq_nil_iff, h8],
        List.nil_append, encodePacketHeader, List.drop_append, h8e, Nat.sub_self, List.drop_zero,
        show (encodeU32LE hdr.tag ++ encodeU32LE hdr.flags).drop 8 = [] by simp [List.drop_eq_nil_iff, h8e],
        List.nil_append] at h
    exact h
  exact ⟨read32_of_encodeU32LE htag4, read64_of_encodeU64LE hreq8⟩

theorem sp_read_hdr_from_56 {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {s : VaneState} {tr : List VaneEffect} {hdr : VanePacketHeader} {rest : List (BitVec 8)}
    (hExec : SpatialExecInv P ctx s P.L.numSlots shmBase)
    (hPc : s.cpu.pc = pcAt 56)
    (hUnread : s.cpu.os.fs.unreadStdin = encodePacketHeader hdr ++ rest)
    (hcont : ∀ s78,
      SpatialExecInv P ctx s78 P.L.numSlots shmBase →
      s78.cpu.pc = pcAt 78 →
      s78.cpu.readReg64 .x15 = spBssAddr P.L P.L.reqBufBssOff →
      s78.cpu.mem.read32 (spBssAddr P.L P.L.reqBufBssOff) = hdr.tag.toBitVec →
      s78.cpu.mem.read64 (spBssAddr P.L (P.L.reqBufBssOff + 8)) = hdr.reqId.toBitVec →
      s78.cpu.os.fs.stdin.drop s78.cpu.os.fs.stdinPos = rest →
      s78.dev.ane = s.dev.ane → shmUnchanged s s78 →
      (∃ ev, s78.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace target done s78 tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hB := spBss_bounds P; have hcfg15 := spCfg_read64_at hExec.memOk 15 (P.L.seg1Vaddr + P.L.reqBufBssOff)
  have hDrop : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = encodePacketHeader hdr ++ rest := by
    rw [← unreadStdin_eq_drop hExec.stdinQueueNil]; exact hUnread
  refine sp_ldr64 56 .x15 .x19 0x78#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 15)) (spBssAddr P.L P.L.reqBufBssOff)
    hExec.running hPc hExec.memOk.codeLoaded (by rw [hExec.x19_eq]; unfold CFG_VADDR; decide) hcfg15.2 hcfg15.1 ?_
  refine sp_movReg 57 .x9 .x15 (spBssAddr P.L P.L.reqBufBssOff) hExec.running rfl hExec.memOk.codeLoaded (by simp [readReg64_writeReg64_gpr]) ?_
  refine sp_movz 58 .x10 16#16 0 16#64 hExec.running rfl hExec.memOk.codeLoaded ?_
  refine sp_movz 59 .x11 0#16 0 0#64 hExec.running rfl hExec.memOk.codeLoaded ?_
  refine sp_movn 60 .x14 3#16 0 (-EINTR) hExec.running rfl hExec.memOk.codeLoaded (hv := neg_eintr_eq_movn3.symm) ?_
  apply srv_with_state; intro sPre hsPre
  have hPre_inv : SpatialExecInv P ctx sPre P.L.numSlots shmBase :=
    spatialExecInv_of_unchanged hExec (by rw [hsPre]; exact hExec.running) (by rw [hsPre]; rfl) (by rw [hsPre]; rfl)
      (by rw [hsPre]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsPre, readReg64_writeReg64_gpr])
  refine sp_read_hdr_loop_full (sPre.dev.eintrBudget + 16) (got := 0) (rem := 16) (chunk := encodePacketHeader hdr) (rest := rest)
    (Nat.le_refl _) (by omega) (encodePacketHeader_len hdr) hPre_inv (by rw [hsPre]; rfl)
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; exact hDrop) ?_
  intro s78 hInv78 hPc78 hx15_78 hRd78 hDisj78 hDrop78 hAne78 ⟨ev, hTr78, hOut78, hErr78⟩
  have hParts := sp_readBytes16_parts (by simpa using hRd78)
  have hShmUnch : shmUnchanged s s78 :=
    sp_shmUnchanged_of_readBytes hExec hInv78 fun k hk => by
      rw [hDisj78 _ fun j hj => sp_shm_bss_addr_ne hExec.shmMapped hk (by omega), hsPre]; rfl
  exact hcont s78 hInv78 hPc78 hx15_78 hParts.1 (by simpa [spBssAddr_add] using hParts.2)
    hDrop78 (hAne78.trans (by rw [hsPre])) hShmUnch ⟨ev, by rw [hTr78, hsPre]; rfl, hOut78, hErr78⟩

theorem sp_read_payload_from_78 {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {s : VaneState} {tr : List VaneEffect} {reqId : UInt64} {shmSlotIdx : UInt32} {trailing : List (BitVec 8)}
    (hInv : SpatialExecInv P ctx s P.L.numSlots shmBase)
    (hPc : s.cpu.pc = pcAt 78)
    (hx15 : s.cpu.readReg64 .x15 = spBssAddr P.L P.L.reqBufBssOff)
    (hTag : s.cpu.mem.read32 (spBssAddr P.L P.L.reqBufBssOff) = TAG_RUN_SLOT.toBitVec)
    (hReqId : s.cpu.mem.read64 (spBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec)
    (hDrop : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = encodeU32LE shmSlotIdx ++ trailing)
    (hcont : ∀ s97,
      SpatialExecInv P ctx s97 P.L.numSlots shmBase →
      s97.cpu.pc = pcAt 97 →
      s97.cpu.readReg64 .x15 = spBssAddr P.L P.L.reqBufBssOff →
      s97.cpu.mem.read64 (spBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec →
      s97.cpu.mem.read32 (spBssAddr P.L (P.L.reqBufBssOff + 16)) = shmSlotIdx.toBitVec →
      s97.cpu.os.fs.stdin.drop s97.cpu.os.fs.stdinPos = trailing →
      s97.dev.ane = s.dev.ane → shmUnchanged s s97 →
      (∃ ev, s97.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace target done s97 tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  refine sp_ldr32 78 .x9 .x15 0#64 (spBssAddr P.L P.L.reqBufBssOff) TAG_RUN_SLOT.toBitVec
    hInv.running hPc hInv.memOk.codeLoaded (by rw [hx15, BitVec.add_zero]) (hInv.memOk.canRead_bss (by omega)) hTag ?_
  refine sp_cmpImm 79 .x9 1#12 false hInv.running rfl hInv.memOk.codeLoaded ?_
  refine sp_bCond_false 80 .NE 0x20c#64 hInv.running rfl hInv.memOk.codeLoaded (by
    simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
      show (9#5 == 31#5) = false by decide, show (9#5 == 9#5) = true by decide, Bool.false_eq_true, ↓reduceIte]
    decide) ?_
  refine sp_addImm 81 .x9 .x15 16#12 false (spBssAddr P.L (P.L.reqBufBssOff + 16)) hInv.running rfl hInv.memOk.codeLoaded
    (by simp [readReg64_writeReg64_gpr, hx15]; exact spBssAddr_add P.L P.L.reqBufBssOff 16) ?_
  refine sp_movz 82 .x10 4#16 0 4#64 hInv.running rfl hInv.memOk.codeLoaded ?_
  refine sp_movn 83 .x14 3#16 0 (-EINTR) hInv.running rfl hInv.memOk.codeLoaded (hv := neg_eintr_eq_movn3.symm) ?_
  apply srv_with_state; intro sPre hsPre
  have hPre_inv : SpatialExecInv P ctx sPre P.L.numSlots shmBase :=
    spatialExecInv_of_unchanged hInv (by rw [hsPre]; exact hInv.running) (by rw [hsPre]; rfl) (by rw [hsPre]; rfl)
      (by rw [hsPre]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsPre, readReg64_writeReg64_gpr])
  refine sp_read_payload_loop_full (sPre.dev.eintrBudget + 4) (got := 0) (rem := 4)
    (chunk := encodeU32LE shmSlotIdx) (rest := trailing) (Nat.le_refl _) (by omega) (encodeU32LE_len shmSlotIdx)
    hPre_inv (by rw [hsPre]; rfl)
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr, hx15])
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; exact hDrop) ?_
  intro s97 hInv97 hPc97 hx15_97 hRd97 hDisj97 hDrop97 hAne97 ⟨ev, hTr97, hOut97, hErr97⟩
  have hReqId97 : s97.cpu.mem.read64 (spBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec := by
    rw [← hReqId]; apply read64_eq_of_read8; intro b hb
    rw [spBssAddr_add, hDisj97 (spBssAddr P.L (P.L.reqBufBssOff + 8 + b))
      (fun j hj => bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)), hsPre]; rfl
  have hShmUnch : shmUnchanged s s97 :=
    sp_shmUnchanged_of_readBytes hInv hInv97 fun k hk => by
      rw [hDisj97 _ fun j hj => sp_shm_bss_addr_ne hInv.shmMapped hk (by omega), hsPre]; rfl
  exact hcont s97 hInv97 hPc97 hx15_97 hReqId97 (read32_of_encodeU32LE (by simpa using hRd97))
    hDrop97 (hAne97.trans (by rw [hsPre])) hShmUnch ⟨ev, by rw [hTr97, hsPre]; rfl, hOut97, hErr97⟩

end Vane.Proofs.Elf.SpatialServerResp
