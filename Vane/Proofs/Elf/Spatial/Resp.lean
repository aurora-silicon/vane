module

public import Vane.Proofs.Elf.Spatial.Inv
import all Vane.Proofs.Elf.Spatial.Decode
import Vane.Proofs.Elf.Spatial.Io
import Vane.Proofs.Elf.Spatial.PayloadIo
import Vane.Proofs.Elf.Core.LeafMem
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.Server.Resp
import Vane.Proofs.Elf.Server.StartupShutdown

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
open Vane.Proofs.Elf.Core.LeafMem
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
-- 1. Wire-Serialization & Shared 20-Byte Response Store Helpers
-- ============================================================================

private theorem extractLsb_eq_ofNat_byte {w : Nat} (v : BitVec w) (k : Nat) :
    v.extractLsb' (8 * k) 8 = BitVec.ofNat 8 ((v.toNat >>> (8 * k)) &&& 0xff) := by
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
    fun i j hi hj h => bv64_add_ne_of_lt (by omega) (by omega) h
  unfold Mem.write32 encodeU32LE
  match k with
  | 0 => rw [write8_read8_ne _ (hne 0 3 (by omega) (by omega) (by omega)), write8_read8_ne _ (hne 0 2 (by omega) (by omega) (by omega)), write8_read8_ne _ (hne 0 1 (by omega) (by omega) (by omega)), write8_read8_self]; simpa using extractLsb_eq_ofNat_byte v.toBitVec 0
  | 1 => rw [write8_read8_ne _ (hne 1 3 (by omega) (by omega) (by omega)), write8_read8_ne _ (hne 1 2 (by omega) (by omega) (by omega)), write8_read8_self]; simpa using extractLsb_eq_ofNat_byte v.toBitVec 1
  | 2 => rw [write8_read8_ne _ (hne 2 3 (by omega) (by omega) (by omega)), write8_read8_self]; simpa using extractLsb_eq_ofNat_byte v.toBitVec 2
  | 3 => rw [write8_read8_self]; simpa using extractLsb_eq_ofNat_byte v.toBitVec 3
  | _ + 4 => omega

private theorem sp_write64_readBytes8 (m : Arm64.Memory) (base : BitVec 64) (v : UInt64) :
    (m.write64 base v.toBitVec).readBytes base 8 = encodeU64LE v := by
  apply List.ext_getElem (by rw [readBytes_len, encodeU64LE_len])
  intro k hk1 _; have hk : k < 8 := by rw [readBytes_len] at hk1; exact hk1
  rw [readBytes_getElem _ base 8 k hk, read8_write64_at _ _ _ hk, extractLsb_eq_ofNat_byte v.toBitVec k]
  unfold encodeU64LE; match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega

private theorem sp_write_resp20_readBytes (m : Arm64.Memory) (base : BitVec 64)
    (tag payload : UInt32) (reqId : UInt64) :
    let m4 := (((m.write32 base tag.toBitVec).write32 (base + 4#64) 0#32).write64
      (base + 8#64) reqId.toBitVec).write32 (base + 16#64) payload.toBitVec
    m4.readBytes base 20 = encodePacketHeader { tag := tag, flags := 0, reqId := reqId } ++ encodeU32LE payload := by
  intro m4
  have hne : ∀ i j : Nat, i < 20 → j < 20 → i ≠ j → base + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j :=
    fun i j hi hj h => bv64_add_ne_of_lt (by omega) (by omega) h
  have hSplit : m4.readBytes base 20 =
      m4.readBytes base 4 ++ m4.readBytes (base + 4#64) 4 ++ m4.readBytes (base + 8#64) 8 ++ m4.readBytes (base + 16#64) 4 := by
    rw [show (20 : Nat) = 4 + 16 by decide, readBytes_append_split, show (16 : Nat) = 4 + 12 by decide, readBytes_append_split,
        show (12 : Nat) = 8 + 4 by decide, readBytes_append_split,
        show (BitVec.ofNat 64 4) = 4#64 from rfl, show (BitVec.ofNat 64 8) = 8#64 from rfl,
        show base + 4#64 + 4#64 = base + 8#64 by rw [BitVec.add_assoc]; rfl,
        show base + 8#64 + 8#64 = base + 16#64 by rw [BitVec.add_assoc]; rfl, List.append_assoc, List.append_assoc]
  have h1 : m4.readBytes base 4 = encodeU32LE tag := by
    rw [show m4.readBytes base 4 = (m.write32 base tag.toBitVec).readBytes base 4 from
      readBytes_eq_of_read8 fun k hk => by
        rw [read8_write32_ne _ _ (fun j hj => by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_add_ofNat_eq]; exact hne k (16 + j) (by omega) (by omega) (by omega)),
            read8_write64_ne _ _ (fun j hj => by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq]; exact hne k (8 + j) (by omega) (by omega) (by omega)),
            read8_write32_ne _ _ (fun j hj => by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat_eq]; exact hne k (4 + j) (by omega) (by omega) (by omega))]]
    exact sp_write32_readBytes4 m base tag
  have h2 : m4.readBytes (base + 4#64) 4 = encodeU32LE 0 := by
    rw [show m4.readBytes (base + 4#64) 4 = ((m.write32 base tag.toBitVec).write32 (base + 4#64) 0#32).readBytes (base + 4#64) 4 from
      readBytes_eq_of_read8 fun k hk => by
        rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat_eq,
            read8_write32_ne _ _ (fun j hj => by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_add_ofNat_eq]; exact hne (4 + k) (16 + j) (by omega) (by omega) (by omega)),
            read8_write64_ne _ _ (fun j hj => by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq]; exact hne (4 + k) (8 + j) (by omega) (by omega) (by omega))]]
    exact sp_write32_readBytes4 _ (base + 4#64) 0
  have h3 : m4.readBytes (base + 8#64) 8 = encodeU64LE reqId := by
    rw [show m4.readBytes (base + 8#64) 8 = (((m.write32 base tag.toBitVec).write32 (base + 4#64) 0#32).write64 (base + 8#64) reqId.toBitVec).readBytes (base + 8#64) 8 from
      readBytes_eq_of_read8 fun k hk => by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq,
            read8_write32_ne _ _ (fun j hj => by rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_add_ofNat_eq]; exact hne (8 + k) (16 + j) (by omega) (by omega) (by omega))]]
    exact sp_write64_readBytes8 _ (base + 8#64) reqId
  rw [hSplit, h1, h2, h3, sp_write32_readBytes4]; simp [encodePacketHeader, List.append_assoc]

private theorem sp_store_resp20_run {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {s : VaneState} {tr : List VaneEffect}
    (pc0 : Nat) (payReg : BitVec 5) (tag payload : UInt32) (reqId : UInt64)
    (hPayNe : payReg ≠ 10#5 ∧ payReg ≠ 31#5)
    (hInv : SpatialExecInv P ctx s P.L.numSlots shmBase)
    (hPc : s.cpu.pc = pcAt pc0)
    (hx15 : s.cpu.readReg64 .x15 = spBssAddr P.L P.L.reqBufBssOff)
    (hx10 : (s.cpu.readReg64 .x10).truncate 32 = tag.toBitVec)
    (hPay : (s.cpu.readReg64 (.gpr payReg)).truncate 32 = payload.toBitVec)
    (hReqId : s.cpu.mem.read64 (spBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec)
    (h0 : pc0 + 4 < SP_START_INSTR_COUNT)
    (f0 : asmInstrToArm64 (spatialServerStartInstrAt pc0) = .str .W32 .x10 (.Offset .x15 0x20#64))
    (f1 : asmInstrToArm64 (spatialServerStartInstrAt (pc0 + 1)) = .str .W32 .xzr (.Offset .x15 0x24#64))
    (f2 : asmInstrToArm64 (spatialServerStartInstrAt (pc0 + 2)) = .ldr .W64 .X64 false .x10 (.Offset .x15 8#64))
    (f3 : asmInstrToArm64 (spatialServerStartInstrAt (pc0 + 3)) = .str .X64 .x10 (.Offset .x15 0x28#64))
    (f4 : asmInstrToArm64 (spatialServerStartInstrAt (pc0 + 4)) = .str .W32 (.gpr payReg) (.Offset .x15 0x30#64))
    (hcont : ∀ s',
      SpatialExecInv P ctx s' P.L.numSlots shmBase →
      s'.cpu.pc = pcAt (pc0 + 5) →
      s'.cpu.readReg64 .x15 = spBssAddr P.L P.L.reqBufBssOff →
      s'.cpu.os = s.cpu.os → s'.dev = s.dev → shmUnchanged s s' →
      s'.cpu.mem.readBytes (spBssAddr P.L (P.L.reqBufBssOff + 32)) 20 =
        encodePacketHeader { tag := tag, flags := 0, reqId := reqId } ++ encodeU32LE payload →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  let base := spBssAddr P.L (P.L.reqBufBssOff + 32)
  have h36 : base + 4#64 = spBssAddr P.L (P.L.reqBufBssOff + 36) := spBssAddr_add P.L (P.L.reqBufBssOff + 32) 4
  have h40 : base + 8#64 = spBssAddr P.L (P.L.reqBufBssOff + 40) := spBssAddr_add P.L (P.L.reqBufBssOff + 32) 8
  have h48 : base + 16#64 = spBssAddr P.L (P.L.reqBufBssOff + 48) := spBssAddr_add P.L (P.L.reqBufBssOff + 32) 16
  have hw1 : s.cpu.mem.canWrite base 4 = true := hInv.memOk.canWrite_bss (by omega)
  let m1 := s.cpu.mem.write32 base tag.toBitVec
  have hf1 : MemFramePreserved s.cpu.mem m1 := memFramePreserved_write32 _ hw1
  have hw2 : m1.canWrite (base + 4#64) 4 = true := hf1.canWrite (by rw [h36]; exact hInv.memOk.canWrite_bss (by omega))
  let m2 := m1.write32 (base + 4#64) 0#32
  have hf2 : MemFramePreserved s.cpu.mem m2 := hf1.trans (memFramePreserved_write32 _ hw2)
  have hw3 : m2.canWrite (base + 8#64) 8 = true := hf2.canWrite (by rw [h40]; exact hInv.memOk.canWrite_bss (by omega))
  let m3 := m2.write64 (base + 8#64) reqId.toBitVec
  have hf3 : MemFramePreserved s.cpu.mem m3 := hf2.trans (memFramePreserved_write64 _ hw3)
  have hw4 : m3.canWrite (base + 16#64) 4 = true := hf3.canWrite (by rw [h48]; exact hInv.memOk.canWrite_bss (by omega))
  let m4 := m3.write32 (base + 16#64) payload.toBitVec
  have hf4 : MemFramePreserved s.cpu.mem m4 := hf3.trans (memFramePreserved_write32 _ hw4)
  have hOut : ∀ a, (∀ j < 20, a ≠ base + BitVec.ofNat 64 j) → m4.read8 a = s.cpu.mem.read8 a := fun a ha => by
    have hD : ∀ o l, o + l ≤ 20 → ∀ j < l, a ≠ base + BitVec.ofNat 64 o + BitVec.ofNat 64 j := fun o l hl j hj => by
      rw [bv64_add_ofNat_eq]; exact ha (o + j) (by omega)
    rw [read8_write32_ne m3 _ (hD 16 4 (by omega)), read8_write64_ne m2 _ (hD 8 8 (by omega)),
        read8_write32_ne m1 _ (hD 4 4 (by omega)), read8_write32_ne s.cpu.mem _ (fun j hj => ha j (by omega))]
  have hReqId2 : m2.read64 (spBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec := by
    rw [← hReqId]; apply read64_eq_of_read8; intro b hb
    rw [spBssAddr_add, read8_write32_ne m1 _ (fun j hj => by rw [h36, spBssAddr_add]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)),
        read8_write32_ne s.cpu.mem _ (fun j hj => by rw [spBssAddr_add]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega))]
  refine sp_str32 pc0 .x10 .x15 0x20#64 base tag.toBitVec hInv.running hPc hInv.memOk.codeLoaded
    (by rw [hx15]; exact spBssAddr_add P.L P.L.reqBufBssOff 32) hx10 hw1 ?_ (hidx := by omega) (heq := f0)
  apply srv_with_state; intro s1 hs1
  have h1_mem : s1.cpu.mem = m1 := by rw [hs1]; rfl
  have h1_x15 : s1.cpu.readReg64 .x15 = spBssAddr P.L P.L.reqBufBssOff := by rw [hs1]; simp [hx15]
  refine sp_str32 (pc0 + 1) .xzr .x15 0x24#64 (base + 4#64) 0#32 (by rw [hs1]; exact hInv.running) (by rw [hs1]; rfl)
    (h1_mem ▸ hInv.memOk.codeLoaded.of_keepsFrozen hf1.1)
    (by rw [h1_x15, h36]; exact spBssAddr_add P.L P.L.reqBufBssOff 36) rfl (h1_mem ▸ hw2) ?_ (hidx := by omega) (heq := f1)
  apply srv_with_state; intro s2 hs2
  have h2_mem : s2.cpu.mem = m2 := by rw [hs2]; simp only [setPC_mem, setMem_mem, h1_mem]; rfl
  have h2_x15 : s2.cpu.readReg64 .x15 = spBssAddr P.L P.L.reqBufBssOff := by rw [hs2]; simp [h1_x15]
  refine sp_ldr64 (pc0 + 2) .x10 .x15 8#64 (spBssAddr P.L (P.L.reqBufBssOff + 8)) reqId.toBitVec
    (by rw [hs2, hs1]; exact hInv.running) (by rw [hs2]; rfl) (h2_mem ▸ hInv.memOk.codeLoaded.of_keepsFrozen hf2.1)
    (by rw [h2_x15]; exact spBssAddr_add P.L P.L.reqBufBssOff 8)
    (h2_mem ▸ hf2.canRead (hInv.memOk.canRead_bss (by omega))) (h2_mem ▸ hReqId2) ?_ (hidx := by omega) (heq := f2)
  refine sp_str64 (pc0 + 3) .x10 .x15 0x28#64 (base + 8#64) reqId.toBitVec
    (by rw [hs2, hs1]; exact hInv.running) rfl (h2_mem ▸ hInv.memOk.codeLoaded.of_keepsFrozen hf2.1)
    (by simp [readReg64_writeReg64_gpr, h2_x15, h40]; exact spBssAddr_add P.L P.L.reqBufBssOff 40)
    (by simp [readReg64_writeReg64_gpr]) (by simpa [h2_mem] using hw3) ?_ (hidx := by omega) (heq := f3)
  apply srv_with_state; intro s3 hs3
  have h3_mem : s3.cpu.mem = m3 := by rw [hs3]; simp only [setPC_mem, setMem_mem, writeReg64_mem, h2_mem]; rfl
  have h3_x15 : s3.cpu.readReg64 .x15 = spBssAddr P.L P.L.reqBufBssOff := by rw [hs3]; simp [readReg64_writeReg64_gpr, h2_x15]
  refine sp_str32 (pc0 + 4) (.gpr payReg) .x15 0x30#64 (base + 16#64) payload.toBitVec
    (by rw [hs3, hs2, hs1]; exact hInv.running) (by rw [hs3]; rfl) (h3_mem ▸ hInv.memOk.codeLoaded.of_keepsFrozen hf3.1)
    (by rw [h3_x15, h48]; exact spBssAddr_add P.L P.L.reqBufBssOff 48)
    (by rw [hs3]; simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr,
          beq_false_of_ne hPayNe.2, beq_false_of_ne hPayNe.1, Bool.false_eq_true, ↓reduceIte,
          hs2, hs1, hPay])
    (h3_mem ▸ hw4) ?_ (hidx := by omega) (heq := f4)
  apply srv_with_state; intro s' hs'
  have hs'_mem : s'.cpu.mem = m4 := by rw [hs']; simp only [setPC_mem, setMem_mem, h3_mem]; rfl
  have hInv' : SpatialExecInv P ctx s' P.L.numSlots shmBase :=
    spatialExecInv_of_mem_change hInv (by rw [hs', hs3, hs2, hs1]; exact hInv.running)
      (hs'_mem ▸ hInv.memOk.of_perm_meta_frozen hf4.1 hf4.2.1 hf4.2.2)
      (hs'_mem ▸ hInv.shmMapped.of_perm_meta hf4.2.1 hf4.2.2)
      (fun k hk => by
        rw [hs'_mem, ← hInv.slotFdsMem k hk]; apply read64_eq_of_read8; intro b hb
        rw [spBssAddr_add]; exact hOut _ fun j hj => by rw [spBssAddr_add]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega))
      (by rw [hs', hs3, hs2, hs1]; rfl) (by rw [hs', hs3, hs2, hs1])
      (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs', hs3, hs2, hs1, readReg64_writeReg64_gpr])
  have hShmUnch : shmUnchanged s s' := sp_shmUnchanged_of_readBytes hInv hInv' fun k hk => by
    rw [hs'_mem]; exact hOut _ fun j hj => by rw [spBssAddr_add]; exact sp_shm_bss_addr_ne hInv.shmMapped hk (by omega)
  exact hcont s' hInv' (by rw [hs']; rfl) (by rw [hs']; simp [h3_x15])
    (by rw [hs', hs3, hs2, hs1]; rfl) (by rw [hs', hs3, hs2, hs1]) hShmUnch
    (by rw [hs'_mem]; exact sp_write_resp20_readBytes s.cpu.mem base tag payload reqId)

-- ============================================================================
-- 2. Response Writers (`219`, `212`, `198`) & Packet Readers (`56 → 78`, `78 → 97`)
-- ============================================================================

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
  have hcfg15 := spCfg_read64_at hInv.memOk 15 (P.L.seg1Vaddr + P.L.reqBufBssOff)
  refine sp_ldr64 212 .x15 .x19 0x78#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 15)) (spBssAddr P.L P.L.reqBufBssOff)
    hInv.running hPc hInv.memOk.codeLoaded (by rw [hInv.x19_eq]; unfold CFG_VADDR; decide) hcfg15.2 hcfg15.1 ?_
  refine sp_movz 213 .x10 0xff#16 0 0xff#64 hInv.running rfl hInv.memOk.codeLoaded ?_
  apply srv_with_state; intro s214 hs214
  have hInv214 : SpatialExecInv P ctx s214 P.L.numSlots shmBase :=
    spatialExecInv_of_unchanged hInv (by rw [hs214]; exact hInv.running) (by rw [hs214]; rfl) (by rw [hs214]; rfl)
      (by rw [hs214]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs214, readReg64_writeReg64_gpr])
  refine sp_store_resp20_run 214 11#5 TAG_ERR errCode reqId (by decide) hInv214 (by rw [hs214]; rfl)
    (by rw [hs214]; simp [readReg64_writeReg64_gpr]) (by rw [hs214]; simp [readReg64_writeReg64_gpr]; rfl)
    (by rw [hs214]; simp [readReg64_writeReg64_gpr, hx11]) (by rw [hs214]; exact hReqId)
    (by decide) rfl rfl rfl rfl rfl ?_
  intro s219 hInv219 hPc219 hx15_219 hOs219 hDev219 hShm219 hResp219
  refine sp_send_resp_20_run hInv219 hPc219 hx15_219 hResp219 ?_
  intro s' hInv' hPc' hMem' hFs' hAne' ⟨ev, hTr', hOut', hErr'⟩
  have hShm' := sp_shmUnchanged_trans hInv hInv219
    (sp_shmUnchanged_trans hInv hInv214 (sp_shmUnchanged_of_readBytes hInv hInv214 fun _ _ => by rw [hs214]; rfl) hShm219)
    (sp_shmUnchanged_of_readBytes hInv219 hInv' fun _ _ => by rw [hMem'])
  exact hcont s' hInv' hPc' (hFs'.trans (by rw [hOs219, hs214]; rfl))
    (hAne'.trans (by rw [hDev219, hs214])) hShm' ⟨ev, by rw [hTr', hOs219, hs214]; rfl, hOut', hErr'⟩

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
  refine sp_movz 198 .x10 0x81#16 0 0x81#64 hInv.running hPc hInv.memOk.codeLoaded ?_
  apply srv_with_state; intro s199 hs199
  have hInv199 : SpatialExecInv P ctx s199 P.L.numSlots shmBase :=
    spatialExecInv_of_unchanged hInv (by rw [hs199]; exact hInv.running) (by rw [hs199]; rfl) (by rw [hs199]; rfl)
      (by rw [hs199]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs199, readReg64_writeReg64_gpr])
  refine sp_store_resp20_run 199 9#5 TAG_SLOT_DONE shmSlotIdx reqId (by decide) hInv199 (by rw [hs199]; rfl)
    (by rw [hs199]; simp [readReg64_writeReg64_gpr, hx15]) (by rw [hs199]; simp [readReg64_writeReg64_gpr]; rfl)
    (by rw [hs199]; simp [readReg64_writeReg64_gpr, hx9]) (by rw [hs199]; exact hReqId)
    (by decide) rfl rfl rfl rfl rfl ?_
  intro s204 hInv204 hPc204 hx15_204 hOs204 hDev204 hShm204 hResp204
  refine sp_b 204 219 0x3c#64 hInv204.running hPc204 hInv204.memOk.codeLoaded ?_
  apply srv_with_state; intro s219 hs219
  have hInv219 : SpatialExecInv P ctx s219 P.L.numSlots shmBase :=
    spatialExecInv_of_unchanged hInv204 (by rw [hs219]; exact hInv204.running) (by rw [hs219]; rfl)
      (by rw [hs219]; rfl) (by rw [hs219]) (fun _ _ => by rw [hs219]; rfl)
  refine sp_send_resp_20_run (respBytes := encodeVaneResponse (.slotDone reqId shmSlotIdx))
    hInv219 (by rw [hs219]; rfl) (by rw [hs219]; exact hx15_204)
    (by rw [hs219]; exact hResp204) ?_
  intro s' hInv' hPc' hMem' hFs' hAne' ⟨ev, hTr', hOut', hErr'⟩
  have hShm' := sp_shmUnchanged_trans hInv hInv204
    (sp_shmUnchanged_trans hInv hInv199 (sp_shmUnchanged_of_readBytes hInv hInv199 fun _ _ => by rw [hs199]; rfl) hShm204)
    (sp_shmUnchanged_of_readBytes hInv204 hInv' fun _ _ => by rw [hMem', hs219]; rfl)
  have hOs219 : s219.cpu.os = s.cpu.os := by rw [hs219]; change s204.cpu.os = _; rw [hOs204, hs199]; rfl
  exact hcont s' hInv' hPc' (by rw [hFs', hOs219]) (by rw [hAne', hs219, hDev204, hs199]) hShm'
    ⟨ev, by rw [hTr', hOs219], hOut', hErr'⟩

private theorem sp_readBytes16_parts {m : Arm64.Memory} {base : BitVec 64} {hdr : VanePacketHeader}
    (hr : m.readBytes base 16 = encodePacketHeader hdr) :
    m.read32 base = hdr.tag.toBitVec ∧ m.read64 (base + 8#64) = hdr.reqId.toBitVec := by
  have hsp : m.readBytes base 16 = (m.readBytes base 4 ++ m.readBytes (base + 4#64) 4) ++ m.readBytes (base + 8#64) 8 := by
    rw [show (16 : Nat) = 4 + 12 by decide, readBytes_append_split, show (12 : Nat) = 4 + 8 by decide, readBytes_append_split,
        show (BitVec.ofNat 64 4) = 4#64 from rfl, show base + 4#64 + 4#64 = base + 8#64 by rw [BitVec.add_assoc]; rfl, List.append_assoc]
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
