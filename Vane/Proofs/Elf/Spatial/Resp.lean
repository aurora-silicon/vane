module

public import Vane.Proofs.Elf.Spatial.Inv
import all Vane.Proofs.Elf.Spatial.Decode
import Vane.Proofs.Elf.Spatial.Io
import Vane.Proofs.Elf.Spatial.PayloadIo
import Vane.Proofs.Elf.Core.OnnxFramingComb
import Vane.Proofs.Elf.Server.Inv
import Vane.Proofs.Elf.Server.StartupShutdown

public section

/-!
# Spatial-Tile `VaneServer` Packet Readers & Response Writers (`Vane.Proofs.Elf.SpatialServerResp`)

Proves `sp_send_resp_20_run` (`219 → 56`), `sp_build_err_and_send_run` (`212 → 56`),
`sp_build_slot_done_and_send_run` (`198 → 56`), `sp_read_hdr_from_56` (`56 → 78`),
and `sp_read_payload_from_78` (`78 → 97`), delegating 20-byte response building and wire
readback to `Core.OnnxFramingComb`.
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
open Vane.Proofs.Elf.Core.OnnxFramingComb
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.ServerStartupShutdown
open Vane.Proofs.Elf.SpatialServerDecode
open Vane.Proofs.Elf.SpatialServerLayout
open Vane.Proofs.Elf.SpatialServerLoader
open Vane.Proofs.Elf.SpatialServerInv
open Vane.Proofs.Elf.SpatialServerIo
open Vane.Proofs.Elf.SpatialServerPayloadIo

-- ============================================================================
-- 1. Spatial 20-Byte Response Fetch & Frame Helpers
-- ============================================================================

private theorem spResp20Fetches {m : Arm64.Memory} (hc : SpCodeLoaded m) :
    Resp20Fetches m 198 := fun k hk => by
  match k with
  | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23 =>
    exact hc.fetch_eq (by decide) rfl
  | _ + 24 => omega

private theorem spExecInv_after_resp20 {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {s s' : VaneState} {shmBase : BitVec 64}
    (hInv : SpatialExecInv P ctx s P.L.numSlots shmBase)
    (hrun : s'.cpu.status = .Running) (hos : s'.cpu.os = s.cpu.os) (hdev : s'.dev = s.dev)
    (hf : MemFramePreserved s.cpu.mem s'.cpu.mem)
    (hout : ∀ a, (∀ j < 20, a ≠ spBssAddr P.L P.L.reqBufBssOff + 32#64 + BitVec.ofNat 64 j) →
      s'.cpu.mem.read8 a = s.cpu.mem.read8 a)
    (hreg : CalleeSavedEq s s') :
    SpatialExecInv P ctx s' P.L.numSlots shmBase ∧ shmUnchanged s s' := by
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hInv' : SpatialExecInv P ctx s' P.L.numSlots shmBase :=
    spatialExecInv_of_mem_change hInv hrun
      (hInv.memOk.of_perm_meta_frozen hf.1 hf.2.1 hf.2.2)
      (hInv.shmMapped.of_perm_meta hf.2.1 hf.2.2)
      (fun k hk => by
        rw [← hInv.slotFdsMem k hk]; apply read64_eq_of_read8; intro b hb
        rw [spBssAddr_add]; exact hout _ fun j hj => by
          rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, spBssAddr_add, spBssAddr_add]
          exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega))
      hos hdev hreg
  have hShm' : shmUnchanged s s' := sp_shmUnchanged_of_readBytes hInv hInv' fun k hk =>
    hout _ fun j hj => by
      rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, spBssAddr_add, spBssAddr_add]
      exact sp_shm_bss_addr_ne hInv.shmMapped hk (by omega)
  exact ⟨hInv', hShm'⟩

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
  refine send_resp_20_core hInv.running hPc (spResp20Fetches hInv.memOk.codeLoaded) hx15
    fun sW hrunW hpcW hmemW hosW hdevW hx9W hx10W hx14W hcsW => ?_
  refine sp_write_resp_loop_run (sW.dev.eintrBudget + 20) (written := 0) (rem := 20) (tail := respBytes)
    (Nat.le_refl _) (by omega) (by rw [hmemW]; simpa using hResp)
    (spatialExecInv_of_unchanged hInv hrunW hmemW (by rw [hosW]) (by rw [hdevW]) hcsW) hpcW
    (by rw [hx9W]; exact spBssAddr_add P.L P.L.reqBufBssOff 32) hx10W hx14W ?_
  intro s' hInv' hPc' hMem' hFs' hAne' ⟨ev, hTr', hOut', hErr'⟩
  exact hcont s' hInv' hPc' (hMem'.trans hmemW) (hFs'.trans (by rw [hosW]))
    (hAne'.trans (by rw [hdevW])) ⟨ev, by rw [hTr', hosW], hOut', hErr'⟩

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
  have hB := spBss_bounds P
  refine build_err_and_send_core (pcBase := 198) (reqBuf := spBssAddr P.L P.L.reqBufBssOff)
    (reqId := reqId) (errCode := errCode) hInv.running hPc
    (fun _ hf => spResp20Fetches (hInv.memOk.codeLoaded.of_keepsFrozen hf.1))
    hInv.x19_eq hx11 (spCfg_read64_at hInv.memOk 15 (P.L.seg1Vaddr + P.L.reqBufBssOff))
    (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, spBssAddr_add]; exact hInv.memOk.canRead_bss (by omega))
    (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, spBssAddr_add]; exact hReqId)
    (by rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, spBssAddr_add]; exact hInv.memOk.canWrite_bss (by omega))
    fun sW hrunW hpcW hosW hdevW hfrW houtW hrespW hx9W hx10W hx14W hcsW => ?_
  obtain ⟨hInvW, hShmW⟩ := spExecInv_after_resp20 hInv hrunW hosW hdevW hfrW houtW hcsW
  refine sp_write_resp_loop_run (sW.dev.eintrBudget + 20) (written := 0) (rem := 20)
    (tail := encodeErrResponse reqId errCode) (Nat.le_refl _) (by omega)
    (by rw [Nat.add_zero, ← spBssAddr_add P.L P.L.reqBufBssOff 32]; exact hrespW)
    hInvW hpcW (by rw [hx9W]; exact spBssAddr_add P.L P.L.reqBufBssOff 32) hx10W hx14W ?_
  intro s' hInv' hPc' hMem' hFs' hAne' ⟨ev, hTr', hOut', hErr'⟩
  have hShm' := sp_shmUnchanged_trans hInv hInvW hShmW
    (sp_shmUnchanged_of_readBytes hInvW hInv' fun _ _ => by rw [hMem'])
  exact hcont s' hInv' hPc' (hFs'.trans (by rw [hosW])) (hAne'.trans (by rw [hdevW]))
    hShm' ⟨ev, by rw [hTr', hosW], hOut', hErr'⟩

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
  refine build_slot_done_and_send_core (pcBase := 198) (reqBuf := spBssAddr P.L P.L.reqBufBssOff)
    (reqId := reqId) (shmSlotIdx := shmSlotIdx) hInv.running hPc
    (fun _ hf => spResp20Fetches (hInv.memOk.codeLoaded.of_keepsFrozen hf.1)) hx15 hx9
    (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, spBssAddr_add]; exact hInv.memOk.canRead_bss (by omega))
    (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, spBssAddr_add]; exact hReqId)
    (by rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, spBssAddr_add]; exact hInv.memOk.canWrite_bss (by omega))
    fun sW hrunW hpcW hosW hdevW hfrW houtW hrespW hx9W hx10W hx14W hcsW => ?_
  obtain ⟨hInvW, hShmW⟩ := spExecInv_after_resp20 hInv hrunW hosW hdevW hfrW houtW hcsW
  refine sp_write_resp_loop_run (sW.dev.eintrBudget + 20) (written := 0) (rem := 20)
    (tail := encodeVaneResponse (.slotDone reqId shmSlotIdx)) (Nat.le_refl _) (by omega)
    (by rw [Nat.add_zero, ← spBssAddr_add P.L P.L.reqBufBssOff 32]; exact hrespW)
    hInvW hpcW (by rw [hx9W]; exact spBssAddr_add P.L P.L.reqBufBssOff 32) hx10W hx14W ?_
  intro s' hInv' hPc' hMem' hFs' hAne' ⟨ev, hTr', hOut', hErr'⟩
  have hShm' := sp_shmUnchanged_trans hInv hInvW hShmW
    (sp_shmUnchanged_of_readBytes hInvW hInv' fun _ _ => by rw [hMem'])
  exact hcont s' hInv' hPc' (hFs'.trans (by rw [hosW])) (hAne'.trans (by rw [hdevW]))
    hShm' ⟨ev, by rw [hTr', hosW], hOut', hErr'⟩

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
  have hB := spBss_bounds P
  have hDrop : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = encodePacketHeader hdr ++ rest := by
    rw [← unreadStdin_eq_drop hExec.stdinQueueNil]; exact hUnread
  refine req_hdr_setup_core hExec.running hPc hExec.x19_eq
    (spCfg_read64_at hExec.memOk 15 (P.L.seg1Vaddr + P.L.reqBufBssOff))
    (hExec.memOk.codeLoaded.fetch_eq (idx := 56) (by decide) rfl)
    (hExec.memOk.codeLoaded.fetch_eq (idx := 57) (by decide) rfl)
    (hExec.memOk.codeLoaded.fetch_eq (idx := 58) (by decide) rfl)
    (hExec.memOk.codeLoaded.fetch_eq (idx := 59) (by decide) rfl)
    (hExec.memOk.codeLoaded.fetch_eq (idx := 60) (by decide) rfl)
    fun sPre hrunP hpcP hmemP hosP hdevP hx15P hx9P hx10P hx11P hx14P hcsP => ?_
  refine sp_read_hdr_loop_full (sPre.dev.eintrBudget + 16) (got := 0) (rem := 16) (chunk := encodePacketHeader hdr) (rest := rest)
    (Nat.le_refl _) (by omega) (encodePacketHeader_len hdr)
    (spatialExecInv_of_unchanged hExec hrunP hmemP (by rw [hosP]) (by rw [hdevP]) hcsP)
    hpcP hx15P hx9P hx10P hx11P hx14P (by rw [hosP]; exact hDrop) ?_
  intro s78 hInv78 hPc78 hx15_78 hRd78 hDisj78 hDrop78 hAne78 ⟨ev, hTr78, hOut78, hErr78⟩
  have hParts := readBytes16_parts (by simpa using hRd78)
  have hShmUnch : shmUnchanged s s78 := sp_shmUnchanged_of_readBytes hExec hInv78 fun k hk => by
    rw [hDisj78 _ fun j hj => sp_shm_bss_addr_ne hExec.shmMapped hk (by omega), hmemP]
  exact hcont s78 hInv78 hPc78 hx15_78 hParts.1 (by simpa [spBssAddr_add] using hParts.2)
    hDrop78 (hAne78.trans (by rw [hdevP])) hShmUnch ⟨ev, by rw [hTr78, hosP], hOut78, hErr78⟩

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
  refine req_payload_setup_core hInv.running hPc hx15 (hInv.memOk.canRead_bss (by omega)) hTag
    (hInv.memOk.codeLoaded.fetch_eq (idx := 78) (by decide) rfl)
    (hInv.memOk.codeLoaded.fetch_eq (idx := 79) (by decide) rfl)
    (hInv.memOk.codeLoaded.fetch_eq (idx := 80) (by decide) rfl)
    (hInv.memOk.codeLoaded.fetch_eq (idx := 81) (by decide) rfl)
    (hInv.memOk.codeLoaded.fetch_eq (idx := 82) (by decide) rfl)
    (hInv.memOk.codeLoaded.fetch_eq (idx := 83) (by decide) rfl)
    fun sPre hrunP hpcP hmemP hosP hdevP hx15P hx9P hx10P hx14P hcsP => ?_
  refine sp_read_payload_loop_full (sPre.dev.eintrBudget + 4) (got := 0) (rem := 4)
    (chunk := encodeU32LE shmSlotIdx) (rest := trailing) (Nat.le_refl _) (by omega) (encodeU32LE_len shmSlotIdx)
    (spatialExecInv_of_unchanged hInv hrunP hmemP (by rw [hosP]) (by rw [hdevP]) hcsP)
    hpcP hx15P (by rw [hx9P]; exact spBssAddr_add P.L P.L.reqBufBssOff 16) hx10P hx14P
    (by rw [hosP]; exact hDrop) ?_
  intro s97 hInv97 hPc97 hx15_97 hRd97 hDisj97 hDrop97 hAne97 ⟨ev, hTr97, hOut97, hErr97⟩
  have hReqId97 : s97.cpu.mem.read64 (spBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec := by
    rw [← hReqId]; apply read64_eq_of_read8; intro b hb
    rw [spBssAddr_add, hDisj97 (spBssAddr P.L (P.L.reqBufBssOff + 8 + b))
      (fun j hj => bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)), hmemP]
  have hShmUnch : shmUnchanged s s97 := sp_shmUnchanged_of_readBytes hInv hInv97 fun k hk => by
    rw [hDisj97 _ fun j hj => sp_shm_bss_addr_ne hInv.shmMapped hk (by omega), hmemP]
  exact hcont s97 hInv97 hPc97 hx15_97 hReqId97 (Vane.Proofs.Elf.Core.OnnxFramingComb.read32_of_encodeU32LE (by simpa using hRd97))
    hDrop97 (hAne97.trans (by rw [hdevP])) hShmUnch ⟨ev, by rw [hTr97, hosP], hOut97, hErr97⟩

end Vane.Proofs.Elf.SpatialServerResp
