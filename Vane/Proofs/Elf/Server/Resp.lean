module

public import Vane.Proofs.Elf.Server.Inv
import Vane.Proofs.Elf.Core.OnnxFramingComb
import Vane.Proofs.Elf.Server.StartupShutdown
import Vane.Proofs.Elf.Server.IoLoops
import all Vane.Proofs.Elf.Server.ShmGuard
import Vane.Proofs.Elf.Core.Padding

public section

/-!
# Persistent `VaneServer` Packet & Response Writers (`Vane.Proofs.Elf.ServerResp`)

Shared helpers for `Vane.Proofs.Elf.ServerRequest`:
1. FP16 Bool ↔ Prop guard equivalences (`inputsNonNaNBool_iff_inputsNonNaN`,
   `inputsNeNormBool_iff_inputsNeNorm`).
2. Wire serialization & `.bss` slicing helpers (`read64_of_encodeU64LE`, `srv_inLayout_frame_props`).
3. Header/payload readers (`srv_read_hdr_from_59`, `srv_read_payload_from_81`) and 20-byte
   response builders/writers (`srv_send_resp_20_run`, `srv_build_err_and_send_run`,
   `srv_build_slot_done_and_send_run`), delegated to `Core.OnnxFramingComb`.
-/

namespace Vane.Proofs.Elf.ServerResp

open AsmCore
open Arm64
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Padding
open Vane.Proofs.Elf.Core.LeafMem
open Vane.Proofs.Elf.Core.OnnxFramingComb
open Vane.Proofs.Elf.ServerDecode
open Vane.Proofs.Elf.ServerLayout
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.ServerIoLoops
open Vane.Proofs.Elf.ServerShmGuard
open Vane.Proofs.Elf.ServerStartupShutdown

-- ============================================================================
-- 1. FP16 Guard Equivalences & Wire-Readback Wrapper
-- ============================================================================

theorem inputsNonNaNBool_iff_inputsNonNaN (frame : Array (Surface UInt16)) :
    inputsNonNaNBool frame = true ↔ InputsNonNaN frame :=
  Vane.Proofs.Elf.Core.OnnxFramingComb.inputsNonNaNBool_iff_inputsNonNaN frame

theorem inputsNeNormBool_iff_inputsNeNorm (frame : Array (Surface UInt16)) :
    inputsNeNormBool frame = true ↔ InputsNeNorm frame :=
  Vane.Proofs.Elf.Core.OnnxFramingComb.inputsNeNormBool_iff_inputsNeNorm frame

theorem read64_of_encodeU64LE {m : Arm64.Memory} {base : BitVec 64} {v : UInt64}
    (hr : m.readBytes base 8 = encodeU64LE v) :
    m.read64 base = v.toBitVec :=
  Vane.Proofs.Elf.Core.OnnxFramingComb.read64_of_encodeU64LE hr

-- ============================================================================
-- 2. Input-Frame `.bss` Slicing Helper
-- ============================================================================

theorem srv_inLayout_frame_props {chain buf srv} (P : CompiledServerPlan chain buf srv)
    {frame : Array (Surface UInt16)}
    (hSz : frame.size = P.vc.part.inputs.size)
    (hBytes : ∀ gi (hgi : gi < P.vc.part.inputs.size),
      (frame[gi]'(hSz.symm ▸ hgi)).size * 2 = (P.vc.part.inputs[gi]'hgi).bytes) :
    (surfacesToBytes frame).length = P.L.totalInputBytes ∧
    ∀ (m : Arm64.Memory),
      m.readBytes (srvBssAddr P.L P.L.inBaseBssOff) P.L.totalInputBytes = surfacesToBytes frame →
      ∀ gi (hgi : gi < P.vc.part.inputs.size),
        let p := P.inLayout[gi]'(P.inLayout_len ▸ hgi)
        m.readBytes (srvBssAddr P.L p.1) p.2 = surfaceToBytes (frame[gi]'(hSz.symm ▸ hgi)) := by
  have hLenEq : frame.toList.length = P.inLayout.length := by rw [Array.length_toList, hSz, P.inLayout_len]
  have hAtLen : ∀ k (hk : k < frame.toList.length),
      (surfaceToBytes (frame.toList[k]'hk)).length = (P.inLayout[k]'(hLenEq ▸ hk)).2 := by
    intro k hk
    have hkIn : k < P.vc.part.inputs.size := by rw [Array.length_toList] at hk; omega
    have hsp := P.inLayout_spec k hkIn
    rw [surfaceToBytes_length, Nat.mul_comm, Array.getElem_toList, hsp.1]; exact hBytes k hkIn
  obtain ⟨hTotLen, hSlice⟩ := flatMap_surfaceToBytes_props frame.toList P.inLayout hLenEq hAtLen
  refine ⟨by rw [surfacesToBytes, hTotLen, P.totalInputBytes_eq], fun m hRd gi hgi => ?_⟩
  have hsp := P.inLayout_spec gi hgi
  have hgiL : gi < frame.toList.length := by rw [Array.length_toList]; omega
  have hFit : ((P.inLayout.take gi).map Prod.snd).sum + (P.inLayout[gi]'(P.inLayout_len ▸ hgi)).2 ≤
      P.L.totalInputBytes := by
    rw [P.totalInputBytes_eq]; exact sum_take_add_getElem_le P.inLayout gi (P.inLayout_len ▸ hgi)
  dsimp only
  rw [hsp.2.2.2, ← srvBssAddr_add]
  have hsub : m.readBytes (srvBssAddr P.L P.L.inBaseBssOff + BitVec.ofNat 64 ((P.inLayout.take gi).map Prod.snd).sum)
      (P.inLayout[gi]'(P.inLayout_len ▸ hgi)).2 =
      ((m.readBytes (srvBssAddr P.L P.L.inBaseBssOff) P.L.totalInputBytes).drop
        ((P.inLayout.take gi).map Prod.snd).sum).take (P.inLayout[gi]'(P.inLayout_len ▸ hgi)).2 := by
    apply List.ext_getElem
    · rw [readBytes_len, List.length_take, List.length_drop, readBytes_len]; omega
    · intro k hk1 hk2
      have hk : k < (P.inLayout[gi]'(P.inLayout_len ▸ hgi)).2 := by rw [readBytes_len] at hk1; exact hk1
      rw [readBytes_getElem _ _ _ k hk, List.getElem_take, List.getElem_drop,
          readBytes_getElem _ _ _ _ (by omega), bv64_add_add_ofNat]
  rw [hsub, hRd]
  simpa [surfacesToBytes, Array.getElem_toList] using hSlice gi hgiL

-- ============================================================================
-- 3. Response Writers (`send_resp_20`, `build_err_resp`, `slot_done`) & Readers
-- ============================================================================

private theorem srvMemOk_of_frame {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m m' : Arm64.Memory}
    (hmem : ServerMemOk P ctx m) (hf : MemFramePreserved m m') :
    ServerMemOk P ctx m' :=
  ⟨keepsFrozen_trans hmem.keepsFrozen hf.1,
   fun off hoff => by rw [hf.2.1]; exact hmem.bssPerm off hoff,
   fun off hoff => hf.2.2 _ (hmem.bssMeta off hoff)⟩

private theorem srvResp20Fetches {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m) :
    Resp20Fetches m 219 := fun k hk => by
  match k with
  | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23 =>
    exact fetch_serverStart_eq hmem (by decide) rfl
  | _ + 24 => omega

private theorem srvExecInv_after_resp20 {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {s s' : VaneState} {shmBase : BitVec 64}
    (hInv : ServerExecInv P ctx s P.L.numSlots shmBase)
    (hGap : SrvPackedGapsZero P s.cpu.mem)
    (hrun : s'.cpu.status = .Running) (hos : s'.cpu.os = s.cpu.os) (hdev : s'.dev = s.dev)
    (hf : MemFramePreserved s.cpu.mem s'.cpu.mem)
    (hout : ∀ a, (∀ j < 20, a ≠ srvBssAddr P.L P.L.reqBufBssOff + 32#64 + BitVec.ofNat 64 j) →
      s'.cpu.mem.read8 a = s.cpu.mem.read8 a)
    (hreg : CalleeSavedEq s s') :
    ServerExecInv P ctx s' P.L.numSlots shmBase ∧ SrvPackedGapsZero P s'.cpu.mem ∧
    (∀ k < P.L.shmLayout.totalSize, s'.cpu.mem.read8 (shmBase + BitVec.ofNat 64 k) = s.cpu.mem.read8 (shmBase + BitVec.ofNat 64 k)) := by
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hShmMapped' : ShmMappedOk P s'.cpu.mem shmBase P.L.shmLayout.totalSize := by
    rcases hInv.shmMapped with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1, h2, h3, fun off hoff => (hf.2.1 _).trans (h4 off hoff),
      fun off hoff => hf.2.2 _ (h5 off hoff), h6, h7⟩
  have hInv' : ServerExecInv P ctx s' P.L.numSlots shmBase := {
    running := hrun, memOk := srvMemOk_of_frame hInv.memOk hf, shmMapped := hShmMapped'
    shmState := hdev ▸ hInv.shmState, loadedLe := hInv.loadedLe
    x19_eq := (hreg 19#5 (by simp)).trans hInv.x19_eq
    x20_eq := (hreg 20#5 (by simp)).trans hInv.x20_eq
    x21_eq := (hreg 21#5 (by simp)).trans hInv.x21_eq
    x23_eq := (hreg 23#5 (by simp)).trans hInv.x23_eq
    x24_eq := (hreg 24#5 (by simp)).trans hInv.x24_eq
    x25_eq := (hreg 25#5 (by simp)).trans hInv.x25_eq
    x28_eq := (hreg 28#5 (by simp)).trans hInv.x28_eq
    stdioClosed0 := hos ▸ hInv.stdioClosed0, stdinQueueNil := hos ▸ hInv.stdinQueueNil
    fd0 := hos ▸ hInv.fd0, fd1 := hos ▸ hInv.fd1, fd3 := hos ▸ hInv.fd3
    aneOpen := hos ▸ hInv.aneOpen, fdsFree := hos ▸ hInv.fdsFree
    slotFdsMem := fun k hk => by
      rw [← hInv.slotFdsMem k hk]; apply read64_eq_of_read8; intro b hb
      rw [srvBssAddr_add]; exact hout _ fun j hj => by
        rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, srvBssAddr_add, srvBssAddr_add]
        exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)
    aneSlots := hdev ▸ hInv.aneSlots, dmabufsNone := hdev ▸ hInv.dmabufsNone
    fencesNone := hdev ▸ hInv.fencesNone, weightsNone := hdev ▸ hInv.weightsNone
    deviceFaultNone := hdev ▸ hInv.deviceFaultNone, loadsTotalEq := hdev ▸ hInv.loadsTotalEq
  }
  have hGap' : SrvPackedGapsZero P s'.cpu.mem := by
    apply srvPackedGapsZero_writeBelowInEnd P hGap; intro off hlo hhi
    exact hout _ fun j hj => by
      rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, srvBssAddr_add, srvBssAddr_add]
      exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)
  have hShmRd : ∀ k < P.L.shmLayout.totalSize,
      s'.cpu.mem.read8 (shmBase + BitVec.ofNat 64 k) = s.cpu.mem.read8 (shmBase + BitVec.ofNat 64 k) := fun k hk =>
    hout _ fun j hj => by
      rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, srvBssAddr_add, srvBssAddr_add]
      exact shm_bss_addr_ne hInv.shmMapped hk (by omega)
  exact ⟨hInv', hGap', hShmRd⟩

theorem srv_send_resp_20_run {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {s : VaneState} {tr : List VaneEffect} {respBytes : List (BitVec 8)}
    (hInv : ServerExecInv P ctx s P.L.numSlots shmBase)
    (hGap : SrvPackedGapsZero P s.cpu.mem)
    (hPc : s.cpu.pc = pcAt 240)
    (hx15 : s.cpu.readReg64 .x15 = srvBssAddr P.L P.L.reqBufBssOff)
    (hResp : s.cpu.mem.readBytes (srvBssAddr P.L (P.L.reqBufBssOff + 32)) 20 = respBytes)
    (hcont : ∀ s',
      ServerExecInv P ctx s' P.L.numSlots shmBase →
      SrvPackedGapsZero P s'.cpu.mem →
      s'.cpu.pc = pcAt 59 →
      s'.cpu.mem = s.cpu.mem →
      s'.cpu.os.fs = s.cpu.os.fs →
      s'.dev.ane = s.dev.ane →
      (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = respBytes ∧ stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  refine send_resp_20_core hInv.running hPc (srvResp20Fetches hInv.memOk) hx15
    fun sW hrunW hpcW hmemW hosW hdevW hx9W hx10W hx14W hcsW => ?_
  refine write_resp_loop_run (sW.dev.eintrBudget + 20) (written := 0) (rem := 20) (tail := respBytes)
    (Nat.le_refl _) (by omega) (by rw [hmemW]; simpa using hResp)
    (serverExecInv_of_unchanged hInv hrunW hmemW (by rw [hosW]) (by rw [hdevW]) hcsW) hpcW
    (by rw [hx9W]; exact srvBssAddr_add P.L P.L.reqBufBssOff 32) hx10W hx14W ?_
  intro s' hInv' hPc' hMem' hFs' hAne' ⟨ev, hTr', hOut', hErr'⟩
  have hMemEq : s'.cpu.mem = s.cpu.mem := hMem'.trans hmemW
  exact hcont s' hInv' (hMemEq ▸ hGap) hPc' hMemEq (hFs'.trans (by rw [hosW]))
    (hAne'.trans (by rw [hdevW])) ⟨ev, by rw [hTr', hosW], hOut', hErr'⟩

theorem srv_build_err_and_send_run {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {s : VaneState} {tr : List VaneEffect} {reqId : UInt64} {errCode : UInt32}
    (hInv : ServerExecInv P ctx s P.L.numSlots shmBase)
    (hGap : SrvPackedGapsZero P s.cpu.mem)
    (hPc : s.cpu.pc = pcAt 233)
    (hx11 : s.cpu.readReg64 .x11 = errCode.toBitVec.zeroExtend 64)
    (hReqId : s.cpu.mem.read64 (srvBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec)
    (hcont : ∀ s',
      ServerExecInv P ctx s' P.L.numSlots shmBase →
      SrvPackedGapsZero P s'.cpu.mem →
      s'.cpu.pc = pcAt 59 →
      s'.cpu.os.fs = s.cpu.os.fs →
      s'.dev.ane = s.dev.ane →
      shmUnchanged s s' →
      (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧
        stdoutBytesOfTrace ev = encodeErrResponse reqId errCode ∧ stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hB := srvBss_bounds P
  refine build_err_and_send_core (pcBase := 219) (reqBuf := srvBssAddr P.L P.L.reqBufBssOff)
    (reqId := reqId) (errCode := errCode) hInv.running hPc
    (fun _ hf => srvResp20Fetches (srvMemOk_of_frame hInv.memOk hf))
    hInv.x19_eq hx11 (srvCfg_read64_at hInv.memOk 15 (P.L.seg1Vaddr + P.L.reqBufBssOff))
    (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, srvBssAddr_add]; exact hInv.memOk.canRead_bss (by omega))
    (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, srvBssAddr_add]; exact hReqId)
    (by rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, srvBssAddr_add]; exact hInv.memOk.canWrite_bss (by omega))
    fun sW hrunW hpcW hosW hdevW hfrW houtW hrespW hx9W hx10W hx14W hcsW => ?_
  obtain ⟨hInvW, hGapW, hShmRdW⟩ := srvExecInv_after_resp20 hInv hGap hrunW hosW hdevW hfrW houtW hcsW
  refine write_resp_loop_run (sW.dev.eintrBudget + 20) (written := 0) (rem := 20)
    (tail := encodeErrResponse reqId errCode) (Nat.le_refl _) (by omega)
    (by rw [Nat.add_zero, ← srvBssAddr_add P.L P.L.reqBufBssOff 32]; exact hrespW)
    hInvW hpcW (by rw [hx9W]; exact srvBssAddr_add P.L P.L.reqBufBssOff 32) hx10W hx14W ?_
  intro s' hInv' hPc' hMem' hFs' hAne' ⟨ev, hTr', hOut', hErr'⟩
  have hShm' : shmUnchanged s s' := shmUnchanged_of_readBytes hInv hInv' fun k hk => by rw [hMem']; exact hShmRdW k hk
  exact hcont s' hInv' (hMem' ▸ hGapW) hPc' (hFs'.trans (by rw [hosW])) (hAne'.trans (by rw [hdevW]))
    hShm' ⟨ev, by rw [hTr', hosW], hOut', hErr'⟩

theorem srv_build_slot_done_and_send_run {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {s : VaneState} {tr : List VaneEffect} {reqId : UInt64} {shmSlotIdx : UInt32}
    (hInv : ServerExecInv P ctx s P.L.numSlots shmBase)
    (hGap : SrvPackedGapsZero P s.cpu.mem)
    (hPc : s.cpu.pc = pcAt 219)
    (hx15 : s.cpu.readReg64 .x15 = srvBssAddr P.L P.L.reqBufBssOff)
    (hx9 : s.cpu.readReg64 .x9 = shmSlotIdx.toBitVec.zeroExtend 64)
    (hReqId : s.cpu.mem.read64 (srvBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec)
    (hcont : ∀ s',
      ServerExecInv P ctx s' P.L.numSlots shmBase →
      SrvPackedGapsZero P s'.cpu.mem →
      s'.cpu.pc = pcAt 59 →
      s'.cpu.os.fs = s.cpu.os.fs →
      s'.dev.ane = s.dev.ane →
      shmUnchanged s s' →
      (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧
        stdoutBytesOfTrace ev = encodeVaneResponse (.slotDone reqId shmSlotIdx) ∧ stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hB := srvBss_bounds P
  refine build_slot_done_and_send_core (pcBase := 219) (reqBuf := srvBssAddr P.L P.L.reqBufBssOff)
    (reqId := reqId) (shmSlotIdx := shmSlotIdx) hInv.running hPc
    (fun _ hf => srvResp20Fetches (srvMemOk_of_frame hInv.memOk hf)) hx15 hx9
    (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, srvBssAddr_add]; exact hInv.memOk.canRead_bss (by omega))
    (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, srvBssAddr_add]; exact hReqId)
    (by rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, srvBssAddr_add]; exact hInv.memOk.canWrite_bss (by omega))
    fun sW hrunW hpcW hosW hdevW hfrW houtW hrespW hx9W hx10W hx14W hcsW => ?_
  obtain ⟨hInvW, hGapW, hShmRdW⟩ := srvExecInv_after_resp20 hInv hGap hrunW hosW hdevW hfrW houtW hcsW
  refine write_resp_loop_run (sW.dev.eintrBudget + 20) (written := 0) (rem := 20)
    (tail := encodeVaneResponse (.slotDone reqId shmSlotIdx)) (Nat.le_refl _) (by omega)
    (by rw [Nat.add_zero, ← srvBssAddr_add P.L P.L.reqBufBssOff 32]; exact hrespW)
    hInvW hpcW (by rw [hx9W]; exact srvBssAddr_add P.L P.L.reqBufBssOff 32) hx10W hx14W ?_
  intro s' hInv' hPc' hMem' hFs' hAne' ⟨ev, hTr', hOut', hErr'⟩
  have hShm' : shmUnchanged s s' := shmUnchanged_of_readBytes hInv hInv' fun k hk => by rw [hMem']; exact hShmRdW k hk
  exact hcont s' hInv' (hMem' ▸ hGapW) hPc' (hFs'.trans (by rw [hosW])) (hAne'.trans (by rw [hdevW]))
    hShm' ⟨ev, by rw [hTr', hosW], hOut', hErr'⟩

theorem srv_read_hdr_from_59 {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {s : VaneState} {tr : List VaneEffect} {hdr : VanePacketHeader} {rest : List (BitVec 8)}
    (hInv : ServerExecInv P ctx s P.L.numSlots shmBase)
    (hGap : SrvPackedGapsZero P s.cpu.mem)
    (hPc : s.cpu.pc = pcAt 59)
    (hUnread : s.cpu.os.fs.unreadStdin = encodePacketHeader hdr ++ rest)
    (hcont : ∀ s81,
      ServerExecInv P ctx s81 P.L.numSlots shmBase →
      SrvPackedGapsZero P s81.cpu.mem →
      s81.cpu.pc = pcAt 81 →
      s81.cpu.readReg64 .x15 = srvBssAddr P.L P.L.reqBufBssOff →
      s81.cpu.mem.read32 (srvBssAddr P.L P.L.reqBufBssOff) = hdr.tag.toBitVec →
      s81.cpu.mem.read64 (srvBssAddr P.L (P.L.reqBufBssOff + 8)) = hdr.reqId.toBitVec →
      s81.cpu.os.fs.stdin.drop s81.cpu.os.fs.stdinPos = rest →
      s81.dev.ane = s.dev.ane →
      shmUnchanged s s81 →
      (∃ ev, s81.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace target done s81 tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hDrop : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = encodePacketHeader hdr ++ rest := by
    rw [← unreadStdin_eq_drop hInv.stdinQueueNil, hUnread]
  refine req_hdr_setup_core hInv.running hPc hInv.x19_eq
    (srvCfg_read64_at hInv.memOk 15 (P.L.seg1Vaddr + P.L.reqBufBssOff))
    (fetch_serverStart_eq hInv.memOk (idx := 59) (by decide) rfl)
    (fetch_serverStart_eq hInv.memOk (idx := 60) (by decide) rfl)
    (fetch_serverStart_eq hInv.memOk (idx := 61) (by decide) rfl)
    (fetch_serverStart_eq hInv.memOk (idx := 62) (by decide) rfl)
    (fetch_serverStart_eq hInv.memOk (idx := 63) (by decide) rfl)
    fun sPre hrunP hpcP hmemP hosP hdevP hx15P hx9P hx10P hx11P hx14P hcsP => ?_
  refine read_hdr_loop_full (sPre.dev.eintrBudget + 16) (got := 0) (rem := 16)
    (chunk := encodePacketHeader hdr) (rest := rest) (Nat.le_refl _) (by omega) (encodePacketHeader_len hdr)
    (serverExecInv_of_unchanged hInv hrunP hmemP (by rw [hosP]) (by rw [hdevP]) hcsP)
    hpcP hx15P hx9P hx10P hx11P hx14P (by rw [hosP]; exact hDrop) ?_
  intro s81 hInv81 hPc81 hx15_81 hRb81 hPres81 hDrop81 hAne81 ⟨ev, hTr81, hOut81, hErr81⟩
  obtain ⟨hTag, hReqId⟩ := readBytes16_parts (by simpa [Nat.add_zero] using hRb81)
  rw [srvBssAddr_add] at hReqId
  have hGap81 : SrvPackedGapsZero P s81.cpu.mem := by
    apply srvPackedGapsZero_writeBelowInEnd P hGap; intro off hlo hhi
    rw [hPres81 (srvBssAddr P.L off) (fun k hk => bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)), hmemP]
  have hShm81 : shmUnchanged s s81 := shmUnchanged_of_readBytes hInv hInv81 fun k hk => by
    rw [hPres81 (shmBase + BitVec.ofNat 64 k) (fun j hj => shm_bss_addr_ne hInv.shmMapped hk (by omega)), hmemP]
  exact hcont s81 hInv81 hGap81 hPc81 hx15_81 hTag hReqId hDrop81
    (hAne81.trans (by rw [hdevP])) hShm81 ⟨ev, by rw [hTr81, hosP], hOut81, hErr81⟩

theorem srv_read_payload_from_81 {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {s81 : VaneState} {tr : List VaneEffect} {reqId : UInt64} {shmSlotIdx : UInt32} {trailing : List (BitVec 8)}
    (hInv : ServerExecInv P ctx s81 P.L.numSlots shmBase)
    (hGap : SrvPackedGapsZero P s81.cpu.mem)
    (hPc : s81.cpu.pc = pcAt 81)
    (hx15 : s81.cpu.readReg64 .x15 = srvBssAddr P.L P.L.reqBufBssOff)
    (hTag : s81.cpu.mem.read32 (srvBssAddr P.L P.L.reqBufBssOff) = TAG_RUN_SLOT.toBitVec)
    (hReqId : s81.cpu.mem.read64 (srvBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec)
    (hDrop : s81.cpu.os.fs.stdin.drop s81.cpu.os.fs.stdinPos = encodeU32LE shmSlotIdx ++ trailing)
    (hcont : ∀ s100,
      ServerExecInv P ctx s100 P.L.numSlots shmBase →
      SrvPackedGapsZero P s100.cpu.mem →
      s100.cpu.pc = pcAt 100 →
      s100.cpu.readReg64 .x15 = srvBssAddr P.L P.L.reqBufBssOff →
      s100.cpu.mem.read64 (srvBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec →
      s100.cpu.mem.read32 (srvBssAddr P.L (P.L.reqBufBssOff + 16)) = shmSlotIdx.toBitVec →
      s100.cpu.os.fs.stdin.drop s100.cpu.os.fs.stdinPos = trailing →
      s100.dev.ane = s81.dev.ane →
      shmUnchanged s81 s100 →
      (∃ ev, s100.cpu.os.trace = s81.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
      VaneServerStepReachesTrace target done s100 tr) :
    VaneServerStepReachesTrace target done s81 tr := by
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  refine req_payload_setup_core hInv.running hPc hx15 (hInv.memOk.canRead_bss (by omega)) hTag
    (fetch_serverStart_eq hInv.memOk (idx := 81) (by decide) rfl)
    (fetch_serverStart_eq hInv.memOk (idx := 82) (by decide) rfl)
    (fetch_serverStart_eq hInv.memOk (idx := 83) (by decide) rfl)
    (fetch_serverStart_eq hInv.memOk (idx := 84) (by decide) rfl)
    (fetch_serverStart_eq hInv.memOk (idx := 85) (by decide) rfl)
    (fetch_serverStart_eq hInv.memOk (idx := 86) (by decide) rfl)
    fun s87 hrun87 hpc87 hmem87 hos87 hdev87 hx15_87 hx9_87 hx10_87 hx14_87 hcs87 => ?_
  refine read_payload_loop_full (s87.dev.eintrBudget + 4) (got := 0) (rem := 4)
    (chunk := encodeU32LE shmSlotIdx) (rest := trailing) (Nat.le_refl _) (by omega) (encodeU32LE_len shmSlotIdx)
    (serverExecInv_of_unchanged hInv hrun87 hmem87 (by rw [hos87]) (by rw [hdev87]) hcs87)
    hpc87 hx15_87 (by rw [hx9_87]; exact srvBssAddr_add P.L P.L.reqBufBssOff 16) hx10_87 hx14_87
    (by rw [hos87]; exact hDrop) ?_
  intro s100 hInv100 hPc100 hx15_100 hRb100 hPres100 hDrop100 hAne100 ⟨ev, hTr100, hOut100, hErr100⟩
  have hSlot32 : s100.cpu.mem.read32 (srvBssAddr P.L (P.L.reqBufBssOff + 16)) = shmSlotIdx.toBitVec :=
    Vane.Proofs.Elf.Core.OnnxFramingComb.read32_of_encodeU32LE (by simpa [Nat.add_zero] using hRb100)
  have hReqId100 : s100.cpu.mem.read64 (srvBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec := by
    rw [← hReqId]; apply read64_eq_of_read8; intro b hb
    rw [srvBssAddr_add, hPres100 (srvBssAddr P.L (P.L.reqBufBssOff + 8 + b))
      (fun k hk => bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)), hmem87]
  have hGap100 : SrvPackedGapsZero P s100.cpu.mem := by
    apply srvPackedGapsZero_writeBelowInEnd P hGap; intro off hlo hhi
    rw [hPres100 (srvBssAddr P.L off) (fun k hk => bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)), hmem87]
  have hShm100 : shmUnchanged s81 s100 := shmUnchanged_of_readBytes hInv hInv100 fun k hk => by
    rw [hPres100 (shmBase + BitVec.ofNat 64 k) (fun j hj => shm_bss_addr_ne hInv.shmMapped hk (by omega)), hmem87]
  exact hcont s100 hInv100 hGap100 hPc100 hx15_100 hReqId100 hSlot32 hDrop100
    (hAne100.trans (by rw [hdev87])) hShm100 ⟨ev, by rw [hTr100, hos87], hOut100, hErr100⟩

end Vane.Proofs.Elf.ServerResp
