module

public import Vane.Proofs.Elf.Server.StartupShutdown
public import Vane.Proofs.Elf.Server.ExecLoops
import Vane.Proofs.Elf.Server.Resp
import all Vane.Proofs.Elf.Server.StartupShutdown
import Vane.Proofs.Elf.Server.LoadLoop
import Vane.Proofs.Elf.ServerStepComb

public section

/-!
# Persistent `VaneServer` Per-Request `Responsive` Proof (`Vane.Proofs.Elf.ServerRequest`)

Proves **Clause (3)** of `S_vaneServer_e2e_sound` (`srv_responsive`): from any state satisfying
`ServerInv P () s tr` at `req_loop` (`pcAt 59`), every valid `OnnxServerReq` followed by
arbitrary `trailing` bytes is handled under arbitrary short `read`/`write` splits and finite
`-EINTR` interruptions.
-/

namespace Vane.Proofs.Elf.ServerRequest

open AsmCore
open AsmCore.Process
open Arm64
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerLayout
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.ServerLoadLoop
open Vane.Proofs.Elf.ServerShmGuard
open Vane.Proofs.Elf.ServerExecLoops
open Vane.Proofs.Elf.ServerStartupShutdown
open Vane.Proofs.Elf.ServerResp

private theorem execOnly_counts {extra : List VaneEffect}
    (h : ∀ e ∈ extra, ∃ fd ins, e = .ane (.aneExec fd ins)) :
    aneOpenCount extra = 0 ∧ aneLoadCount extra = 0 ∧ aneCloseCount extra = 0 ∧ accelExecCount extra = extra.length := by
  induction extra with
  | nil => simp [aneOpenCount, aneLoadCount, aneCloseCount, accelExecCount]
  | cons e rest ih =>
    rcases h e (by simp) with ⟨fd, ins, rfl⟩
    rcases ih (fun e' he' => h e' (by simp [he'])) with ⟨h1, h2, h3, h4⟩
    simp [aneOpenCount, aneLoadCount, aneCloseCount, accelExecCount, h1, h2, h3, h4]; omega

private theorem readShmSlice_eq_of_shmUnchanged {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {s0 s1 : VaneState} {shmBase : BitVec 64}
    (h0 : ServerExecInv P ctx s0 P.L.numSlots shmBase)
    (h1 : ServerExecInv P ctx s1 P.L.numSlots shmBase)
    (hu : shmUnchanged s0 s1)
    {shmSlotIdx off len : Nat} (hslot : shmSlotIdx < P.L.shmLayout.numSlots)
    (hfit : shmSlotIdx * P.L.shmLayout.slotStride + off + len ≤ P.L.shmLayout.totalSize) :
    readShmSlice s1 P.L.shmLayout shmSlotIdx off len = readShmSlice s0 P.L.shmLayout shmSlotIdx off len := by
  rcases h0.shmState with ⟨shm0, hshm0, _, htot0, _, _, hmB0, hmL0, _⟩
  rcases h1.shmState with ⟨shm1, hshm1, _, htot1, _, _, hmB1, hmL1, _⟩
  unfold shmUnchanged readShmRegion at hu
  rw [hshm0, hshm1] at hu; dsimp only [] at hu
  rw [htot0, htot1, hmB0, hmB1, hmL0, hmL1] at hu
  have hcr0 := h0.shmMapped.canRead_shm (off := 0) (len := P.L.shmLayout.totalSize) (by omega)
  have hcr1 := h1.shmMapped.canRead_shm (off := 0) (len := P.L.shmLayout.totalSize) (by omega)
  simp only [Nat.zero_add, gt_iff_lt, Nat.lt_irrefl, ↓reduceIte, Nat.le_refl, decide_true, Bool.true_and,
    hcr0, hcr1, Option.some.injEq] at hu
  have hSub : s1.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (shmSlotIdx * P.L.shmLayout.slotStride + off)) len =
      s0.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (shmSlotIdx * P.L.shmLayout.slotStride + off)) len := by
    apply readBytes_eq_of_read8; intro k hk
    have hget := congrArg (fun l => l[shmSlotIdx * P.L.shmLayout.slotStride + off + k]?) hu
    rw [List.getElem?_eq_getElem (by rw [readBytes_len]; omega),
        List.getElem?_eq_getElem (by rw [readBytes_len]; omega), Option.some.injEq,
        readBytes_getElem _ _ _ _ (by omega), readBytes_getElem _ _ _ _ (by omega)] at hget
    simpa [bv64_add_add_ofNat] using hget
  unfold readShmSlice readShmRegion
  rw [hshm0, hshm1]; dsimp only []
  rw [htot0, htot1, hmB0, hmB1, hmL0, hmL1]
  have hcrS0 := h0.shmMapped.canRead_shm hfit
  have hcrS1 := h1.shmMapped.canRead_shm hfit
  simp only [hslot, ↓reduceIte, gt_iff_lt, show ¬(P.L.shmLayout.totalSize < shmSlotIdx * P.L.shmLayout.slotStride + off + len) by omega,
    hfit, decide_true, Bool.true_and, hcrS0, hcrS1, hSub]

private theorem otherShmSlotsUnchanged_of_shmUnchanged {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {s0 s1 : VaneState} {shmBase : BitVec 64}
    (h0 : ServerExecInv P ctx s0 P.L.numSlots shmBase)
    (h1 : ServerExecInv P ctx s1 P.L.numSlots shmBase)
    (hu : shmUnchanged s0 s1) (activeSlot : Nat) :
    otherShmSlotsUnchanged s0 s1 P.L.shmLayout activeSlot := by
  intro j hj _
  have hWf := P.L.shmLayout_wf
  have hfit : j * P.L.shmLayout.slotStride + 0 + P.L.shmLayout.slotStride ≤ P.L.shmLayout.totalSize := by
    have h1' : (j + 1) * P.L.shmLayout.slotStride ≤ P.L.shmLayout.numSlots * P.L.shmLayout.slotStride :=
      Nat.mul_le_mul_right _ (by omega)
    have h2' := hWf.2.2.2.2.2.2.1
    rw [Nat.add_mul, Nat.one_mul] at h1'; omega
  exact readShmSlice_eq_of_shmUnchanged h0 h1 hu hj hfit

private theorem otherShmSlotsUnchanged_trans {lay : ShmSlotLayout} {s0 s1 s2 : VaneState} {activeSlot : Nat}
    (h1 : otherShmSlotsUnchanged s0 s1 lay activeSlot)
    (h2 : otherShmSlotsUnchanged s1 s2 lay activeSlot) :
    otherShmSlotsUnchanged s0 s2 lay activeSlot :=
  fun j hj hne => (h2 j hj hne).trans (h1 j hj hne)

/-- **Clause (3)** of `S_vaneServer_e2e_sound`: per-request `Responsive` streaming at `ServerInv`. -/
theorem srv_responsive {target : TaskStream.Target} {rawOnnx : ByteArray} {opts : CompileOnnxOpts}
    {chain buf srv} (P : CompiledServerPlan chain buf srv)
    (hWitness : ∀ frame,
      ValidOnnxInputs rawOnnx opts frame →
      FramePreconditionsOk P.L.reqNonNaN P.L.reqNeNorm frame →
      ∃ outSurfs,
        evalOnnxBytes rawOnnx opts frame = .ok outSurfs ∧
        Nonempty (SrvFrameExecWitness P frame outSurfs) ∧
        ∃ hSz : frame.size = P.vc.part.inputs.size,
          ∀ gi (hgi : gi < P.vc.part.inputs.size),
            (frame[gi]'(hSz.symm ▸ hgi)).size * 2 = (P.vc.part.inputs[gi]'hgi).bytes)
    (σ : Unit) (s : VaneState) (tr : List VaneEffect) :
    AsmCore.Process.Responsive (vaneServerMachine target) ()
      (Request := OnnxServerReq × List (BitVec 8))
      (requestReady := fun s0 tr0 (req, trailing) =>
        ServerInv P σ s0 tr0 ∧
        s0.cpu.status = .Running ∧
        validOnnxServerReq rawOnnx opts P.L.shmLayout σ req ∧
        s0.cpu.os.fs.unreadStdin = encodeOnnxServerReq req ++ trailing ∧
        onnxServerShmPre P.L.shmLayout σ req s0)
      (requestHandled := fun s0 tr0 (req, trailing) s1 tr1 =>
        s1.cpu.status = .Running ∧
        s1.cpu.os.fs.unreadStdin = trailing ∧
        stderrDelta s0.cpu.os s1.cpu.os = [] ∧
        aneLoadCount (tr1.drop tr0.length) = 0 ∧
        match onnxServerSpecStep P.L.reqNonNaN P.L.reqNeNorm P.L.numSlots σ req with
        | .ok σ' resp expectedExecs =>
          ServerInv P σ' s1 tr1 ∧
          stdoutDelta s0.cpu.os s1.cpu.os = encodeVaneResponse resp ∧
          accelExecCount (tr1.drop tr0.length) = expectedExecs ∧
          onnxServerShmPost rawOnnx opts P.L.shmLayout σ req resp s0 s1
        | .reject errCode =>
          ServerInv P σ s1 tr1 ∧
          stdoutDelta s0.cpu.os s1.cpu.os = encodeErrResponse (OnnxServerReq.reqId req) errCode ∧
          accelExecCount (tr1.drop tr0.length) = 0 ∧
          shmUnchanged s0 s1)
      s tr := by
  rintro ⟨req, trailing⟩ ⟨hInvS, _hRun, hValidReq, hUnread, hShmPre⟩
  rcases hInvS with ⟨ctx, shmBase, hExec, hGap, hPc, hOpenCnt, hCloseCnt, hSlotsOut⟩
  have hB := srvBss_bounds P; have hShmF := srvShmLayout_fields P; have hWf := P.L.shmLayout_wf
  have hFinishErr : ∀ {s' : VaneState} {errCode : UInt32} {ev : List TraceEvent},
      onnxServerSpecStep P.L.reqNonNaN P.L.reqNeNorm P.L.numSlots σ req = .reject errCode →
      ServerExecInv P ctx s' P.L.numSlots shmBase →
      SrvPackedGapsZero P s'.cpu.mem →
      s'.cpu.pc = pcAt 59 →
      s'.cpu.os.fs.stdin.drop s'.cpu.os.fs.stdinPos = trailing →
      s'.dev.ane = s.dev.ane →
      shmUnchanged s s' →
      s'.cpu.os.trace = s.cpu.os.trace ++ ev →
      stdoutBytesOfTrace ev = encodeErrResponse (OnnxServerReq.reqId req) errCode →
      stderrBytesOfTrace ev = [] →
      VaneServerStepReachesTrace target
        (fun s1 tr1 =>
          s1.cpu.status = .Running ∧ s1.cpu.os.fs.unreadStdin = trailing ∧
          stderrDelta s.cpu.os s1.cpu.os = [] ∧ aneLoadCount (tr1.drop tr.length) = 0 ∧
          match onnxServerSpecStep P.L.reqNonNaN P.L.reqNeNorm P.L.numSlots σ req with
          | .ok σ' resp expectedExecs =>
            ServerInv P σ' s1 tr1 ∧ stdoutDelta s.cpu.os s1.cpu.os = encodeVaneResponse resp ∧
            accelExecCount (tr1.drop tr.length) = expectedExecs ∧
            onnxServerShmPost rawOnnx opts P.L.shmLayout σ req resp s s1
          | .reject ec =>
            ServerInv P σ s1 tr1 ∧ stdoutDelta s.cpu.os s1.cpu.os = encodeErrResponse (OnnxServerReq.reqId req) ec ∧
            accelExecCount (tr1.drop tr.length) = 0 ∧ shmUnchanged s s1)
        s' tr := by
    intro s' errCode ev hStep hInv' hGap' hPc' hDrop' hAne' hShm' hTr' hOut' hErr'
    have hD := stdoutStderrDelta_of_append hTr'
    apply srv_reaches_refl
    refine ⟨hInv'.running, by rw [unreadStdin_eq_drop hInv'.stdinQueueNil, hDrop'],
      by simpa [hErr'] using hD.2, by simp [aneLoadCount], ?_⟩
    rw [hStep]
    exact ⟨⟨ctx, shmBase, hInv', hGap', hPc', hOpenCnt, hCloseCnt, fun fd hf => by rw [hAne']; exact hSlotsOut fd hf⟩,
      by simpa [hOut'] using hD.1, by simp [accelExecCount], hShm'⟩
  cases req with
  | badTag hdr =>
    have hTagNe : hdr.tag ≠ TAG_RUN_SLOT := hValidReq
    refine srv_read_hdr_from_59 (hdr := hdr) (rest := trailing) hExec hGap hPc hUnread ?_
    intro s81 hInv81 hGap81 hPc81 hx15_81 hTag81 hReqId81 hDrop81 hAne81 hShm81 ⟨ev1, hTr81, hOut81, hErr81⟩
    have hNe1 : (hdr.tag.toBitVec.zeroExtend 64 == 1#64) = false := beq_false_of_ne fun heq => hTagNe (by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      have h1 := congrArg BitVec.toNat heq; simpa [TAG_RUN_SLOT] using h1)
    refine ss_ldr32 81 .x9 .x15 0#64 (srvBssAddr P.L P.L.reqBufBssOff) hdr.tag.toBitVec
      hInv81.running hPc81 hInv81.memOk (by rw [hx15_81, BitVec.add_zero]) (hInv81.memOk.canRead_bss (by omega)) hTag81 ?_
    refine ss_cmpImm 82 .x9 1#12 false hInv81.running rfl hInv81.memOk ?_
    refine ss_bCond_true 83 232 .NE 0x254#64 hInv81.running rfl hInv81.memOk
      (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
            show (9#5 == 31#5) = false by decide, show (9#5 == 9#5) = true by decide,
            Bool.false_eq_true, ↓reduceIte, show BitVec.zeroExtend 64 1#12 = 1#64 by decide]
          rw [(condHolds_after_cmp64 _ _).2.1]; simp [bne, hNe1]) ?_
    refine ss_movz 232 .x11 5#16 0 5#64 hInv81.running rfl hInv81.memOk ?_
    apply srv_with_state; intro s233 hs233
    have h233_inv : ServerExecInv P ctx s233 P.L.numSlots shmBase :=
      serverExecInv_of_unchanged hInv81 (by rw [hs233]; exact hInv81.running) (by rw [hs233]; rfl) (by rw [hs233]; rfl)
        (by rw [hs233]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs233, readReg64_writeReg64_gpr])
    refine srv_build_err_and_send_run (reqId := hdr.reqId) (errCode := ERR_BAD_TAG)
      h233_inv (by rw [hs233]; exact hGap81) (by rw [hs233]; rfl)
      (by rw [hs233]; simp [readReg64_writeReg64_gpr]; rfl) (by rw [hs233]; exact hReqId81) ?_
    intro s' hInv' hGap' hPc' hFs' hAne' hShm' ⟨ev2, hTr', hOut', hErr'⟩
    exact hFinishErr (errCode := ERR_BAD_TAG) (ev := ev1 ++ ev2) rfl hInv' hGap' hPc'
      (by rw [hFs', hs233]; exact hDrop81) (hAne'.trans (by rw [hs233]; exact hAne81))
      (srv_shmUnchanged_trans hExec hInv81 hInv' hShm81 (srv_shmUnchanged_trans hInv81 h233_inv hInv'
        (shmUnchanged_of_readBytes hInv81 h233_inv fun _ _ => by rw [hs233]; rfl) hShm'))
      (by rw [hTr', hs233]; change s81.cpu.os.trace ++ ev2 = _; rw [hTr81, List.append_assoc])
      (by rw [stdoutBytesOfTrace_append, hOut81, hOut']; rfl)
      (by rw [stderrBytesOfTrace_append, hErr81, hErr']; rfl)
  | badSlot reqId shmSlotIdx =>
    have hSlotGe2 : 2 ≤ shmSlotIdx.toNat := by simpa [validOnnxServerReq, hShmF.1] using hValidReq
    have hEnc : encodeOnnxServerReq (.badSlot reqId shmSlotIdx) ++ trailing =
        encodePacketHeader { tag := TAG_RUN_SLOT, reqId := reqId } ++ (encodeU32LE shmSlotIdx ++ trailing) := by
      simp [encodeOnnxServerReq, encodeVaneRequest, List.append_assoc]
    refine srv_read_hdr_from_59 (hdr := { tag := TAG_RUN_SLOT, reqId := reqId }) (rest := encodeU32LE shmSlotIdx ++ trailing)
      hExec hGap hPc (hEnc ▸ hUnread) ?_
    intro s81 hInv81 hGap81 hPc81 hx15_81 hTag81 hReqId81 hDrop81 hAne81 hShm81 ⟨ev1, hTr81, hOut81, hErr81⟩
    refine srv_read_payload_from_81 (reqId := reqId) (shmSlotIdx := shmSlotIdx) (trailing := trailing)
      hInv81 hGap81 hPc81 hx15_81 hTag81 hReqId81 hDrop81 ?_
    intro s100 hInv100 hGap100 hPc100 hx15_100 hReqId100 hSlot100 hDrop100 hAne100 hShm100 ⟨ev2, hTr100, hOut100, hErr100⟩
    have hCS : ConditionHolds .CS (AddWithCarry64 (shmSlotIdx.toBitVec.zeroExtend 64) (~~~2#64) true).2 = true := by
      rw [(condHolds_after_cmp64 _ _).2.2.1]
      have hze : (shmSlotIdx.toBitVec.zeroExtend 64).toNat = shmSlotIdx.toNat := by
        have hlt : shmSlotIdx.toBitVec.toNat < 2 ^ 64 := Nat.lt_trans shmSlotIdx.toBitVec.isLt (by decide)
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]; rfl
      rw [hze]; simp only [BitVec.toNat_ofNat, decide_eq_true_eq]; omega
    refine ss_ldr32 100 .x9 .x15 0x10#64 (srvBssAddr P.L (P.L.reqBufBssOff + 16)) shmSlotIdx.toBitVec
      hInv100.running hPc100 hInv100.memOk (by rw [hx15_100]; exact srvBssAddr_add P.L P.L.reqBufBssOff 16)
      (hInv100.memOk.canRead_bss (by omega)) hSlot100 ?_
    refine ss_cmpImm 101 .x9 2#12 false hInv100.running rfl hInv100.memOk ?_
    refine ss_bCond_true 102 230 .CS 0x200#64 hInv100.running rfl hInv100.memOk
      (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
            Bool.false_eq_true, ↓reduceIte, show (9#5 == 31#5) = false by decide,
            show (9#5 == 9#5) = true by decide, show BitVec.zeroExtend 64 2#12 = 2#64 by decide]; exact hCS) ?_
    refine ss_movz 230 .x11 3#16 0 3#64 hInv100.running rfl hInv100.memOk ?_
    refine ss_b 231 233 0x8#64 hInv100.running rfl hInv100.memOk ?_
    apply srv_with_state; intro s233 hs233
    have h233_inv : ServerExecInv P ctx s233 P.L.numSlots shmBase :=
      serverExecInv_of_unchanged hInv100 (by rw [hs233]; exact hInv100.running) (by rw [hs233]; rfl) (by rw [hs233]; rfl)
        (by rw [hs233]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs233, readReg64_writeReg64_gpr])
    refine srv_build_err_and_send_run (reqId := reqId) (errCode := ERR_BAD_SLOT)
      h233_inv (by rw [hs233]; exact hGap100) (by rw [hs233]; rfl)
      (by rw [hs233]; simp [readReg64_writeReg64_gpr]; rfl) (by rw [hs233]; exact hReqId100) ?_
    intro s' hInv' hGap' hPc' hFs' hAne' hShm' ⟨ev3, hTr', hOut', hErr'⟩
    have hShmS100 : shmUnchanged s s100 := srv_shmUnchanged_trans hExec hInv81 hInv100 hShm81 hShm100
    exact hFinishErr (errCode := ERR_BAD_SLOT) (ev := ev1 ++ ev2 ++ ev3) rfl hInv' hGap' hPc'
      (by rw [hFs', hs233]; exact hDrop100) (hAne'.trans (by rw [hs233]; exact hAne100.trans hAne81))
      (srv_shmUnchanged_trans hExec hInv100 hInv' hShmS100 (srv_shmUnchanged_trans hInv100 h233_inv hInv'
        (shmUnchanged_of_readBytes hInv100 h233_inv fun _ _ => by rw [hs233]; rfl) hShm'))
      (by rw [hTr', hs233]; change s100.cpu.os.trace ++ ev3 = _; rw [hTr100, hTr81]; simp [List.append_assoc])
      (by rw [stdoutBytesOfTrace_append, stdoutBytesOfTrace_append, hOut81, hOut100, hOut']; rfl)
      (by rw [stderrBytesOfTrace_append, stderrBytesOfTrace_append, hErr81, hErr100, hErr']; rfl)
  | runSlot reqId shmSlotIdx frame =>
    rcases hValidReq with ⟨hSlotLtN, hValidFrame, _hFrameBytesLen⟩
    have hSlotLt2 : shmSlotIdx.toNat < 2 := by rw [hShmF.1] at hSlotLtN; exact hSlotLtN
    have hEnc : encodeOnnxServerReq (.runSlot reqId shmSlotIdx frame) ++ trailing =
        encodePacketHeader { tag := TAG_RUN_SLOT, reqId := reqId } ++ (encodeU32LE shmSlotIdx ++ trailing) := by
      simp [encodeOnnxServerReq, encodeVaneRequest, List.append_assoc]
    refine srv_read_hdr_from_59 (hdr := { tag := TAG_RUN_SLOT, reqId := reqId }) (rest := encodeU32LE shmSlotIdx ++ trailing)
      hExec hGap hPc (hEnc ▸ hUnread) ?_
    intro s81 hInv81 hGap81 hPc81 hx15_81 hTag81 hReqId81 hDrop81 hAne81 hShm81 ⟨ev1, hTr81, hOut81, hErr81⟩
    refine srv_read_payload_from_81 (reqId := reqId) (shmSlotIdx := shmSlotIdx) (trailing := trailing)
      hInv81 hGap81 hPc81 hx15_81 hTag81 hReqId81 hDrop81 ?_
    intro s100 hInv100 hGap100 hPc100 hx15_100 hReqId100 hSlot100 hDrop100 hAne100 hShm100 ⟨ev2, hTr100, hOut100, hErr100⟩
    have hShmS100 : shmUnchanged s s100 := srv_shmUnchanged_trans hExec hInv81 hInv100 hShm81 hShm100
    have hTrS100 : s100.cpu.os.trace = s.cpu.os.trace ++ (ev1 ++ ev2) := by rw [hTr100, hTr81, List.append_assoc]
    have hOutS100 : stdoutBytesOfTrace (ev1 ++ ev2) = [] := by rw [stdoutBytesOfTrace_append, hOut81, hOut100]; rfl
    have hErrS100 : stderrBytesOfTrace (ev1 ++ ev2) = [] := by rw [stderrBytesOfTrace_append, hErr81, hErr100]; rfl
    have hAneS100 : s100.dev.ane = s.dev.ane := hAne100.trans hAne81
    have hCSFalse : ConditionHolds .CS (AddWithCarry64 (shmSlotIdx.toBitVec.zeroExtend 64) (~~~2#64) true).2 = false := by
      rw [(condHolds_after_cmp64 _ _).2.2.1]
      have hze : (shmSlotIdx.toBitVec.zeroExtend 64).toNat = shmSlotIdx.toNat := by
        have hlt : shmSlotIdx.toBitVec.toNat < 2 ^ 64 := Nat.lt_trans shmSlotIdx.toBitVec.isLt (by decide)
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]; rfl
      rw [hze]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
    refine ss_ldr32 100 .x9 .x15 0x10#64 (srvBssAddr P.L (P.L.reqBufBssOff + 16)) shmSlotIdx.toBitVec
      hInv100.running hPc100 hInv100.memOk (by rw [hx15_100]; exact srvBssAddr_add P.L P.L.reqBufBssOff 16)
      (hInv100.memOk.canRead_bss (by omega)) hSlot100 ?_
    refine ss_cmpImm 101 .x9 2#12 false hInv100.running rfl hInv100.memOk ?_
    refine ss_bCond_false 102 .CS 0x200#64 hInv100.running rfl hInv100.memOk
      (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
            Bool.false_eq_true, ↓reduceIte, show (9#5 == 31#5) = false by decide,
            show (9#5 == 9#5) = true by decide, show BitVec.zeroExtend 64 2#12 = 2#64 by decide]; exact hCSFalse) ?_
    refine ss_movReg 103 .x15 .x28 shmBase hInv100.running rfl hInv100.memOk
      (by simp [readReg64_writeReg64_gpr, hInv100.x28_eq]) ?_
    let inPtr : BitVec 64 := shmBase + BitVec.ofNat 64 (shmSlotIdx.toNat * P.L.shmLayout.slotStride)
    have hFrom107 : ∀ s107 : VaneState,
        ServerExecInv P ctx s107 P.L.numSlots shmBase →
        s107.cpu.pc = pcAt 107 →
        s107.cpu.mem = s100.cpu.mem →
        s107.cpu.os = s100.cpu.os →
        s107.dev = s100.dev →
        s107.cpu.readReg64 .x15 = inPtr →
        VaneServerStepReachesTrace target
          (fun s1 tr1 =>
            s1.cpu.status = .Running ∧ s1.cpu.os.fs.unreadStdin = trailing ∧
            stderrDelta s.cpu.os s1.cpu.os = [] ∧ aneLoadCount (tr1.drop tr.length) = 0 ∧
            match onnxServerSpecStep P.L.reqNonNaN P.L.reqNeNorm P.L.numSlots σ (.runSlot reqId shmSlotIdx frame) with
            | .ok σ' resp expectedExecs =>
              ServerInv P σ' s1 tr1 ∧ stdoutDelta s.cpu.os s1.cpu.os = encodeVaneResponse resp ∧
              accelExecCount (tr1.drop tr.length) = expectedExecs ∧
              onnxServerShmPost rawOnnx opts P.L.shmLayout σ (.runSlot reqId shmSlotIdx frame) resp s s1
            | .reject ec =>
              ServerInv P σ s1 tr1 ∧ stdoutDelta s.cpu.os s1.cpu.os = encodeErrResponse reqId ec ∧
              accelExecCount (tr1.drop tr.length) = 0 ∧ shmUnchanged s s1)
          s107 tr := by
      intro s107 hInv107 hPc107 hMem107 hOs107 hDev107 hx15_107
      have hInFit : shmSlotIdx.toNat * P.L.shmLayout.slotStride + P.L.totalInputBytes ≤ P.L.shmLayout.totalSize := by
        have h1' : (shmSlotIdx.toNat + 1) * P.L.shmLayout.slotStride ≤ P.L.shmLayout.numSlots * P.L.shmLayout.slotStride :=
          Nat.mul_le_mul_right _ (by omega)
        have hInLe := hWf.2.2.2.2.1; have hTotGe := hWf.2.2.2.2.2.2.1
        rw [Nat.add_mul, Nat.one_mul] at h1'; omega
      have hInRead : s107.cpu.mem.canRead inPtr P.L.totalInputBytes = true := hInv107.shmMapped.canRead_shm hInFit
      have hInBytesEq : s107.cpu.mem.readBytes inPtr P.L.totalInputBytes = surfacesToBytes frame := by
        have hSlice100 := readShmSlice_eq_of_shmUnchanged hExec hInv100 hShmS100 hSlotLtN
          (off := P.L.shmLayout.inOffset) (len := P.L.shmLayout.inBytes) (by omega)
        rw [hShmPre] at hSlice100
        rcases hInv100.shmState with ⟨shm100, hshm100, _, htot100, _, _, hmB100, hmL100, _⟩
        unfold readShmSlice readShmRegion at hSlice100
        rw [hshm100] at hSlice100; dsimp only [] at hSlice100
        rw [htot100, hmB100, hmL100, hShmF.2.1, hShmF.2.2.1] at hSlice100
        have hcr100 := hInv100.shmMapped.canRead_shm hInFit
        simp only [hSlotLtN, ↓reduceIte, Nat.add_zero, gt_iff_lt,
          show ¬(P.L.shmLayout.totalSize < shmSlotIdx.toNat * P.L.shmLayout.slotStride + P.L.totalInputBytes) by omega,
          hInFit, decide_true, Bool.true_and, hcr100, Option.some.injEq] at hSlice100
        rw [hMem107]; exact hSlice100
      refine srv_fp16_guard_run hInv107 hPc107 hx15_107 hInRead hInBytesEq ?_
      intro sG hInvG hMemG hOsG hDevG hx15_G hBranch
      have hMemG100 : sG.cpu.mem = s100.cpu.mem := hMemG.trans hMem107
      have hOsG100 : sG.cpu.os = s100.cpu.os := hOsG.trans hOs107
      have hDevG100 : sG.dev = s100.dev := hDevG.trans hDev107
      rcases hBranch with ⟨hPcG, hReqNan, hNotNan⟩ | ⟨hPcG, hNanOk, hReqNe, hNotNe⟩ | ⟨hPcG, hFP⟩
      · have hBoolFalse : inputsNonNaNBool frame = false := by
          cases hb : inputsNonNaNBool frame with
          | false => rfl
          | true => exact absurd ((inputsNonNaNBool_iff_inputsNonNaN frame).mp hb) hNotNan
        have hStepEq : onnxServerSpecStep P.L.reqNonNaN P.L.reqNeNorm P.L.numSlots σ (.runSlot reqId shmSlotIdx frame) = .reject ERR_FP16_NAN := by
          unfold onnxServerSpecStep; simp [hReqNan, hBoolFalse]
        refine ss_movz 226 .x11 1#16 0 1#64 hInvG.running hPcG hInvG.memOk ?_
        refine ss_b 227 233 0x18#64 hInvG.running rfl hInvG.memOk ?_
        apply srv_with_state; intro s233 hs233
        have h233_mem : s233.cpu.mem = s100.cpu.mem := (by rw [hs233]; rfl : s233.cpu.mem = sG.cpu.mem).trans hMemG100
        have h233_inv : ServerExecInv P ctx s233 P.L.numSlots shmBase :=
          serverExecInv_of_unchanged hInvG (by rw [hs233]; exact hInvG.running) (by rw [hs233]; rfl) (by rw [hs233]; rfl)
            (by rw [hs233]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs233, readReg64_writeReg64_gpr])
        refine srv_build_err_and_send_run (reqId := reqId) (errCode := ERR_FP16_NAN)
          h233_inv (h233_mem ▸ hGap100) (by rw [hs233]; rfl)
          (by rw [hs233]; simp [readReg64_writeReg64_gpr]; rfl) (h233_mem ▸ hReqId100) ?_
        intro s' hInv' hGap' hPc' hFs' hAne' hShm' ⟨ev3, hTr', hOut', hErr'⟩
        exact hFinishErr (errCode := ERR_FP16_NAN) (ev := (ev1 ++ ev2) ++ ev3) hStepEq hInv' hGap' hPc'
          (by rw [hFs', hs233]; change sG.cpu.os.fs.stdin.drop sG.cpu.os.fs.stdinPos = _; rw [hOsG100]; exact hDrop100)
          (hAne'.trans (by rw [hs233, hDevG100]; exact hAneS100))
          (srv_shmUnchanged_trans hExec hInv100 hInv' hShmS100 (srv_shmUnchanged_trans hInv100 h233_inv hInv'
            (shmUnchanged_of_readBytes hInv100 h233_inv fun _ _ => by rw [h233_mem]) hShm'))
          (by rw [hTr', hs233]; change sG.cpu.os.trace ++ ev3 = _; rw [hOsG100, hTrS100, List.append_assoc])
          (by rw [stdoutBytesOfTrace_append, hOutS100, hOut']; rfl)
          (by rw [stderrBytesOfTrace_append, hErrS100, hErr']; rfl)
      · have hNanCond : (P.L.reqNonNaN && !inputsNonNaNBool frame) = false := by
          rcases hNanOk with hf | hok
          · simp [hf]
          · simp [(inputsNonNaNBool_iff_inputsNonNaN frame).mpr hok]
        have hNeFalse : inputsNeNormBool frame = false := by
          cases hb : inputsNeNormBool frame with
          | false => rfl
          | true => exact absurd ((inputsNeNormBool_iff_inputsNeNorm frame).mp hb) hNotNe
        have hStepEq : onnxServerSpecStep P.L.reqNonNaN P.L.reqNeNorm P.L.numSlots σ (.runSlot reqId shmSlotIdx frame) = .reject ERR_FP16_NENORM := by
          unfold onnxServerSpecStep; simp [hNanCond, hReqNe, hNeFalse]
        refine ss_movz 228 .x11 2#16 0 2#64 hInvG.running hPcG hInvG.memOk ?_
        refine ss_b 229 233 0x10#64 hInvG.running rfl hInvG.memOk ?_
        apply srv_with_state; intro s233 hs233
        have h233_mem : s233.cpu.mem = s100.cpu.mem := (by rw [hs233]; rfl : s233.cpu.mem = sG.cpu.mem).trans hMemG100
        have h233_inv : ServerExecInv P ctx s233 P.L.numSlots shmBase :=
          serverExecInv_of_unchanged hInvG (by rw [hs233]; exact hInvG.running) (by rw [hs233]; rfl) (by rw [hs233]; rfl)
            (by rw [hs233]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs233, readReg64_writeReg64_gpr])
        refine srv_build_err_and_send_run (reqId := reqId) (errCode := ERR_FP16_NENORM)
          h233_inv (h233_mem ▸ hGap100) (by rw [hs233]; rfl)
          (by rw [hs233]; simp [readReg64_writeReg64_gpr]; rfl) (h233_mem ▸ hReqId100) ?_
        intro s' hInv' hGap' hPc' hFs' hAne' hShm' ⟨ev3, hTr', hOut', hErr'⟩
        exact hFinishErr (errCode := ERR_FP16_NENORM) (ev := (ev1 ++ ev2) ++ ev3) hStepEq hInv' hGap' hPc'
          (by rw [hFs', hs233]; change sG.cpu.os.fs.stdin.drop sG.cpu.os.fs.stdinPos = _; rw [hOsG100]; exact hDrop100)
          (hAne'.trans (by rw [hs233, hDevG100]; exact hAneS100))
          (srv_shmUnchanged_trans hExec hInv100 hInv' hShmS100 (srv_shmUnchanged_trans hInv100 h233_inv hInv'
            (shmUnchanged_of_readBytes hInv100 h233_inv fun _ _ => by rw [h233_mem]) hShm'))
          (by rw [hTr', hs233]; change sG.cpu.os.trace ++ ev3 = _; rw [hOsG100, hTrS100, List.append_assoc])
          (by rw [stdoutBytesOfTrace_append, hOutS100, hOut']; rfl)
          (by rw [stderrBytesOfTrace_append, hErrS100, hErr']; rfl)
      · have hStepEq : onnxServerSpecStep P.L.reqNonNaN P.L.reqNeNorm P.L.numSlots σ (.runSlot reqId shmSlotIdx frame) =
            .ok () (.slotDone reqId shmSlotIdx) P.L.numSlots := by
          unfold onnxServerSpecStep
          have h1 : (P.L.reqNonNaN && !inputsNonNaNBool frame) = false := by
            cases hnn : P.L.reqNonNaN with
            | false => rfl
            | true => simp [(inputsNonNaNBool_iff_inputsNonNaN frame).mpr (hFP.1 hnn)]
          have h2 : (P.L.reqNeNorm && !inputsNeNormBool frame) = false := by
            cases hne : P.L.reqNeNorm with
            | false => rfl
            | true => simp [(inputsNeNormBool_iff_inputsNeNorm frame).mpr (hFP.2 hne)]
          simp [h1, h2]
        obtain ⟨outSurfs, hEvalOk, ⟨W⟩, hFrSz, hFrBytes⟩ := hWitness frame hValidFrame hFP
        refine shm_in_copy_run hSlotLt2 hInvG (hMemG100 ▸ hGap100) hPcG hx15_G ?_
        intro s148 hInv148 hGap148 hPc148 hOs148 hDev148 hInCopied hBssPres148 hShm148
        have hInFlat : s148.cpu.mem.readBytes (srvBssAddr P.L P.L.inBaseBssOff) P.L.totalInputBytes = surfacesToBytes frame := by
          rw [hInCopied, hMemG]; exact hInBytesEq
        have hInBss : ∀ gi (hgi : gi < P.vc.part.inputs.size),
            let p := P.inLayout[gi]'(P.inLayout_len ▸ hgi)
            s148.cpu.mem.readBytes (srvBssAddr P.L p.1) p.2 = surfaceToBytes (frame[gi]'(W.frameSz.symm ▸ hgi)) :=
          (srv_inLayout_frame_props P hFrSz hFrBytes).2 s148.cpu.mem hInFlat
        refine srvExecFrame_run W hInv148 hPc148 hInBss hGap148 ?_
        intro s202 tr202 hInv202 hPc202 hOs202 hDev202 hOutBss hGap202 hReqPres202 hShm202 ⟨extra, hTrEq, hExLen, hExAll⟩
        have hReqId202 : s202.cpu.mem.read64 (srvBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec := by
          rw [← hReqId100]; apply read64_eq_of_read8; intro b hb
          rw [srvBssAddr_add, show P.L.reqBufBssOff + 8 + b = P.L.reqBufBssOff + (8 + b) by omega,
              hReqPres202 (8 + b) (by omega), hBssPres148 _ (by omega) (Or.inl (by omega)), hMemG100]
        have hSlot202 : s202.cpu.mem.read32 (srvBssAddr P.L (P.L.reqBufBssOff + 16)) = BitVec.ofNat 32 shmSlotIdx.toNat := by
          have hbv : BitVec.ofNat 32 shmSlotIdx.toNat = shmSlotIdx.toBitVec := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]
            exact Nat.mod_eq_of_lt shmSlotIdx.toBitVec.isLt
          rw [hbv, ← hSlot100]; apply read32_eq_of_read8; intro b hb
          rw [srvBssAddr_add, show P.L.reqBufBssOff + 16 + b = P.L.reqBufBssOff + (16 + b) by omega,
              hReqPres202 (16 + b) (by omega), hBssPres148 _ (by omega) (Or.inl (by omega)), hMemG100]
        refine shm_out_copy_run hSlotLt2 hInv202 hPc202 hSlot202 ?_
        intro s219 hInv219 hPc219 hx15_219 hx9_219 hOs219 hDev219 hBssPres219 hOutSlice219 hOther219
        have hGap219 : SrvPackedGapsZero P s219.cpu.mem := by
          intro j hj; dsimp only; intro off hlo hhi hout
          have hBnd := (srvStageBounds_mono P).1 j hj
          rw [hBssPres219 off (by omega)]; exact hGap202 j hj off hlo hhi hout
        have hReqId219 : s219.cpu.mem.read64 (srvBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec := by
          rw [← hReqId202]; apply read64_eq_of_read8; intro b hb
          rw [srvBssAddr_add]; exact hBssPres219 _ (by omega)
        have hx9_eq : s219.cpu.readReg64 .x9 = shmSlotIdx.toBitVec.zeroExtend 64 := by
          rw [hx9_219]; apply BitVec.eq_of_toNat_eq
          have hlt64 : shmSlotIdx.toBitVec.toNat < 2 ^ 64 := Nat.lt_trans shmSlotIdx.toBitVec.isLt (by decide)
          simp only [BitVec.toNat_ofNat, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64]
          exact Nat.mod_eq_of_lt hlt64
        refine srv_build_slot_done_and_send_run (reqId := reqId) (shmSlotIdx := shmSlotIdx)
          hInv219 hGap219 hPc219 hx15_219 hx9_eq hReqId219 ?_
        intro s' hInv' hGap' hPc' hFs' hAne' hShm219' ⟨ev3, hTr', hOut', hErr'⟩
        rcases execOnly_counts hExAll with ⟨hExOpen, hExLoad, hExClose, hExExec⟩
        have hOs219Eq : s219.cpu.os = s100.cpu.os := hOs219.trans (hOs202.trans (hOs148.trans hOsG100))
        have hDev219Eq : s219.dev = s100.dev := hDev219.trans (hDev202.trans (hDev148.trans hDevG100))
        have hTrFinal : s'.cpu.os.trace = s.cpu.os.trace ++ ((ev1 ++ ev2) ++ ev3) := by
          rw [hTr', hOs219Eq, hTrS100, List.append_assoc]
        have hD := stdoutStderrDelta_of_append hTrFinal
        have hShmS202 : shmUnchanged s s202 :=
          srv_shmUnchanged_trans hExec hInv100 hInv202 hShmS100
            (srv_shmUnchanged_trans hInv100 hInvG hInv202
              (shmUnchanged_of_readBytes hInv100 hInvG fun _ _ => by rw [hMemG100])
              (srv_shmUnchanged_trans hInvG hInv148 hInv202 hShm148 hShm202))
        have hOutLen : (surfacesToBytes outSurfs).length = P.L.shmLayout.outBytes := by
          rw [← hOutBss, readBytes_len, hShmF.2.2.2]
        have hOutSliceFinal : readShmSlice s' P.L.shmLayout shmSlotIdx.toNat P.L.shmLayout.outOffset P.L.shmLayout.outBytes =
            some (surfacesToBytes outSurfs) := by
          have hOutFit : shmSlotIdx.toNat * P.L.shmLayout.slotStride + P.L.shmLayout.outOffset + P.L.shmLayout.outBytes ≤
              P.L.shmLayout.totalSize := by
            have h1' : (shmSlotIdx.toNat + 1) * P.L.shmLayout.slotStride ≤ P.L.shmLayout.numSlots * P.L.shmLayout.slotStride :=
              Nat.mul_le_mul_right _ (by omega)
            have hOutLe := hWf.2.2.2.2.2.1; have hTotGe := hWf.2.2.2.2.2.2.1
            rw [Nat.add_mul, Nat.one_mul] at h1'; omega
          rw [readShmSlice_eq_of_shmUnchanged hInv219 hInv' hShm219' hSlotLtN hOutFit,
              hShmF.2.2.2, hOutSlice219, hOutBss]
        have hOtherAll : otherShmSlotsUnchanged s s' P.L.shmLayout shmSlotIdx.toNat :=
          otherShmSlotsUnchanged_trans (otherShmSlotsUnchanged_of_shmUnchanged hExec hInv202 hShmS202 shmSlotIdx.toNat)
            (otherShmSlotsUnchanged_trans hOther219
              (otherShmSlotsUnchanged_of_shmUnchanged hInv219 hInv' hShm219' shmSlotIdx.toNat))
        apply srv_reaches_refl
        refine ⟨hInv'.running,
          by rw [unreadStdin_eq_drop hInv'.stdinQueueNil, hFs', hOs219Eq]; exact hDrop100,
          by rw [hD.2, stderrBytesOfTrace_append, hErrS100, hErr']; rfl,
          by rw [hTrEq, List.drop_left]; exact hExLoad, ?_⟩
        rw [hStepEq]
        refine ⟨⟨ctx, shmBase, hInv', hGap', hPc',
            by rw [hTrEq, aneOpenCount_append, hOpenCnt, hExOpen]; omega,
            by rw [hTrEq, aneCloseCount_append, hCloseCnt, hExClose],
            fun fd hf => by rw [hAne', hDev219Eq, hAneS100]; exact hSlotsOut fd hf⟩,
          by rw [hD.1, stdoutBytesOfTrace_append, hOutS100, hOut']; rfl,
          by rw [hTrEq, List.drop_left, hExExec, hExLen],
          ⟨outSurfs, hEvalOk, hOutLen, hOutSliceFinal, hOtherAll⟩⟩
    by_cases hSlot0 : shmSlotIdx.toNat = 0
    · have hSlotBv0 : shmSlotIdx.toBitVec.zeroExtend 64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        have hlt64 : shmSlotIdx.toBitVec.toNat < 2 ^ 64 := Nat.lt_trans shmSlotIdx.toBitVec.isLt (by decide)
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64]
        exact hSlot0
      refine ss_cbz_true 104 107 .x9 0xc#64 hInv100.running rfl hInv100.memOk
        (by simp [readReg64_writeReg64_gpr, hSlotBv0]) ?_
      apply srv_with_state; intro s107 hs107
      exact hFrom107 s107
        (serverExecInv_of_unchanged hInv100 (by rw [hs107]; exact hInv100.running) (by rw [hs107]; rfl) (by rw [hs107]; rfl)
          (by rw [hs107]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs107, readReg64_writeReg64_gpr]))
        (by rw [hs107]; rfl) (by rw [hs107]; rfl) (by rw [hs107]; rfl) (by rw [hs107])
        (by rw [hs107]; simp [readReg64_writeReg64_gpr, inPtr, hSlot0])
    · have hSlot1 : shmSlotIdx.toNat = 1 := by omega
      have hSlotBv1 : shmSlotIdx.toBitVec.zeroExtend 64 ≠ 0#64 := fun heq => by
        have h1 := congrArg BitVec.toNat heq
        have hlt64 : shmSlotIdx.toBitVec.toNat < 2 ^ 64 := Nat.lt_trans shmSlotIdx.toBitVec.isLt (by decide)
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64] at h1
        have h2 : shmSlotIdx.toNat = 0 := h1
        omega
      have hcfg16 := srvCfg_read64_at hInv100.memOk 16 P.L.shmLayout.slotStride
      refine ss_cbz_false 104 .x9 0xc#64 hInv100.running rfl hInv100.memOk
        (by simp [readReg64_writeReg64_gpr, hSlotBv1]) ?_
      refine ss_ldr64 105 .x10 .x19 0x80#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 16)) (BitVec.ofNat 64 P.L.shmLayout.slotStride)
        hInv100.running rfl hInv100.memOk
        (by simp [readReg64_writeReg64_gpr, hInv100.x19_eq]; unfold CFG_VADDR; decide)
        hcfg16.2 hcfg16.1 ?_
      refine ss_addRegLsl 106 .x15 .x15 .x10 0 inPtr hInv100.running rfl hInv100.memOk
        (by simp [readReg64_writeReg64_gpr, inPtr, hSlot1]) ?_
      apply srv_with_state; intro s107 hs107
      exact hFrom107 s107
        (serverExecInv_of_unchanged hInv100 (by rw [hs107]; exact hInv100.running) (by rw [hs107]; rfl) (by rw [hs107]; rfl)
          (by rw [hs107]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs107, readReg64_writeReg64_gpr]))
        (by rw [hs107]; rfl) (by rw [hs107]; rfl) (by rw [hs107]; rfl) (by rw [hs107])
        (by rw [hs107]; simp [readReg64_writeReg64_gpr])

end Vane.Proofs.Elf.ServerRequest
