module

public import Vane.Proofs.Elf.SpatialServerStep
import Vane.Proofs.Elf.SpatialServerExec
import Vane.Proofs.Elf.SpatialServerResp
import Vane.Proofs.Elf.SpatialServerGuard
import Vane.Proofs.Elf.ServerResp
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.ServerLoadLoop
import Vane.Proofs.Elf.ServerInv
import all Vane.Proofs.Elf.SpatialServerInv
import all Vane.Proofs.Elf.ServerInv

public section

/-!
# Spatially Tiled `VaneServer` Per-Request `Responsive` Proof (`Vane.Proofs.Elf.SpatialServerRequest`)

Proves **Clause (3)** of `S_vaneServer_e2e_sound` (`sp_responsive`): from any state satisfying
`SpatialServerInv P () s tr` at `req_loop` (`pcAt 56`), every valid `OnnxServerReq` followed by
arbitrary `trailing` bytes is handled under arbitrary short `read`/`write` splits and finite
`-EINTR` interruptions, executing `P.L.tileSteps.length` ANE tile invocations per accepted frame.
-/

namespace Vane.Proofs.Elf.SpatialServerRequest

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
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerLoadLoop
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.ServerResp
open Vane.Proofs.Elf.SpatialServerDecode
open Vane.Proofs.Elf.SpatialServerLayout
open Vane.Proofs.Elf.SpatialServerLoader
open Vane.Proofs.Elf.SpatialServerInv
open Vane.Proofs.Elf.SpatialServerResp
open Vane.Proofs.Elf.SpatialServerGuard
open Vane.Proofs.Elf.SpatialServerStep
open Vane.Proofs.Elf.SpatialServerExec

private theorem execOnly_counts {extra : List VaneEffect}
    (h : ∀ e ∈ extra, ∃ fd ins, e = .ane (.aneExec fd ins)) :
    aneOpenCount extra = 0 ∧ aneLoadCount extra = 0 ∧ aneCloseCount extra = 0 ∧ accelExecCount extra = extra.length := by
  induction extra with
  | nil => simp [aneOpenCount, aneLoadCount, aneCloseCount, accelExecCount]
  | cons e rest ih =>
    rcases h e (by simp) with ⟨fd, ins, rfl⟩
    rcases ih (fun e' he' => h e' (by simp [he'])) with ⟨h1, h2, h3, h4⟩
    simp [aneOpenCount, aneLoadCount, aneCloseCount, accelExecCount, h1, h2, h3, h4]; omega

private theorem spOtherShmSlotsUnchanged_trans {lay : ShmSlotLayout} {s0 s1 s2 : VaneState} {activeSlot : Nat}
    (h1 : otherShmSlotsUnchanged s0 s1 lay activeSlot)
    (h2 : otherShmSlotsUnchanged s1 s2 lay activeSlot) :
    otherShmSlotsUnchanged s0 s2 lay activeSlot :=
  fun j hj hne => (h2 j hj hne).trans (h1 j hj hne)

/-- **Clause (3)** of `S_vaneServer_e2e_sound`: per-request `Responsive` streaming at `SpatialServerInv`. -/
theorem sp_responsive {target : TaskStream.Target} {rawOnnx : ByteArray} {opts : CompileOnnxOpts}
    {chain vt buf srv} (P : SpatialServerPlan chain vt buf srv)
    (hKind : chain.kind = .spatialTile vt)
    (hWitness : ∀ frame,
      ValidOnnxInputs rawOnnx opts frame →
      FramePreconditionsOk P.L.reqNonNaN P.L.reqNeNorm frame →
      ∃ outSurfs,
        evalOnnxBytes rawOnnx opts frame = .ok outSurfs ∧
        Nonempty (SpatialFrameExecWitness P frame outSurfs))
    (σ : Unit) (s : VaneState) (tr : List VaneEffect) :
    AsmCore.Process.Responsive (vaneServerMachine target) ()
      (Request := OnnxServerReq × List (BitVec 8))
      (requestReady := fun s0 tr0 (req, trailing) =>
        SpatialServerInv P σ s0 tr0 ∧
        s0.cpu.status = .Running ∧
        validOnnxServerReq rawOnnx opts P.L.shmLayout σ req ∧
        s0.cpu.os.fs.unreadStdin = encodeOnnxServerReq req ++ trailing ∧
        onnxServerShmPre P.L.shmLayout σ req s0)
      (requestHandled := fun s0 tr0 (req, trailing) s1 tr1 =>
        s1.cpu.status = .Running ∧
        s1.cpu.os.fs.unreadStdin = trailing ∧
        stderrDelta s0.cpu.os s1.cpu.os = [] ∧
        aneLoadCount (tr1.drop tr0.length) = 0 ∧
        match onnxServerSpecStep P.L.reqNonNaN P.L.reqNeNorm P.L.tileSteps.length σ req with
        | .ok σ' resp expectedExecs =>
          SpatialServerInv P σ' s1 tr1 ∧
          stdoutDelta s0.cpu.os s1.cpu.os = encodeVaneResponse resp ∧
          accelExecCount (tr1.drop tr0.length) = expectedExecs ∧
          onnxServerShmPost rawOnnx opts P.L.shmLayout σ req resp s0 s1
        | .reject errCode =>
          SpatialServerInv P σ s1 tr1 ∧
          stdoutDelta s0.cpu.os s1.cpu.os = encodeErrResponse (OnnxServerReq.reqId req) errCode ∧
          accelExecCount (tr1.drop tr0.length) = 0 ∧
          shmUnchanged s0 s1)
      s tr := by
  rintro ⟨req, trailing⟩ ⟨hInvS, _hRun, hValidReq, hUnread, hShmPre⟩
  rcases hInvS with ⟨ctx, shmBase, hExec, hPc, hOpenCnt, hCloseCnt, hSlotsOut⟩
  have hB := spBss_bounds P; have hShmF := spShmLayout_fields P; have hWf := P.L.shmLayout_wf
  have hFinishErr : ∀ {s' : VaneState} {errCode : UInt32} {ev : List TraceEvent},
      onnxServerSpecStep P.L.reqNonNaN P.L.reqNeNorm P.L.tileSteps.length σ req = .reject errCode →
      SpatialExecInv P ctx s' P.L.numSlots shmBase →
      s'.cpu.pc = pcAt 56 →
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
          match onnxServerSpecStep P.L.reqNonNaN P.L.reqNeNorm P.L.tileSteps.length σ req with
          | .ok σ' resp expectedExecs =>
            SpatialServerInv P σ' s1 tr1 ∧ stdoutDelta s.cpu.os s1.cpu.os = encodeVaneResponse resp ∧
            accelExecCount (tr1.drop tr.length) = expectedExecs ∧
            onnxServerShmPost rawOnnx opts P.L.shmLayout σ req resp s s1
          | .reject ec =>
            SpatialServerInv P σ s1 tr1 ∧ stdoutDelta s.cpu.os s1.cpu.os = encodeErrResponse (OnnxServerReq.reqId req) ec ∧
            accelExecCount (tr1.drop tr.length) = 0 ∧ shmUnchanged s s1)
        s' tr := by
    intro s' errCode ev hStep hInv' hPc' hDrop' hAne' hShm' hTr' hOut' hErr'
    have hD := stdoutStderrDelta_of_append hTr'
    apply srv_reaches_refl
    refine ⟨hInv'.running, by rw [unreadStdin_eq_drop hInv'.stdinQueueNil, hDrop'],
      by simpa [hErr'] using hD.2, by simp [aneLoadCount], ?_⟩
    rw [hStep]
    exact ⟨⟨ctx, shmBase, hInv', hPc', hOpenCnt, hCloseCnt, fun fd hf => by rw [hAne']; exact hSlotsOut fd hf⟩,
      by simpa [hOut'] using hD.1, by simp [accelExecCount], hShm'⟩
  cases req with
  | badTag hdr =>
    have hTagNe : hdr.tag ≠ TAG_RUN_SLOT := hValidReq
    refine sp_read_hdr_from_56 (hdr := hdr) (rest := trailing) hExec hPc hUnread ?_
    intro s78 hInv78 hPc78 hx15_78 hTag78 hReqId78 hDrop78 hAne78 hShm78 ⟨ev1, hTr78, hOut78, hErr78⟩
    have hNe1 : (hdr.tag.toBitVec.zeroExtend 64 == 1#64) = false := beq_false_of_ne fun heq => hTagNe (by
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
      have h1 := congrArg BitVec.toNat heq; simpa [TAG_RUN_SLOT] using h1)
    refine sp_ldr32 78 .x9 .x15 0#64 (spBssAddr P.L P.L.reqBufBssOff) hdr.tag.toBitVec
      hInv78.running hPc78 hInv78.memOk.codeLoaded (by rw [hx15_78, BitVec.add_zero]) (hInv78.memOk.canRead_bss (by omega)) hTag78 ?_
    refine sp_cmpImm 79 .x9 1#12 false hInv78.running rfl hInv78.memOk.codeLoaded ?_
    refine sp_bCond_true 80 211 .NE 0x20c#64 hInv78.running rfl hInv78.memOk.codeLoaded
      (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
            show (9#5 == 31#5) = false by decide, show (9#5 == 9#5) = true by decide,
            Bool.false_eq_true, ↓reduceIte, show BitVec.zeroExtend 64 1#12 = 1#64 by decide]
          rw [(condHolds_after_cmp64 _ _).2.1]; simp [bne, hNe1]) ?_
    refine sp_movz 211 .x11 5#16 0 5#64 hInv78.running rfl hInv78.memOk.codeLoaded ?_
    apply srv_with_state; intro s212 hs212
    have h212_inv : SpatialExecInv P ctx s212 P.L.numSlots shmBase :=
      spatialExecInv_of_unchanged hInv78 (by rw [hs212]; exact hInv78.running) (by rw [hs212]; rfl) (by rw [hs212]; rfl)
        (by rw [hs212]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs212, readReg64_writeReg64_gpr])
    refine sp_build_err_and_send_run (reqId := hdr.reqId) (errCode := ERR_BAD_TAG)
      h212_inv (by rw [hs212]; rfl)
      (by rw [hs212]; simp [readReg64_writeReg64_gpr]; rfl) (by rw [hs212]; exact hReqId78) ?_
    intro s' hInv' hPc' hFs' hAne' hShm' ⟨ev2, hTr', hOut', hErr'⟩
    exact hFinishErr (errCode := ERR_BAD_TAG) (ev := ev1 ++ ev2) rfl hInv' hPc'
      (by rw [hFs', hs212]; exact hDrop78) (hAne'.trans (by rw [hs212]; exact hAne78))
      (sp_shmUnchanged_trans hExec hInv78 hShm78 (sp_shmUnchanged_trans hInv78 h212_inv
        (sp_shmUnchanged_of_readBytes hInv78 h212_inv fun _ _ => by rw [hs212]; rfl) hShm'))
      (by rw [hTr', hs212]; change s78.cpu.os.trace ++ ev2 = _; rw [hTr78, List.append_assoc])
      (by rw [stdoutBytesOfTrace_append, hOut78, hOut']; rfl)
      (by rw [stderrBytesOfTrace_append, hErr78, hErr']; rfl)
  | badSlot reqId shmSlotIdx =>
    have hSlotGe2 : 2 ≤ shmSlotIdx.toNat := by simpa [validOnnxServerReq, hShmF.1] using hValidReq
    have hEnc : encodeOnnxServerReq (.badSlot reqId shmSlotIdx) ++ trailing =
        encodePacketHeader { tag := TAG_RUN_SLOT, reqId := reqId } ++ (encodeU32LE shmSlotIdx ++ trailing) := by
      simp [encodeOnnxServerReq, encodeVaneRequest, List.append_assoc]
    refine sp_read_hdr_from_56 (hdr := { tag := TAG_RUN_SLOT, reqId := reqId }) (rest := encodeU32LE shmSlotIdx ++ trailing)
      hExec hPc (hEnc ▸ hUnread) ?_
    intro s78 hInv78 hPc78 hx15_78 hTag78 hReqId78 hDrop78 hAne78 hShm78 ⟨ev1, hTr78, hOut78, hErr78⟩
    refine sp_read_payload_from_78 (reqId := reqId) (shmSlotIdx := shmSlotIdx) (trailing := trailing)
      hInv78 hPc78 hx15_78 hTag78 hReqId78 hDrop78 ?_
    intro s97 hInv97 hPc97 hx15_97 hReqId97 hSlot97 hDrop97 hAne97 hShm97 ⟨ev2, hTr97, hOut97, hErr97⟩
    have hCS : ConditionHolds .CS (AddWithCarry64 (shmSlotIdx.toBitVec.zeroExtend 64) (~~~2#64) true).2 = true := by
      rw [(condHolds_after_cmp64 _ _).2.2.1]
      have hze : (shmSlotIdx.toBitVec.zeroExtend 64).toNat = shmSlotIdx.toNat := by
        have hlt : shmSlotIdx.toBitVec.toNat < 2 ^ 64 := Nat.lt_trans shmSlotIdx.toBitVec.isLt (by decide)
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]; rfl
      rw [hze]; simp only [BitVec.toNat_ofNat, decide_eq_true_eq]; omega
    refine sp_ldr32 97 .x9 .x15 0x10#64 (spBssAddr P.L (P.L.reqBufBssOff + 16)) shmSlotIdx.toBitVec
      hInv97.running hPc97 hInv97.memOk.codeLoaded (by rw [hx15_97]; exact spBssAddr_add P.L P.L.reqBufBssOff 16)
      (hInv97.memOk.canRead_bss (by omega)) hSlot97 ?_
    refine sp_cmpImm 98 .x9 2#12 false hInv97.running rfl hInv97.memOk.codeLoaded ?_
    refine sp_bCond_true 99 209 .CS 0x1b8#64 hInv97.running rfl hInv97.memOk.codeLoaded
      (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
            Bool.false_eq_true, ↓reduceIte, show (9#5 == 31#5) = false by decide,
            show (9#5 == 9#5) = true by decide, show BitVec.zeroExtend 64 2#12 = 2#64 by decide]; exact hCS) ?_
    refine sp_movz 209 .x11 3#16 0 3#64 hInv97.running rfl hInv97.memOk.codeLoaded ?_
    refine sp_b 210 212 0x8#64 hInv97.running rfl hInv97.memOk.codeLoaded ?_
    apply srv_with_state; intro s212 hs212
    have h212_inv : SpatialExecInv P ctx s212 P.L.numSlots shmBase :=
      spatialExecInv_of_unchanged hInv97 (by rw [hs212]; exact hInv97.running) (by rw [hs212]; rfl) (by rw [hs212]; rfl)
        (by rw [hs212]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs212, readReg64_writeReg64_gpr])
    refine sp_build_err_and_send_run (reqId := reqId) (errCode := ERR_BAD_SLOT)
      h212_inv (by rw [hs212]; rfl)
      (by rw [hs212]; simp [readReg64_writeReg64_gpr]; rfl) (by rw [hs212]; exact hReqId97) ?_
    intro s' hInv' hPc' hFs' hAne' hShm' ⟨ev3, hTr', hOut', hErr'⟩
    have hShmS97 : shmUnchanged s s97 := sp_shmUnchanged_trans hExec hInv78 hShm78 hShm97
    exact hFinishErr (errCode := ERR_BAD_SLOT) (ev := ev1 ++ ev2 ++ ev3) rfl hInv' hPc'
      (by rw [hFs', hs212]; exact hDrop97) (hAne'.trans (by rw [hs212]; exact hAne97.trans hAne78))
      (sp_shmUnchanged_trans hExec hInv97 hShmS97 (sp_shmUnchanged_trans hInv97 h212_inv
        (sp_shmUnchanged_of_readBytes hInv97 h212_inv fun _ _ => by rw [hs212]; rfl) hShm'))
      (by rw [hTr', hs212]; change s97.cpu.os.trace ++ ev3 = _; rw [hTr97, hTr78]; simp [List.append_assoc])
      (by rw [stdoutBytesOfTrace_append, stdoutBytesOfTrace_append, hOut78, hOut97, hOut']; rfl)
      (by rw [stderrBytesOfTrace_append, stderrBytesOfTrace_append, hErr78, hErr97, hErr']; rfl)
  | runSlot reqId shmSlotIdx frame =>
    rcases hValidReq with ⟨hSlotLtN, hValidFrame, _hFrameBytesLen⟩
    have hSlotLt2 : shmSlotIdx.toNat < 2 := by rw [hShmF.1] at hSlotLtN; exact hSlotLtN
    have hEnc : encodeOnnxServerReq (.runSlot reqId shmSlotIdx frame) ++ trailing =
        encodePacketHeader { tag := TAG_RUN_SLOT, reqId := reqId } ++ (encodeU32LE shmSlotIdx ++ trailing) := by
      simp [encodeOnnxServerReq, encodeVaneRequest, List.append_assoc]
    refine sp_read_hdr_from_56 (hdr := { tag := TAG_RUN_SLOT, reqId := reqId }) (rest := encodeU32LE shmSlotIdx ++ trailing)
      hExec hPc (hEnc ▸ hUnread) ?_
    intro s78 hInv78 hPc78 hx15_78 hTag78 hReqId78 hDrop78 hAne78 hShm78 ⟨ev1, hTr78, hOut78, hErr78⟩
    refine sp_read_payload_from_78 (reqId := reqId) (shmSlotIdx := shmSlotIdx) (trailing := trailing)
      hInv78 hPc78 hx15_78 hTag78 hReqId78 hDrop78 ?_
    intro s97 hInv97 hPc97 hx15_97 hReqId97 hSlot97 hDrop97 hAne97 hShm97 ⟨ev2, hTr97, hOut97, hErr97⟩
    have hShmS97 : shmUnchanged s s97 := sp_shmUnchanged_trans hExec hInv78 hShm78 hShm97
    have hTrS97 : s97.cpu.os.trace = s.cpu.os.trace ++ (ev1 ++ ev2) := by rw [hTr97, hTr78, List.append_assoc]
    have hOutS97 : stdoutBytesOfTrace (ev1 ++ ev2) = [] := by rw [stdoutBytesOfTrace_append, hOut78, hOut97]; rfl
    have hErrS97 : stderrBytesOfTrace (ev1 ++ ev2) = [] := by rw [stderrBytesOfTrace_append, hErr78, hErr97]; rfl
    have hAneS97 : s97.dev.ane = s.dev.ane := hAne97.trans hAne78
    have hCSFalse : ConditionHolds .CS (AddWithCarry64 (shmSlotIdx.toBitVec.zeroExtend 64) (~~~2#64) true).2 = false := by
      rw [(condHolds_after_cmp64 _ _).2.2.1]
      have hze : (shmSlotIdx.toBitVec.zeroExtend 64).toNat = shmSlotIdx.toNat := by
        have hlt : shmSlotIdx.toBitVec.toNat < 2 ^ 64 := Nat.lt_trans shmSlotIdx.toBitVec.isLt (by decide)
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt]; rfl
      rw [hze]; simp only [BitVec.toNat_ofNat, decide_eq_false_iff_not]; omega
    refine sp_ldr32 97 .x9 .x15 0x10#64 (spBssAddr P.L (P.L.reqBufBssOff + 16)) shmSlotIdx.toBitVec
      hInv97.running hPc97 hInv97.memOk.codeLoaded (by rw [hx15_97]; exact spBssAddr_add P.L P.L.reqBufBssOff 16)
      (hInv97.memOk.canRead_bss (by omega)) hSlot97 ?_
    refine sp_cmpImm 98 .x9 2#12 false hInv97.running rfl hInv97.memOk.codeLoaded ?_
    refine sp_bCond_false 99 .CS 0x1b8#64 hInv97.running rfl hInv97.memOk.codeLoaded
      (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
            Bool.false_eq_true, ↓reduceIte, show (9#5 == 31#5) = false by decide,
            show (9#5 == 9#5) = true by decide, show BitVec.zeroExtend 64 2#12 = 2#64 by decide]; exact hCSFalse) ?_
    refine sp_movReg 100 .x15 .x28 shmBase hInv97.running rfl hInv97.memOk.codeLoaded
      (by simp [readReg64_writeReg64_gpr, hInv97.x28_eq]) ?_
    let inPtr : BitVec 64 := shmBase + BitVec.ofNat 64 (shmSlotIdx.toNat * P.L.shmLayout.slotStride)
    have hFrom104 : ∀ s104 : VaneState,
        SpatialExecInv P ctx s104 P.L.numSlots shmBase →
        s104.cpu.pc = pcAt 104 →
        s104.cpu.mem = s97.cpu.mem →
        s104.cpu.os = s97.cpu.os →
        s104.dev = s97.dev →
        s104.cpu.readReg64 .x15 = inPtr →
        VaneServerStepReachesTrace target
          (fun s1 tr1 =>
            s1.cpu.status = .Running ∧ s1.cpu.os.fs.unreadStdin = trailing ∧
            stderrDelta s.cpu.os s1.cpu.os = [] ∧ aneLoadCount (tr1.drop tr.length) = 0 ∧
            match onnxServerSpecStep P.L.reqNonNaN P.L.reqNeNorm P.L.tileSteps.length σ (.runSlot reqId shmSlotIdx frame) with
            | .ok σ' resp expectedExecs =>
              SpatialServerInv P σ' s1 tr1 ∧ stdoutDelta s.cpu.os s1.cpu.os = encodeVaneResponse resp ∧
              accelExecCount (tr1.drop tr.length) = expectedExecs ∧
              onnxServerShmPost rawOnnx opts P.L.shmLayout σ (.runSlot reqId shmSlotIdx frame) resp s s1
            | .reject ec =>
              SpatialServerInv P σ s1 tr1 ∧ stdoutDelta s.cpu.os s1.cpu.os = encodeErrResponse reqId ec ∧
              accelExecCount (tr1.drop tr.length) = 0 ∧ shmUnchanged s s1)
          s104 tr := by
      intro s104 hInv104 hPc104 hMem104 hOs104 hDev104 hx15_104
      have hInFit : shmSlotIdx.toNat * P.L.shmLayout.slotStride + P.L.totalInputBytes ≤ P.L.shmLayout.totalSize := by
        have h1' : (shmSlotIdx.toNat + 1) * P.L.shmLayout.slotStride ≤ P.L.shmLayout.numSlots * P.L.shmLayout.slotStride :=
          Nat.mul_le_mul_right _ (by omega)
        have hInLe := hWf.2.2.2.2.1; have hTotGe := hWf.2.2.2.2.2.2.1
        rw [Nat.add_mul, Nat.one_mul] at h1'; omega
      have hInRead : s104.cpu.mem.canRead inPtr P.L.totalInputBytes = true := hInv104.shmMapped.canRead_shm hInFit
      have hInBytesEq : s104.cpu.mem.readBytes inPtr P.L.totalInputBytes = surfacesToBytes frame := by
        have hSlice97 := sp_readShmSlice_eq_of_shmUnchanged hExec hInv97 hShmS97 hSlotLtN
          (off := P.L.shmLayout.inOffset) (len := P.L.shmLayout.inBytes) (by have := hWf.2.2.2.2.1; omega)
        rw [hShmPre] at hSlice97
        rcases hInv97.shmState with ⟨shm97, hshm97, _, htot97, _, _, hmB97, hmL97, _⟩
        unfold readShmSlice readShmRegion at hSlice97
        rw [hshm97] at hSlice97; dsimp only [] at hSlice97
        rw [htot97, hmB97, hmL97, hShmF.2.1, hShmF.2.2.1] at hSlice97
        have hcr97 := hInv97.shmMapped.canRead_shm hInFit
        simp only [hSlotLtN, ↓reduceIte, Nat.add_zero, gt_iff_lt,
          show ¬(P.L.shmLayout.totalSize < shmSlotIdx.toNat * P.L.shmLayout.slotStride + P.L.totalInputBytes) by omega,
          hInFit, decide_true, Bool.true_and, hcr97, Option.some.injEq] at hSlice97
        rw [hMem104]; exact hSlice97
      refine sp_fp16_guard_run hInv104 hPc104 hx15_104 hInRead hInBytesEq ?_
      intro sG hInvG hMemG hOsG hDevG hx15_G hBranch
      have hMemG97 : sG.cpu.mem = s97.cpu.mem := hMemG.trans hMem104
      have hOsG97 : sG.cpu.os = s97.cpu.os := hOsG.trans hOs104
      have hDevG97 : sG.dev = s97.dev := hDevG.trans hDev104
      rcases hBranch with ⟨hPcG, hReqNan, hNotNan⟩ | ⟨hPcG, hNanOk, hReqNe, hNotNe⟩ | ⟨hPcG, hFP⟩
      · have hBoolFalse : inputsNonNaNBool frame = false := by
          cases hb : inputsNonNaNBool frame with
          | false => rfl
          | true => exact absurd ((inputsNonNaNBool_iff_inputsNonNaN frame).mp hb) hNotNan
        have hStepEq : onnxServerSpecStep P.L.reqNonNaN P.L.reqNeNorm P.L.tileSteps.length σ (.runSlot reqId shmSlotIdx frame) = .reject ERR_FP16_NAN := by
          unfold onnxServerSpecStep; simp [hReqNan, hBoolFalse]
        refine sp_movz 205 .x11 1#16 0 1#64 hInvG.running hPcG hInvG.memOk.codeLoaded ?_
        refine sp_b 206 212 0x18#64 hInvG.running rfl hInvG.memOk.codeLoaded ?_
        apply srv_with_state; intro s212 hs212
        have h212_mem : s212.cpu.mem = s97.cpu.mem := (by rw [hs212]; rfl : s212.cpu.mem = sG.cpu.mem).trans hMemG97
        have h212_inv : SpatialExecInv P ctx s212 P.L.numSlots shmBase :=
          spatialExecInv_of_unchanged hInvG (by rw [hs212]; exact hInvG.running) (by rw [hs212]; rfl) (by rw [hs212]; rfl)
            (by rw [hs212]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs212, readReg64_writeReg64_gpr])
        refine sp_build_err_and_send_run (reqId := reqId) (errCode := ERR_FP16_NAN)
          h212_inv (by rw [hs212]; rfl)
          (by rw [hs212]; simp [readReg64_writeReg64_gpr]; rfl) (h212_mem ▸ hReqId97) ?_
        intro s' hInv' hPc' hFs' hAne' hShm' ⟨ev3, hTr', hOut', hErr'⟩
        exact hFinishErr (errCode := ERR_FP16_NAN) (ev := (ev1 ++ ev2) ++ ev3) hStepEq hInv' hPc'
          (by rw [hFs', hs212]; change sG.cpu.os.fs.stdin.drop sG.cpu.os.fs.stdinPos = _; rw [hOsG97]; exact hDrop97)
          (hAne'.trans (by rw [hs212, hDevG97]; exact hAneS97))
          (sp_shmUnchanged_trans hExec hInv97 hShmS97 (sp_shmUnchanged_trans hInv97 h212_inv
            (sp_shmUnchanged_of_readBytes hInv97 h212_inv fun _ _ => by rw [h212_mem]) hShm'))
          (by rw [hTr', hs212]; change sG.cpu.os.trace ++ ev3 = _; rw [hOsG97, hTrS97, List.append_assoc])
          (by rw [stdoutBytesOfTrace_append, hOutS97, hOut']; rfl)
          (by rw [stderrBytesOfTrace_append, hErrS97, hErr']; rfl)
      · have hNanCond : (P.L.reqNonNaN && !inputsNonNaNBool frame) = false := by
          rcases hNanOk with hf | hok
          · simp [hf]
          · simp [(inputsNonNaNBool_iff_inputsNonNaN frame).mpr hok]
        have hNeFalse : inputsNeNormBool frame = false := by
          cases hb : inputsNeNormBool frame with
          | false => rfl
          | true => exact absurd ((inputsNeNormBool_iff_inputsNeNorm frame).mp hb) hNotNe
        have hStepEq : onnxServerSpecStep P.L.reqNonNaN P.L.reqNeNorm P.L.tileSteps.length σ (.runSlot reqId shmSlotIdx frame) = .reject ERR_FP16_NENORM := by
          unfold onnxServerSpecStep; simp [hNanCond, hReqNe, hNeFalse]
        refine sp_movz 207 .x11 2#16 0 2#64 hInvG.running hPcG hInvG.memOk.codeLoaded ?_
        refine sp_b 208 212 0x10#64 hInvG.running rfl hInvG.memOk.codeLoaded ?_
        apply srv_with_state; intro s212 hs212
        have h212_mem : s212.cpu.mem = s97.cpu.mem := (by rw [hs212]; rfl : s212.cpu.mem = sG.cpu.mem).trans hMemG97
        have h212_inv : SpatialExecInv P ctx s212 P.L.numSlots shmBase :=
          spatialExecInv_of_unchanged hInvG (by rw [hs212]; exact hInvG.running) (by rw [hs212]; rfl) (by rw [hs212]; rfl)
            (by rw [hs212]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs212, readReg64_writeReg64_gpr])
        refine sp_build_err_and_send_run (reqId := reqId) (errCode := ERR_FP16_NENORM)
          h212_inv (by rw [hs212]; rfl)
          (by rw [hs212]; simp [readReg64_writeReg64_gpr]; rfl) (h212_mem ▸ hReqId97) ?_
        intro s' hInv' hPc' hFs' hAne' hShm' ⟨ev3, hTr', hOut', hErr'⟩
        exact hFinishErr (errCode := ERR_FP16_NENORM) (ev := (ev1 ++ ev2) ++ ev3) hStepEq hInv' hPc'
          (by rw [hFs', hs212]; change sG.cpu.os.fs.stdin.drop sG.cpu.os.fs.stdinPos = _; rw [hOsG97]; exact hDrop97)
          (hAne'.trans (by rw [hs212, hDevG97]; exact hAneS97))
          (sp_shmUnchanged_trans hExec hInv97 hShmS97 (sp_shmUnchanged_trans hInv97 h212_inv
            (sp_shmUnchanged_of_readBytes hInv97 h212_inv fun _ _ => by rw [h212_mem]) hShm'))
          (by rw [hTr', hs212]; change sG.cpu.os.trace ++ ev3 = _; rw [hOsG97, hTrS97, List.append_assoc])
          (by rw [stdoutBytesOfTrace_append, hOutS97, hOut']; rfl)
          (by rw [stderrBytesOfTrace_append, hErrS97, hErr']; rfl)
      · have hStepEq : onnxServerSpecStep P.L.reqNonNaN P.L.reqNeNorm P.L.tileSteps.length σ (.runSlot reqId shmSlotIdx frame) =
            .ok () (.slotDone reqId shmSlotIdx) P.L.tileSteps.length := by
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
        obtain ⟨outSurfs, hEvalOk, ⟨W⟩⟩ := hWitness frame hValidFrame hFP
        refine sp_shm_in_copy_run hSlotLt2 hInvG hPcG hx15_G ?_
        intro s139 hInv139 hPc139 hOs139 hDev139 hInCopied hBssPres139 hShm139
        have hInFlat : s139.cpu.mem.readBytes (spBssAddr P.L P.L.inBaseBssOff) P.L.totalInputBytes =
            surfaceToBytes (frame[0]'(by rw [W.frameSz]; omega)) := by
          rw [hInCopied, hMemG, hInBytesEq]
          have hF1 : frame.toList = [frame[0]'(by rw [W.frameSz]; omega)] := by
            have hlen : frame.toList.length = 1 := by rw [Array.length_toList]; exact W.frameSz
            match hl : frame.toList with
            | [x] =>
              have hx : frame[0]'(by rw [W.frameSz]; omega) = x := by rw [← Array.getElem_toList]; simp [hl]
              rw [hx]
            | [] | _ :: _ :: _ => simp [hl] at hlen
          unfold surfacesToBytes; rw [hF1]; simp
        refine sp_exec_frame_run hKind W hInv139 hPc139 hInFlat ?_
        intro s187 tr187 hInv187 hPc187 hOs187 hDev187 hOutBss hReqPres187 hShm187 ⟨extra, hTrEq, hExLen, hExAll⟩
        have hReqId187 : s187.cpu.mem.read64 (spBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec := by
          rw [← hReqId97]; apply read64_eq_of_read8; intro b hb
          rw [spBssAddr_add, show P.L.reqBufBssOff + 8 + b = P.L.reqBufBssOff + (8 + b) by omega,
              hReqPres187 (8 + b) (by omega), hBssPres139 _ (by omega) (Or.inl (by omega)), hMemG97]
        have hSlot187 : s187.cpu.mem.read32 (spBssAddr P.L (P.L.reqBufBssOff + 16)) = BitVec.ofNat 32 shmSlotIdx.toNat := by
          have hbv : BitVec.ofNat 32 shmSlotIdx.toNat = shmSlotIdx.toBitVec := by
            apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt shmSlotIdx.toBitVec.isLt
          rw [hbv, ← hSlot97]; apply read32_eq_of_read8; intro b hb
          rw [spBssAddr_add, show P.L.reqBufBssOff + 16 + b = P.L.reqBufBssOff + (16 + b) by omega,
              hReqPres187 (16 + b) (by omega), hBssPres139 _ (by omega) (Or.inl (by omega)), hMemG97]
        refine sp_shm_out_copy_run hSlotLt2 hInv187 hPc187 hSlot187 ?_
        intro s198 hInv198 hPc198 hx15_198 hx9_198 hOs198 hDev198 hBssPres198 hOutSlice198 hOther198
        have hReqId198 : s198.cpu.mem.read64 (spBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec := by
          rw [← hReqId187]; apply read64_eq_of_read8; intro b hb
          rw [spBssAddr_add]; exact hBssPres198 _ (by omega)
        have hx9_eq : s198.cpu.readReg64 .x9 = shmSlotIdx.toBitVec.zeroExtend 64 := by
          rw [hx9_198]; apply BitVec.eq_of_toNat_eq
          have hlt64 : shmSlotIdx.toBitVec.toNat < 2 ^ 64 := Nat.lt_trans shmSlotIdx.toBitVec.isLt (by decide)
          simp only [BitVec.toNat_ofNat, BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64]
          exact Nat.mod_eq_of_lt hlt64
        refine sp_build_slot_done_and_send_run (reqId := reqId) (shmSlotIdx := shmSlotIdx)
          hInv198 hPc198 hx15_198 hx9_eq hReqId198 ?_
        intro s' hInv' hPc' hFs' hAne' hShm198' ⟨ev3, hTr', hOut', hErr'⟩
        rcases execOnly_counts hExAll with ⟨hExOpen, hExLoad, hExClose, hExExec⟩
        have hOs198Eq : s198.cpu.os = s97.cpu.os := hOs198.trans (hOs187.trans (hOs139.trans hOsG97))
        have hDev198Eq : s198.dev = s97.dev := hDev198.trans (hDev187.trans (hDev139.trans hDevG97))
        have hTrFinal : s'.cpu.os.trace = s.cpu.os.trace ++ ((ev1 ++ ev2) ++ ev3) := by
          rw [hTr', hOs198Eq, hTrS97, List.append_assoc]
        have hD := stdoutStderrDelta_of_append hTrFinal
        have hShmS187 : shmUnchanged s s187 :=
          sp_shmUnchanged_trans hExec hInv97 hShmS97
            (sp_shmUnchanged_trans hInv97 hInvG
              (sp_shmUnchanged_of_readBytes hInv97 hInvG fun _ _ => by rw [hMemG97])
              (sp_shmUnchanged_trans hInvG hInv139 hShm139 hShm187))
        have hOutLen : (surfacesToBytes outSurfs).length = P.L.shmLayout.outBytes := by
          rw [← hOutBss, readBytes_len, hShmF.2.2.2]
        have hOutSliceFinal : readShmSlice s' P.L.shmLayout shmSlotIdx.toNat P.L.shmLayout.outOffset P.L.shmLayout.outBytes =
            some (surfacesToBytes outSurfs) := by
          rw [sp_readShmSlice_eq_of_shmUnchanged hInv198 hInv' hShm198' hSlotLtN hWf.2.2.2.2.2.1,
              hShmF.2.2.2, hOutSlice198, hOutBss]
        have hOtherAll : otherShmSlotsUnchanged s s' P.L.shmLayout shmSlotIdx.toNat :=
          spOtherShmSlotsUnchanged_trans (sp_otherShmSlotsUnchanged_of_shmUnchanged hExec hInv187 hShmS187 shmSlotIdx.toNat)
            (spOtherShmSlotsUnchanged_trans hOther198
              (sp_otherShmSlotsUnchanged_of_shmUnchanged hInv198 hInv' hShm198' shmSlotIdx.toNat))
        apply srv_reaches_refl
        refine ⟨hInv'.running,
          by rw [unreadStdin_eq_drop hInv'.stdinQueueNil, hFs', hOs198Eq]; exact hDrop97,
          by rw [hD.2, stderrBytesOfTrace_append, hErrS97, hErr']; rfl,
          by rw [hTrEq, List.drop_left]; exact hExLoad, ?_⟩
        rw [hStepEq]
        refine ⟨⟨ctx, shmBase, hInv', hPc',
            by rw [hTrEq, aneOpenCount_append, hOpenCnt, hExOpen]; omega,
            by rw [hTrEq, aneCloseCount_append, hCloseCnt, hExClose],
            fun fd hf => by rw [hAne', hDev198Eq, hAneS97]; exact hSlotsOut fd hf⟩,
          by rw [hD.1, stdoutBytesOfTrace_append, hOutS97, hOut']; rfl,
          by rw [hTrEq, List.drop_left, hExExec, hExLen],
          ⟨outSurfs, hEvalOk, hOutLen, hOutSliceFinal, hOtherAll⟩⟩
    by_cases hSlot0 : shmSlotIdx.toNat = 0
    · have hSlotBv0 : shmSlotIdx.toBitVec.zeroExtend 64 = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        have hlt64 : shmSlotIdx.toBitVec.toNat < 2 ^ 64 := Nat.lt_trans shmSlotIdx.toBitVec.isLt (by decide)
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64]; exact hSlot0
      refine sp_cbz_true 101 104 .x9 0xc#64 hInv97.running rfl hInv97.memOk.codeLoaded
        (by simp [readReg64_writeReg64_gpr, hSlotBv0]) ?_
      apply srv_with_state; intro s104 hs104
      exact hFrom104 s104
        (spatialExecInv_of_unchanged hInv97 (by rw [hs104]; exact hInv97.running) (by rw [hs104]; rfl) (by rw [hs104]; rfl)
          (by rw [hs104]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs104, readReg64_writeReg64_gpr]))
        (by rw [hs104]; rfl) (by rw [hs104]; rfl) (by rw [hs104]; rfl) (by rw [hs104])
        (by rw [hs104]; simp [readReg64_writeReg64_gpr, inPtr, hSlot0])
    · have hSlot1 : shmSlotIdx.toNat = 1 := by omega
      have hSlotBv1 : shmSlotIdx.toBitVec.zeroExtend 64 ≠ 0#64 := fun heq => by
        have h1 := congrArg BitVec.toNat heq
        have hlt64 : shmSlotIdx.toBitVec.toNat < 2 ^ 64 := Nat.lt_trans shmSlotIdx.toBitVec.isLt (by decide)
        simp only [BitVec.zeroExtend, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hlt64] at h1
        have h2 : shmSlotIdx.toNat = 0 := h1; omega
      have hcfg16 := spCfg_read64_at hInv97.memOk 16 P.L.shmLayout.slotStride
      refine sp_cbz_false 101 .x9 0xc#64 hInv97.running rfl hInv97.memOk.codeLoaded
        (by simp [readReg64_writeReg64_gpr, hSlotBv1]) ?_
      refine sp_ldr64 102 .x10 .x19 0x80#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 16)) (BitVec.ofNat 64 P.L.shmLayout.slotStride)
        hInv97.running rfl hInv97.memOk.codeLoaded
        (by simp [readReg64_writeReg64_gpr, hInv97.x19_eq]; unfold CFG_VADDR; decide)
        hcfg16.2 hcfg16.1 ?_
      refine sp_addRegLsl 103 .x15 .x15 .x10 0 inPtr hInv97.running rfl hInv97.memOk.codeLoaded
        (by simp [readReg64_writeReg64_gpr, inPtr, hSlot1]) ?_
      apply srv_with_state; intro s104 hs104
      exact hFrom104 s104
        (spatialExecInv_of_unchanged hInv97 (by rw [hs104]; exact hInv97.running) (by rw [hs104]; rfl) (by rw [hs104]; rfl)
          (by rw [hs104]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs104, readReg64_writeReg64_gpr]))
        (by rw [hs104]; rfl) (by rw [hs104]; rfl) (by rw [hs104]; rfl) (by rw [hs104])
        (by rw [hs104]; simp [readReg64_writeReg64_gpr])

end Vane.Proofs.Elf.SpatialServerRequest
