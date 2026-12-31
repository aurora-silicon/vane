module

public import Vane.Proofs.Elf.Server.StartupShutdown
public import Vane.Proofs.Elf.Server.ExecLoops
import Vane.Proofs.Elf.Server.Resp
import Vane.Proofs.Elf.Core.OnnxRequestComb
import all Vane.Proofs.Elf.Server.StartupShutdown
import Vane.Proofs.Elf.Server.LoadLoop

public section

/-!
# Persistent `VaneServer` Per-Request `Responsive` Proof (`Vane.Proofs.Elf.ServerRequest`)

Proves **Clause (3)** of `S_vaneServer_e2e_sound` (`srv_responsive`): from any state satisfying
`ServerInv P () s tr` at `req_loop` (`pcAt 59`), every valid `OnnxServerReq` followed by
arbitrary `trailing` bytes is handled under arbitrary short `read`/`write` splits and finite
`-EINTR` interruptions, delegating protocol dispatch to `Core.OnnxRequestComb.onnx_responsive_core`.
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
open Vane.Proofs.Elf.Core.OnnxFramingComb
open Vane.Proofs.Elf.Core.OnnxRequestComb
open Vane.Proofs.Elf.ServerLayout
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.ServerLoadLoop
open Vane.Proofs.Elf.ServerShmGuard
open Vane.Proofs.Elf.ServerExecLoops
open Vane.Proofs.Elf.ServerStartupShutdown
open Vane.Proofs.Elf.ServerResp

private theorem readShmSlice_eq_of_shmUnchanged {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {s0 s1 : VaneState} {shmBase : BitVec 64}
    (h0 : ServerExecInv P ctx s0 P.L.numSlots shmBase)
    (h1 : ServerExecInv P ctx s1 P.L.numSlots shmBase)
    (hu : shmUnchanged s0 s1)
    {shmSlotIdx off len : Nat} (hslot : shmSlotIdx < P.L.shmLayout.numSlots)
    (hfit : off + len ≤ P.L.shmLayout.slotStride) :
    readShmSlice s1 P.L.shmLayout shmSlotIdx off len = readShmSlice s0 P.L.shmLayout shmSlotIdx off len := by
  rcases h0.shmState with ⟨shm0, hshm0, _, htot0, _, _, _, _, _⟩
  exact readShmSlice_eq_of_shmUnchanged_core P.L.shmLayout_wf.2.2.2.2.2.2.1 hslot hfit ⟨shm0, hshm0, htot0⟩
    (by simpa [Nat.add_zero] using readShmRegion_mapped h0 (off := 0) (len := P.L.shmLayout.totalSize) (by omega))
    (by simpa [Nat.add_zero] using readShmRegion_mapped h1 (off := 0) (len := P.L.shmLayout.totalSize) (by omega))
    (readShmSlice_mapped h0 hslot hfit) (readShmSlice_mapped h1 hslot hfit) hu

private theorem srvReqDispatchFetches {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m) :
    ReqDispatchFetches m 81 100 219 0x254#64 0x200#64 :=
  { fetchTag := fun k hk => by match k with | 0|1|2 => exact fetch_serverStart_eq hmem (by decide) rfl | _+3 => omega
    fetchSlot := fun k hk => by match k with | 0|1|2|3|4|5|6 => exact fetch_serverStart_eq hmem (by decide) rfl | _+7 => omega
    resp20 := fun k hk => by
      match k with
      | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23 => exact fetch_serverStart_eq hmem (by decide) rfl
      | _ + 24 => omega
    hBadTag := by unfold pcAt; decide
    hBadSlot := by unfold pcAt; decide }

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
  rintro ⟨req, trailing⟩ ⟨⟨ctx, shmBase, hExec, hGap, hPc, hOpenCnt, hCloseCnt, hSlotsOut⟩, _hRun, hValidReq, hUnread, hShmPre⟩
  have hB := srvBss_bounds P; have hShmF := srvShmLayout_fields P; have hWf := P.L.shmLayout_wf
  let ExecInv : VaneState → Prop := fun st => ServerExecInv P ctx st P.L.numSlots shmBase ∧ SrvPackedGapsZero P st.cpu.mem
  refine onnx_responsive_core (ExecInv := ExecInv) (SrvInv := ServerInv P)
    (pcReq := 59) (pcTag := 81) (pcSlot := 100) (pcBase := 219)
    (offBadTag := 0x254#64) (offBadSlot := 0x200#64)
    (reqBuf := srvBssAddr P.L P.L.reqBufBssOff) (shmBase := shmBase)
    hShmF.1 hShmF.2.1 ⟨hWf.2.2.2.2.1, hWf.2.2.2.2.2.1⟩ ⟨hExec, hGap⟩ hValidReq hUnread hShmPre
    (fun s0 h0 => ⟨h0.1.running, h0.1.stdinQueueNil, h0.1.x19_eq, h0.1.x28_eq, srvReqDispatchFetches h0.1.memOk,
      h0.1.memOk.canRead_bss (by omega),
      by rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, srvBssAddr_add]; exact h0.1.memOk.canRead_bss (by omega),
      srvCfg_read64_at h0.1.memOk 16 P.L.shmLayout.slotStride⟩)
    (fun h0 hrun hmem hfs hane hcs => ⟨serverExecInv_of_unchanged h0.1 hrun hmem hfs hane hcs, hmem ▸ h0.2⟩)
    (fun h0 h1 h2 => srv_shmUnchanged_trans h0.1 h1.1 h2.1)
    (fun h0 h1 hm => shmUnchanged_of_readBytes h0.1 h1.1 fun _ _ => by rw [hm])
    (fun h0 h1 hu hslot hfit => readShmSlice_eq_of_shmUnchanged h0.1 h1.1 hu hslot hfit)
    (fun {s0 slot} h0 hslot => by
      have hInLe := hWf.2.2.2.2.1; have hTotGe := hWf.2.2.2.2.2.2.1
      have hFit : slot * P.L.shmLayout.slotStride + P.L.shmLayout.inBytes ≤ P.L.shmLayout.totalSize := by
        have h1 := Nat.mul_le_mul_right P.L.shmLayout.slotStride (show slot + 1 ≤ P.L.shmLayout.numSlots by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      exact ⟨by rw [hShmF.2.2.1]; exact h0.1.shmMapped.canRead_shm (by omega),
        by rw [readShmSlice_mapped h0.1 (by omega) (by omega), Nat.add_zero]⟩)
    (fun h1 hPc1 hAne1 hTr1 hOpen0 hClose0 =>
      ⟨ctx, shmBase, h1.1, h1.2, hPc1,
        by rw [hTr1, aneOpenCount_append, hOpenCnt, hOpen0]; omega,
        by rw [hTr1, aneCloseCount_append, hCloseCnt, hClose0],
        fun fd hf => by rw [hAne1]; exact hSlotsOut fd hf⟩)
    (fun hUn done hc => srv_read_hdr_from_59 hExec hGap hPc hUn fun s81 hi81 hg81 hpc81 hx15 ht hr hd ha hs he =>
      hc s81 ⟨hi81, hg81⟩ hpc81 hx15 ht (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, srvBssAddr_add]; exact hr) hd ha hs he)
    (fun {sT reqId shmSlotIdx rest} hT hPcT hx15 ht hr hd done hc =>
      srv_read_payload_from_81 (reqId := reqId) (shmSlotIdx := shmSlotIdx) hT.1 hT.2 hPcT hx15 ht
        (by simpa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, srvBssAddr_add] using hr) hd
        fun s100 hi100 hg100 hpc100 hx15' hr' hs' hd' ha' hsh' he' =>
          hc s100 ⟨hi100, hg100⟩ hpc100 hx15'
            (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, srvBssAddr_add]; exact hr')
            (by rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, srvBssAddr_add]; exact hs') hd' ha' hsh' he')
    (fun hG hPcG hx15 hRd hFb done hc =>
      srv_fp16_guard_run hG.1 hPcG hx15 (by rwa [← hShmF.2.2.1]) (by rwa [← hShmF.2.2.1])
        fun s' hi' hm' ho' hd' hx' hb' => hc s' ⟨hi', hm' ▸ hG.2⟩ hm' ho' hd' hx' hb')
    (fun hE hPcE hx11 hr done hc =>
      srv_build_err_and_send_run hE.1 hE.2 hPcE hx11
        (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, srvBssAddr_add] at hr; exact hr)
        fun s' hi' hg' hpc' hfs' ha' hs' he' => hc s' ⟨hi', hg'⟩ hpc' hfs' ha' hs' he')
    (fun hD hPcD hx15 hx9 hr done hc =>
      srv_build_slot_done_and_send_run hD.1 hD.2 hPcD hx15 hx9
        (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, srvBssAddr_add] at hr; exact hr)
        fun s' hi' hg' hpc' hfs' ha' hs' he' => hc s' ⟨hi', hg'⟩ hpc' hfs' ha' hs' he')
    (fun {sG reqId shmSlotIdx frame} hG hPcG hSlotLt2 hValidFrame hFP hx15G hInBytesEq hReqIdG hSlotG done hc => by
      obtain ⟨outSurfs, hEvalOk, ⟨W⟩, hFrSz, hFrBytes⟩ := hWitness frame hValidFrame hFP
      refine shm_in_copy_run hSlotLt2 hG.1 hG.2 hPcG hx15G ?_
      intro s148 hInv148 hGap148 hPc148 hOs148 hDev148 hInCopied hBssPres148 hShm148
      have hInBss := (srv_inLayout_frame_props P hFrSz hFrBytes).2 s148.cpu.mem (by rw [hInCopied, ← hShmF.2.2.1]; exact hInBytesEq)
      refine srvExecFrame_run W hInv148 hPc148 hInBss hGap148 ?_
      intro s202 tr202 hInv202 hPc202 hOs202 hDev202 hOutBss hGap202 hReqPres202 hShm202 hEx
      have hReqId202 : s202.cpu.mem.read64 (srvBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec := by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, srvBssAddr_add] at hReqIdG
        rw [← hReqIdG]; apply read64_eq_of_read8; intro b hb
        rw [srvBssAddr_add, show P.L.reqBufBssOff + 8 + b = P.L.reqBufBssOff + (8 + b) by omega,
            hReqPres202 (8 + b) (by omega), hBssPres148 _ (by omega) (Or.inl (by omega))]
      have hSlot202 : s202.cpu.mem.read32 (srvBssAddr P.L (P.L.reqBufBssOff + 16)) = BitVec.ofNat 32 shmSlotIdx.toNat := by
        rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, srvBssAddr_add] at hSlotG
        have hbv : BitVec.ofNat 32 shmSlotIdx.toNat = shmSlotIdx.toBitVec :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt shmSlotIdx.toBitVec.isLt)
        rw [hbv, ← hSlotG]; apply read32_eq_of_read8; intro b hb
        rw [srvBssAddr_add, show P.L.reqBufBssOff + 16 + b = P.L.reqBufBssOff + (16 + b) by omega,
            hReqPres202 (16 + b) (by omega), hBssPres148 _ (by omega) (Or.inl (by omega))]
      refine shm_out_copy_run hSlotLt2 hInv202 hPc202 hSlot202 ?_
      intro s219 hInv219 hPc219 hx15_219 hx9_219 hOs219 hDev219 hBssPres219 hOutSlice219 hOther219
      have hGap219 : SrvPackedGapsZero P s219.cpu.mem := fun j hj off hlo hhi hout => by
        have hBnd := (srvStageBounds_mono P).1 j hj
        rw [hBssPres219 off (by omega)]; exact hGap202 j hj off hlo hhi hout
      have hReqId219 : s219.cpu.mem.read64 (srvBssAddr P.L P.L.reqBufBssOff + 8#64) = reqId.toBitVec := by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, srvBssAddr_add, ← hReqId202]
        apply read64_eq_of_read8; intro b hb; rw [srvBssAddr_add]; exact hBssPres219 _ (by omega)
      have hOtherG219 : otherShmSlotsUnchanged sG s219 P.L.shmLayout shmSlotIdx.toNat :=
        otherShmSlotsUnchanged_trans
          (fun j hj _ => readShmSlice_eq_of_shmUnchanged hG.1 hInv202 (srv_shmUnchanged_trans hG.1 hInv148 hInv202 hShm148 hShm202) hj (by omega))
          hOther219
      exact hc s219 tr202 outSurfs ⟨hInv219, hGap219⟩ hPc219 hx15_219 hx9_219 hReqId219
        (hOs219.trans (hOs202.trans hOs148)) (hDev219.trans (hDev202.trans hDev148))
        hEvalOk (by rw [← hOutBss, readBytes_len, hShmF.2.2.2]) (by rw [hShmF.2.2.2, hOutSlice219, hOutBss]) hOtherG219 hEx)

end Vane.Proofs.Elf.ServerRequest
