module

public import Vane.Proofs.Elf.Spatial.Step
import Vane.Proofs.Elf.Spatial.Exec
import Vane.Proofs.Elf.Spatial.Resp
import Vane.Proofs.Elf.Spatial.Guard
import Vane.Proofs.Elf.Core.OnnxRequestComb
import Vane.Proofs.Elf.Server.LoadLoop
import all Vane.Proofs.Elf.Spatial.Decode
import all Vane.Proofs.Elf.Spatial.Inv

public section

/-!
# Spatially Tiled `VaneServer` Per-Request `Responsive` Proof (`Vane.Proofs.Elf.SpatialServerRequest`)

Proves **Clause (3)** of `S_vaneServer_e2e_sound` (`sp_responsive`): from any state satisfying
`SpatialServerInv P () s tr` at `req_loop` (`pcAt 56`), every valid `OnnxServerReq` followed by
arbitrary `trailing` bytes is handled under arbitrary short `read`/`write` splits and finite
`-EINTR` interruptions, executing `P.L.tileSteps.length` ANE tile invocations per accepted frame
via `Core.OnnxRequestComb.onnx_responsive_core`.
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
open Vane.Proofs.Elf.Core.OnnxFramingComb
open Vane.Proofs.Elf.Core.OnnxRequestComb
open Vane.Proofs.Elf.ServerLoadLoop
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.SpatialServerDecode
open Vane.Proofs.Elf.SpatialServerLayout
open Vane.Proofs.Elf.SpatialServerLoader
open Vane.Proofs.Elf.SpatialServerInv
open Vane.Proofs.Elf.SpatialServerResp
open Vane.Proofs.Elf.SpatialServerGuard
open Vane.Proofs.Elf.SpatialServerStep
open Vane.Proofs.Elf.SpatialServerExec

private theorem spReqDispatchFetches {m : Arm64.Memory} (hc : SpCodeLoaded m) :
    ReqDispatchFetches m 78 97 198 0x20c#64 0x1b8#64 :=
  { fetchTag := fun k hk => by match k with | 0|1|2 => exact hc.fetch_eq (by decide) rfl | _+3 => omega
    fetchSlot := fun k hk => by match k with | 0|1|2|3|4|5|6 => exact hc.fetch_eq (by decide) rfl | _+7 => omega
    resp20 := fun k hk => by
      match k with
      | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14|15|16|17|18|19|20|21|22|23 => exact hc.fetch_eq (by decide) rfl
      | _ + 24 => omega
    hBadTag := by unfold pcAt; decide
    hBadSlot := by unfold pcAt; decide }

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
  rintro ⟨req, trailing⟩ ⟨⟨ctx, shmBase, hExec, hPc, hOpenCnt, hCloseCnt, hSlotsOut⟩, _hRun, hValidReq, hUnread, hShmPre⟩
  have hB := spBss_bounds P; have hShmF := spShmLayout_fields P; have hWf := P.L.shmLayout_wf
  let ExecInv : VaneState → Prop := fun st => SpatialExecInv P ctx st P.L.numSlots shmBase
  refine onnx_responsive_core (ExecInv := ExecInv) (SrvInv := SpatialServerInv P)
    (pcReq := 56) (pcTag := 78) (pcSlot := 97) (pcBase := 198)
    (offBadTag := 0x20c#64) (offBadSlot := 0x1b8#64)
    (reqBuf := spBssAddr P.L P.L.reqBufBssOff) (shmBase := shmBase)
    hShmF.1 hShmF.2.1 ⟨hWf.2.2.2.2.1, hWf.2.2.2.2.2.1⟩ hExec hValidReq hUnread hShmPre
    (fun s0 h0 => ⟨h0.running, h0.stdinQueueNil, h0.x19_eq, h0.x28_eq, spReqDispatchFetches h0.memOk.codeLoaded,
      h0.memOk.canRead_bss (by omega),
      by rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, spBssAddr_add]; exact h0.memOk.canRead_bss (by omega),
      spCfg_read64_at h0.memOk 16 P.L.shmLayout.slotStride⟩)
    (fun h0 hrun hmem hfs hane hcs => spatialExecInv_of_unchanged h0 hrun hmem hfs hane hcs)
    (fun h0 h1 _ => sp_shmUnchanged_trans h0 h1)
    (fun h0 h1 hm => sp_shmUnchanged_of_readBytes h0 h1 fun _ _ => by rw [hm])
    (fun h0 h1 hu hslot hfit => sp_readShmSlice_eq_of_shmUnchanged h0 h1 hu hslot hfit)
    (fun {s0 slot} h0 hslot => by
      have hInLe := hWf.2.2.2.2.1; have hTotGe := hWf.2.2.2.2.2.2.1
      have hFit : slot * P.L.shmLayout.slotStride + P.L.shmLayout.inBytes ≤ P.L.shmLayout.totalSize := by
        have h1 := Nat.mul_le_mul_right P.L.shmLayout.slotStride (show slot + 1 ≤ P.L.shmLayout.numSlots by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      exact ⟨by rw [hShmF.2.2.1]; exact h0.shmMapped.canRead_shm (by omega),
        by rw [sp_readShmSlice_mapped h0 (by omega) (by omega), Nat.add_zero]⟩)
    (fun h1 hPc1 hAne1 hTr1 hOpen0 hClose0 =>
      ⟨ctx, shmBase, h1, hPc1,
        by rw [hTr1, aneOpenCount_append, hOpenCnt, hOpen0]; omega,
        by rw [hTr1, aneCloseCount_append, hCloseCnt, hClose0],
        fun fd hf => by rw [hAne1]; exact hSlotsOut fd hf⟩)
    (fun hUn done hc => sp_read_hdr_from_56 hExec hPc hUn fun s78 hi78 hpc78 hx15 ht hr hd ha hs he =>
      hc s78 hi78 hpc78 hx15 ht (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, spBssAddr_add]; exact hr) hd ha hs he)
    (fun {sT reqId shmSlotIdx rest} hT hPcT hx15 ht hr hd done hc =>
      sp_read_payload_from_78 (reqId := reqId) (shmSlotIdx := shmSlotIdx) hT hPcT hx15 ht
        (by simpa [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, spBssAddr_add] using hr) hd
        fun s97 hi97 hpc97 hx15' hr' hs' hd' ha' hsh' he' =>
          hc s97 hi97 hpc97 hx15'
            (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, spBssAddr_add]; exact hr')
            (by rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, spBssAddr_add]; exact hs') hd' ha' hsh' he')
    (fun hG hPcG hx15 hRd hFb done hc =>
      sp_fp16_guard_run hG hPcG hx15 (by rwa [← hShmF.2.2.1]) (by rwa [← hShmF.2.2.1]) hc)
    (fun hE hPcE hx11 hr done hc =>
      sp_build_err_and_send_run hE hPcE hx11
        (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, spBssAddr_add] at hr; exact hr) hc)
    (fun hD hPcD hx15 hx9 hr done hc =>
      sp_build_slot_done_and_send_run hD hPcD hx15 hx9
        (by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, spBssAddr_add] at hr; exact hr) hc)
    (fun {sG reqId shmSlotIdx frame} hG hPcG hSlotLt2 hValidFrame hFP hx15G hInBytesEq hReqIdG hSlotG done hc => by
      obtain ⟨outSurfs, hEvalOk, ⟨W⟩⟩ := hWitness frame hValidFrame hFP
      refine sp_shm_in_copy_run hSlotLt2 hG hPcG hx15G ?_
      intro s139 hInv139 hPc139 hOs139 hDev139 hInCopied hBssPres139 hShm139
      have hInFlat : s139.cpu.mem.readBytes (spBssAddr P.L P.L.inBaseBssOff) P.L.totalInputBytes =
          surfaceToBytes (frame[0]'(by rw [W.frameSz]; omega)) := by
        rw [hInCopied, ← hShmF.2.2.1, hInBytesEq]
        have hF1 : frame.toList = [frame[0]'(by rw [W.frameSz]; omega)] := by
          have hlen : frame.toList.length = 1 := by rw [Array.length_toList]; exact W.frameSz
          match hl : frame.toList with
          | [x] =>
            have hx : frame[0]'(by rw [W.frameSz]; omega) = x := by rw [← Array.getElem_toList]; simp [hl]
            rw [hx]
          | [] | _ :: _ :: _ => simp [hl] at hlen
        unfold surfacesToBytes; rw [hF1]; simp
      refine sp_exec_frame_run hKind W hInv139 hPc139 hInFlat ?_
      intro s187 tr187 hInv187 hPc187 hOs187 hDev187 hOutBss hReqPres187 hShm187 hEx
      have hReqId187 : s187.cpu.mem.read64 (spBssAddr P.L (P.L.reqBufBssOff + 8)) = reqId.toBitVec := by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, spBssAddr_add] at hReqIdG
        rw [← hReqIdG]; apply read64_eq_of_read8; intro b hb
        rw [spBssAddr_add, show P.L.reqBufBssOff + 8 + b = P.L.reqBufBssOff + (8 + b) by omega,
            hReqPres187 (8 + b) (by omega), hBssPres139 _ (by omega) (Or.inl (by omega))]
      have hSlot187 : s187.cpu.mem.read32 (spBssAddr P.L (P.L.reqBufBssOff + 16)) = BitVec.ofNat 32 shmSlotIdx.toNat := by
        rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, spBssAddr_add] at hSlotG
        have hbv : BitVec.ofNat 32 shmSlotIdx.toNat = shmSlotIdx.toBitVec :=
          BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt shmSlotIdx.toBitVec.isLt)
        rw [hbv, ← hSlotG]; apply read32_eq_of_read8; intro b hb
        rw [spBssAddr_add, show P.L.reqBufBssOff + 16 + b = P.L.reqBufBssOff + (16 + b) by omega,
            hReqPres187 (16 + b) (by omega), hBssPres139 _ (by omega) (Or.inl (by omega))]
      refine sp_shm_out_copy_run hSlotLt2 hInv187 hPc187 hSlot187 ?_
      intro s198 hInv198 hPc198 hx15_198 hx9_198 hOs198 hDev198 hBssPres198 hOutSlice198 hOther198
      have hReqId198 : s198.cpu.mem.read64 (spBssAddr P.L P.L.reqBufBssOff + 8#64) = reqId.toBitVec := by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, spBssAddr_add, ← hReqId187]
        apply read64_eq_of_read8; intro b hb; rw [spBssAddr_add]; exact hBssPres198 _ (by omega)
      have hOtherG198 : otherShmSlotsUnchanged sG s198 P.L.shmLayout shmSlotIdx.toNat :=
        otherShmSlotsUnchanged_trans
          (sp_otherShmSlotsUnchanged_of_shmUnchanged hG hInv187 (sp_shmUnchanged_trans hG hInv139 hShm139 hShm187) shmSlotIdx.toNat)
          hOther198
      exact hc s198 tr187 outSurfs hInv198 hPc198 hx15_198 hx9_198 hReqId198
        (hOs198.trans (hOs187.trans hOs139)) (hDev198.trans (hDev187.trans hDev139))
        hEvalOk (by rw [← hOutBss, readBytes_len, hShmF.2.2.2]) (by rw [hShmF.2.2.2, hOutSlice198, hOutBss]) hOtherG198 hEx)

end Vane.Proofs.Elf.SpatialServerRequest
