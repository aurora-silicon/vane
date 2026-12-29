module


import all Vane.Proofs.Elf.LlmStepRules
public import Vane.Proofs.Elf.LlmInv
import all Vane.Proofs.Elf.LlmInv
import Vane.Proofs.Elf.LlmRequestHelpers
import Vane.Proofs.Elf.ServerInv
import Vane.Proofs.Elf.LlmDecodeCoreHelpers

public section

/-!
# Persistent LLM `VaneServer` Per-Request Dispatch (`Vane.Proofs.Elf.LlmRequestDispatch`)

Clause (3) (`llm_responsive`): full `AsmCore.Process.Responsive`
per-request handling at `LlmServerInv` (`pcAt 96`) for all 4
`LlmServerReq` kinds (`freeSlot`, `prefillChunk`, `decodeBatch`, `badTag`)
under arbitrary short `read`/`write` splits and finite `-EINTR`.
-/

namespace Vane.Proofs.Elf.LlmRequest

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
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmInv
open Vane.Proofs.Elf.LlmDecodeCore


-- ============================================================================
-- 4. Clause (3): Per-Request `Responsive` (`llm_responsive`)
-- ============================================================================

set_option maxHeartbeats 2400000 in
/-- **Clause (3)** of `S_vaneServer_e2e_sound` for the persistent LLM `VaneServer`:
    handles `.freeSlot`, `.prefillChunk`, `.decodeBatch`, and `.badTag` under arbitrary short
    `read`/`write` splits and finite `-EINTR`, matching `llmServerSpecStep` and `llmServerShmPost`. -/
@[expose] def llmReqDone {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    (σ : LlmServerState) (s : VaneState) (tr : List VaneEffect)
    (req : LlmServerReq) (trailing : List (BitVec 8)) :
    VaneState → List VaneEffect → Prop :=
  fun s1 tr1 => (∃ extra, tr1 = tr ++ extra) →
    s1.cpu.status = .Running ∧
    s1.cpu.os.fs.unreadStdin = trailing ∧
    stderrDelta s.cpu.os s1.cpu.os = [] ∧
    aneLoadCount (tr1.drop tr.length) = 0 ∧
    match llmServerSpecStep spec srv.execCounts σ req with
    | .ok σ' resp expectedExecs =>
      LlmServerInv P σ' s1 tr1 ∧
      stdoutDelta s.cpu.os s1.cpu.os = encodeVaneResponse resp ∧
      accelExecCount (tr1.drop tr.length) = expectedExecs ∧
      llmServerShmPost spec srv.execCounts P.L.bundle.shmLayout σ req resp s s1
    | .reject errCode =>
      LlmServerInv P σ s1 tr1 ∧
      stdoutDelta s.cpu.os s1.cpu.os = encodeErrResponse (LlmServerReq.reqId req) errCode ∧
      accelExecCount (tr1.drop tr.length) = 0 ∧
      shmUnchanged s s1

theorem llm_finish_err {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {σ : LlmServerState} {s s' : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {req : LlmServerReq} {trailing : List (BitVec 8)}
    {errCode : UInt32} {ev : List TraceEvent}
    (hOpenCnt : aneOpenCount tr = P.L.bundle.numProgs)
    (hCloseCnt : aneCloseCount tr = 0)
    (hSlotsOut : ∀ fd : BitVec 64, (∀ j < P.L.bundle.numProgs, fd ≠ BitVec.ofNat 64 (5 + j)) → s.dev.ane.slots fd = none)
    (hStep : llmServerSpecStep spec srv.execCounts σ req = .reject errCode)
    (hInv' : LlmExecInv P ctx σ s' P.L.bundle.numProgs wBase shmBase)
    (hPc' : s'.cpu.pc = pcAt 96)
    (hDrop' : s'.cpu.os.fs.stdin.drop s'.cpu.os.fs.stdinPos = trailing)
    (hAne' : s'.dev.ane = s.dev.ane)
    (hShm' : shmUnchanged s s')
    (hTr' : s'.cpu.os.trace = s.cpu.os.trace ++ ev)
    (hOut' : stdoutBytesOfTrace ev = encodeErrResponse (LlmServerReq.reqId req) errCode)
    (hErr' : stderrBytesOfTrace ev = []) :
    VaneServerStepReachesTrace .h17 (llmReqDone P σ s tr req trailing) s' tr := by
  have hD := stdoutStderrDelta_of_append hTr'
  apply srv_reaches_refl; intro _
  refine ⟨hInv'.running, by rw [unreadStdin_eq_drop hInv'.stdinQueueNil, hDrop'],
    by simpa [hErr'] using hD.2, by simp [aneLoadCount], ?_⟩
  rw [hStep]
  exact ⟨⟨ctx, wBase, shmBase, hInv', hPc', hOpenCnt, hCloseCnt, fun fd hf => by rw [hAne']; exact hSlotsOut fd hf⟩,
    by simpa [hOut'] using hD.1, by simp [accelExecCount], hShm'⟩

theorem llm_finish_ok {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {σ σ' : LlmServerState} {s s' : VaneState} {tr tr' : List VaneEffect}
    {wBase shmBase : BitVec 64} {req : LlmServerReq} {trailing : List (BitVec 8)}
    {resp : VaneResponse} {expectedExecs : Nat} {ev : List TraceEvent}
    (hOpenCnt : aneOpenCount tr = P.L.bundle.numProgs)
    (hCloseCnt : aneCloseCount tr = 0)
    (hSlotsOut : ∀ fd : BitVec 64, (∀ j < P.L.bundle.numProgs, fd ≠ BitVec.ofNat 64 (5 + j)) → s.dev.ane.slots fd = none)
    (hStep : llmServerSpecStep spec srv.execCounts σ req = .ok σ' resp expectedExecs)
    (hInv' : LlmExecInv P ctx σ' s' P.L.bundle.numProgs wBase shmBase)
    (hPc' : s'.cpu.pc = pcAt 96)
    (hDrop' : s'.cpu.os.fs.stdin.drop s'.cpu.os.fs.stdinPos = trailing)
    (hAne' : s'.dev.ane = s.dev.ane)
    (hShmP' : llmServerShmPost spec srv.execCounts P.L.bundle.shmLayout σ req resp s s')
    (hTr' : s'.cpu.os.trace = s.cpu.os.trace ++ ev)
    (hOut' : stdoutBytesOfTrace ev = encodeVaneResponse resp)
    (hErr' : stderrBytesOfTrace ev = [])
    (hEx' : accelExecCount tr' = accelExecCount tr + expectedExecs)
    (hOp' : aneOpenCount tr' = aneOpenCount tr)
    (hLd' : aneLoadCount tr' = aneLoadCount tr)
    (hCl' : aneCloseCount tr' = aneCloseCount tr) :
    VaneServerStepReachesTrace .h17 (llmReqDone P σ s tr req trailing) s' tr' := by
  have hD := stdoutStderrDelta_of_append hTr'
  apply srv_reaches_refl; intro hPref
  have hDropCnts := trace_drop_counts hPref hLd' hEx'
  refine ⟨hInv'.running, by rw [unreadStdin_eq_drop hInv'.stdinQueueNil, hDrop'],
    by simpa [hErr'] using hD.2, hDropCnts.1, ?_⟩
  rw [hStep]
  exact ⟨⟨ctx, wBase, shmBase, hInv', hPc', hOp'.trans hOpenCnt, hCl'.trans hCloseCnt,
    fun fd hf => by rw [hAne']; exact hSlotsOut fd hf⟩,
    by simpa [hOut'] using hD.1, hDropCnts.2, hShmP'⟩

theorem zext_u32_to_u64 (x : UInt32) : x.toBitVec.zeroExtend 64 = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]

theorem llm_responsive_badTag {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {ctx : LlmLoadedCtx P.L} {σ : LlmServerState} {s : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {hdr : VanePacketHeader} {trailing : List (BitVec 8)}
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hpc : s.cpu.pc = pcAt 96)
    (hOpenCnt : aneOpenCount tr = P.L.bundle.numProgs)
    (hCloseCnt : aneCloseCount tr = 0)
    (hSlotsOut : ∀ fd : BitVec 64, (∀ j < P.L.bundle.numProgs, fd ≠ BitVec.ofNat 64 (5 + j)) → s.dev.ane.slots fd = none)
    (hValidReq : validLlmServerReq spec σ (.badTag hdr))
    (hDrop0 : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = encodeLlmServerReq (.badTag hdr) ++ trailing) :
    VaneServerStepReachesTrace .h17 (llmReqDone P σ s tr (.badTag hdr) trailing) s tr := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hReqGe := P.L.bssBounds.reqBuf_ge_decode
  have hFinishErr := fun {s' errCode ev} => llm_finish_err (P := P) (ctx := ctx) (σ := σ) (s := s) (s' := s') (tr := tr)
    (wBase := wBase) (shmBase := shmBase) (req := .badTag hdr) (trailing := trailing) (errCode := errCode) (ev := ev)
    hOpenCnt hCloseCnt hSlotsOut
  rcases hValidReq with ⟨hNe2, hNe3, hNe4⟩
  refine llm_read_hdr_from_96 (hdr := hdr) (rest := trailing) hinv hpc hDrop0 ?_
  intro s1 h1_inv h1pc h1Tag h1ReqId h1Drop h1Ane h1Shm ⟨ev1, h1Tr, h1Out, h1Err⟩
  have h1mem := h1_inv.memOk; have h1code := h1mem.codeLoaded
  have hCfg6 := llmCfg_bss_at h1mem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hTagNe : ∀ (c : UInt32), hdr.tag ≠ c → (hdr.tag.toBitVec.zeroExtend 64 == BitVec.ofNat 64 c.toNat) = false := fun c hne =>
    beq_false_of_ne fun heq => hne (by
        apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
        rw [zext_u32_to_u64] at heq
        have h1 := congrArg BitVec.toNat heq
        have h1Lt : hdr.tag.toNat < 2 ^ 64 := Nat.lt_trans hdr.tag.toBitVec.isLt (by decide)
        have h2Lt : c.toNat < 2 ^ 64 := Nat.lt_trans c.toBitVec.isLt (by decide)
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h1Lt, Nat.mod_eq_of_lt h2Lt] at h1
        exact h1)
  refine ls_ldr64 103 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
    (llmBssAddr P.L P.L.bundle.bss.reqBufOff) h1_inv.running h1pc h1code (by rw [h1_inv.x19_eq]) hCfg6.1 hCfg6.2.1 ?_
  refine ls_ldr32 104 .x10 .x9 0#64 (llmBssAddr P.L P.L.bundle.bss.reqBufOff) hdr.tag.toBitVec
    (by simp [h1_inv.running]) rfl h1code (by simp [readReg64_writeReg64_gpr]) (llmBss_canRead h1mem (by omega)) h1Tag ?_
  refine ls_cmpImm 105 .x10 2#12 false (by simp [h1_inv.running]) rfl h1code ?_
  refine ls_bCond_false 106 .EQ 0x88#64 (by simp [h1_inv.running]) rfl h1code
    (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
          show (10#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          show BitVec.zeroExtend 64 2#12 = BitVec.ofNat 64 TAG_PREFILL_CHUNK.toNat from rfl]
        rw [(condHolds_after_cmp64 _ _).1]; exact hTagNe TAG_PREFILL_CHUNK hNe2) ?_
  refine ls_cmpImm 107 .x10 3#12 false (by simp [h1_inv.running]) rfl h1code ?_
  refine ls_bCond_false 108 .EQ 0x2a0#64 (by simp [h1_inv.running]) rfl h1code
    (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
          show (10#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          show BitVec.zeroExtend 64 3#12 = BitVec.ofNat 64 TAG_DECODE_BATCH.toNat from rfl]
        rw [(condHolds_after_cmp64 _ _).1]; exact hTagNe TAG_DECODE_BATCH hNe3) ?_
  refine ls_cmpImm 109 .x10 4#12 false (by simp [h1_inv.running]) rfl h1code ?_
  refine ls_bCond_false 110 .EQ 0xc#64 (by simp [h1_inv.running]) rfl h1code
    (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
          show (10#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          show BitVec.zeroExtend 64 4#12 = BitVec.ofNat 64 TAG_FREE_SLOT.toNat from rfl]
        rw [(condHolds_after_cmp64 _ _).1]; exact hTagNe TAG_FREE_SLOT hNe4) ?_
  refine ls_movz 111 .x11 5#16 0 5#64 (by simp [h1_inv.running]) rfl h1code ?_
  refine ls_b 112 492 0x5f0#64 (by simp [h1_inv.running]) rfl h1code ?_
  apply srv_with_state; intro s2 hs2
  have h2_inv : LlmExecInv P ctx σ s2 P.L.bundle.numProgs wBase shmBase :=
    llmExecInv_of_unchanged h1_inv (by rw [hs2]; simp [h1_inv.running]) (by rw [hs2]; rfl) (by rw [hs2]; rfl) (by rw [hs2])
      (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs2, readReg64_writeReg64_gpr])
  refine llm_send_err_from_492 (reqId := hdr.reqId) (errCode := ERR_BAD_TAG) h2_inv (by rw [hs2]; rfl)
    (by rw [hs2]; simp [readReg64_writeReg64_gpr]; rfl) (by rw [hs2]; exact h1ReqId) ?_
  intro s3 h3_inv h3pc h3fs h3ane h3shm ⟨ev2, h3tr, h3out, h3err⟩
  exact hFinishErr (errCode := ERR_BAD_TAG) (ev := ev1 ++ ev2) rfl h3_inv h3pc
    (by rw [h3fs, hs2]; exact h1Drop) (h3ane.trans (by rw [hs2]; exact h1Ane))
    (llm_shmUnchanged_trans hinv h1_inv h3_inv h1Shm (llm_shmUnchanged_trans h1_inv h2_inv h3_inv
      (llmShmUnchanged_of_readBytes h1_inv h2_inv fun _ _ => by rw [hs2]; rfl) h3shm))
    (by rw [h3tr, hs2]; change s1.cpu.os.trace ++ ev2 = _; rw [h1Tr, List.append_assoc])
    (by rw [stdoutBytesOfTrace_append, h1Out, h3out]; simp; rfl)
    (by rw [stderrBytesOfTrace_append, h1Err, h3err]; rfl)
end Vane.Proofs.Elf.LlmRequest
