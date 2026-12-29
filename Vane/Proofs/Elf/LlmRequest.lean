module


import all Vane.Proofs.Elf.LlmStepRules
public import Vane.Proofs.Elf.LlmInv
import all Vane.Proofs.Elf.LlmInv
import Vane.Proofs.Elf.LlmRequestHelpers
import Vane.Proofs.Elf.ServerInv
import Vane.Proofs.Elf.ServerSyscalls
import Vane.Proofs.Elf.LlmDecodeBatchValidate
import Vane.Proofs.Elf.LlmDecodeCoreHelpers
import Vane.Proofs.Elf.LlmLeafLoopsIo
import Vane.Proofs.Elf.LlmStartupShutdownSyscalls

public section

/-!
# Persistent LLM `VaneServer` Request Loop & Shutdown Proofs (`Vane.Proofs.Elf.LlmRequest`)

Proves:
- **Clause (3)** (`llm_responsive`): full `AsmCore.Process.Responsive` per-request handling at
  `LlmServerInv` (`pcAt 96`) for all 4 `LlmServerReq` kinds (`freeSlot`, `prefillChunk`,
  `decodeBatch`, `badTag`) under arbitrary short `read`/`write` splits and finite `-EINTR`.
- **Clause (4)** (`llm_shutdown_eof`): clean `EOF` shutdown (`exitCode = 0`, balanced ANE fds).
- **Clause (5)** (`llm_shutdown_trunc`): `IsTruncatedFrame` shutdown (`exitCode = 1`, zero
  spurious execs, empty deltas, balanced ANE fds).

The shared helpers live in `LlmRequestHelpers` and per-request dispatch in
`LlmRequestDispatch` (re-exported above); this module owns the shutdown clauses.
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
open Vane.Proofs.Elf.ServerSyscalls
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmInv
open Vane.Proofs.Elf.LlmStartupShutdown
open Vane.Proofs.Elf.LlmDecodeCore
open Vane.Proofs.Elf.LlmDecodeBatch


-- ============================================================================
-- 5. Clause (4): Clean `EOF` Shutdown (`llm_shutdown_eof`)
-- ============================================================================

/-- **Clause (4)** of `S_vaneServer_e2e_sound`: clean `EOF` on `unreadStdin = []` exits cleanly
    with `exitCode = 0#64`, empty stdout/stderr deltas, zero loads/execs, balanced ANE fds,
    and `allAneFdsClosed`. -/
theorem llm_shutdown_eof {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {σ : LlmServerState} {s : VaneState} {tr : List VaneEffect}
    (hInvS : LlmServerInv P σ s tr)
    (_hRun : s.cpu.status = .Running)
    (hEof : s.cpu.os.fs.unreadStdin = []) :
    VaneServerStepReachesTrace .h17
      (fun sf trf =>
        ∃ out, AsmCore.Process.ProcessTerminatedOutcome (vaneServerMachine .h17) sf out ∧
          out.exitCode = 0#64 ∧
          out.signal = none ∧
          stdoutDelta s.cpu.os sf.cpu.os = [] ∧
          stderrDelta s.cpu.os sf.cpu.os = [] ∧
          aneLoadCount (trf.drop tr.length) = 0 ∧
          accelExecCount (trf.drop tr.length) = 0 ∧
          aneOpenCount trf = aneCloseCount trf ∧
          allAneFdsClosed sf.dev.ane)
      s tr := by
  rcases hInvS with ⟨ctx, wBase, shmBase, hinv, hpc, hOpenCnt, hCloseCnt, hSlotsOut⟩
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hmem := hinv.memOk; have hcode := hmem.codeLoaded
  have hCfg6 := llmCfg_bss_at hmem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  rcases hinv.fd0 with ⟨d0, hfd0, hdk0, hdr0⟩
  have hDrop : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = [] := by
    rwa [unreadStdin_eq_drop hinv.stdinQueueNil] at hEof
  refine ls_ldr64 96 .x0 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
    (llmBssAddr P.L P.L.bundle.bss.reqBufOff) hinv.running hpc hcode (by rw [hinv.x19_eq]) hCfg6.1 hCfg6.2.1 ?_
  refine ls_movz 97 .x1 16#16 0 16#64 (by simp [hinv.running]) rfl hcode ?_
  refine ls_movz 98 .x2 1#16 0 1#64 (by simp [hinv.running]) rfl hcode ?_
  refine ls_bl 99 541 0x6e8#64 (by simp [hinv.running]) rfl hcode ?_
  apply srv_with_state; intro s0 hs0
  have h0_mem : s0.cpu.mem = s.cpu.mem := by rw [hs0]; rfl
  have h0_os : s0.cpu.os = s.cpu.os := by rw [hs0]; rfl
  have h0_dev : s0.dev = s.dev := by rw [hs0]
  have hva : (llmBssAddr P.L P.L.bundle.bss.reqBufOff).toNat + 16 ≤ USER_VA_LIMIT := by
    unfold llmBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  refine fn_read_exact_clean_eof (dst := llmBssAddr P.L P.L.bundle.bss.reqBufOff) (retPc := pcAt 100)
    (allowClean := 1#64) (len := 16) (d0 := d0) (by decide) hva (by decide)
    (by rw [hs0]; simp [hinv.running]) (by rw [hs0]; rfl) (h0_mem ▸ hcode)
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [h0_os]; exact hfd0) hdk0 hdr0 (by rw [h0_os]; exact hDrop) (by rw [h0_os]; exact hinv.stdinQueueNil) ?_
  intro s1 h1r h1pc h1x0 h1mem' h1os' h1ane' h1reg
  have h1mem : s1.cpu.mem = s.cpu.mem := h1mem'.trans h0_mem
  have h1os : s1.cpu.os = s.cpu.os := h1os'.trans h0_os
  have h1ane : s1.dev.ane = s.dev.ane := h1ane'.trans (by rw [h0_dev])
  have h1_inv : LlmExecInv P ctx σ s1 P.L.bundle.numProgs wBase shmBase :=
    llmExecInv_of_unchanged hinv h1r h1mem (by rw [h1os]) h1ane fun r hr => by
      have hne : ∀ k < 15, r ≠ BitVec.ofNat 5 k := fun k hk heq => by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          (have := congrArg BitVec.toNat heq; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
      rw [h1reg r (hne 0 (by omega)) (hne 1 (by omega)) (hne 2 (by omega)) (hne 8 (by omega))
          (hne 9 (by omega)) (hne 10 (by omega)) (hne 11 (by omega)) (hne 12 (by omega)) (hne 14 (by omega)), hs0]
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr]
  -- Steps 100..101 (`b.eq 505`), 505..506 (`x24 := 0; b 510`), then `llm_cleanup_mapped_run`!
  refine ls_cmpImm 100 .x0 1#12 false h1r h1pc (h1mem ▸ hcode) ?_
  refine ls_bCond_true 101 505 .EQ 0x650#64 (by simp [h1r]) rfl (h1mem ▸ hcode)
    (by simp only [setPC_pstate, setPState_pstate, h1x0, show BitVec.zeroExtend 64 1#12 = 1#64 from rfl]
        rw [(condHolds_after_cmp64 _ _).1]; decide) ?_
  refine ls_movz 505 (.gpr 24#5) 0#16 0 0#64 (by simp [h1r]) rfl (h1mem ▸ hcode) ?_
  refine ls_b 506 510 0x10#64 (by simp [h1r]) rfl (h1mem ▸ hcode) ?_
  apply srv_with_state; intro s2 hs2
  have h2_inv : LlmExecInv P ctx σ s2 P.L.bundle.numProgs wBase shmBase :=
    llmExecInv_of_unchanged h1_inv (by rw [hs2]; simp [h1r]) (by rw [hs2]; rfl) (by rw [hs2]; rfl) (by rw [hs2])
      (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs2, readReg64_writeReg64_gpr])
  exact llm_cleanup_mapped_run (target := .h17) (exitCode := 0#64) (osBefore := s.cpu.os) (trBefore := tr)
    (by decide) h2_inv (by rw [hs2]; rfl) (by rw [hs2]; simp [readReg64_writeReg64_gpr])
    hOpenCnt hCloseCnt (fun fd hf => by rw [hs2]; change s1.dev.ane.slots fd = none; rw [h1ane]; exact hSlotsOut fd hf)
    rfl ⟨[], by rw [hs2]; change s1.cpu.os.trace = _; rw [h1os]; simp, rfl, rfl⟩

-- ============================================================================
-- 6. Clause (5): Truncated Framing Shutdown (`llm_shutdown_trunc`)
-- ============================================================================

private theorem llm_finish_trunc_at_507 {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {σ : LlmServerState} {s0 s : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64}
    (hInv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hPc : s.cpu.pc = pcAt 507)
    (hOpenCnt : aneOpenCount tr = P.L.bundle.numProgs)
    (hCloseCnt : aneCloseCount tr = 0)
    (hSlotsOut : ∀ fd, (∀ j < P.L.bundle.numProgs, fd ≠ BitVec.ofNat 64 (5 + j)) → s.dev.ane.slots fd = none)
    (hOsDelta : ∃ ev, s.cpu.os.trace = s0.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) :
    VaneServerStepReachesTrace .h17
      (fun sf trf =>
        ∃ out, AsmCore.Process.ProcessTerminatedOutcome (vaneServerMachine .h17) sf out ∧
          out.exitCode = 1#64 ∧
          out.signal = none ∧
          stdoutDelta s0.cpu.os sf.cpu.os = [] ∧
          stderrDelta s0.cpu.os sf.cpu.os = [] ∧
          aneLoadCount (trf.drop tr.length) = 0 ∧
          accelExecCount (trf.drop tr.length) = 0 ∧
          aneOpenCount trf = aneCloseCount trf ∧
          allAneFdsClosed sf.dev.ane)
      s tr := by
  refine ls_movz 507 (.gpr 24#5) 1#16 0 1#64 hInv.running hPc hInv.memOk.codeLoaded ?_
  refine ls_b 508 510 0x8#64 (by simp [hInv.running]) rfl hInv.memOk.codeLoaded ?_
  apply srv_with_state; intro s1 hs1
  have h1_inv : LlmExecInv P ctx σ s1 P.L.bundle.numProgs wBase shmBase :=
    llmExecInv_of_unchanged hInv (by rw [hs1]; simp [hInv.running]) (by rw [hs1]; rfl) (by rw [hs1]; rfl) (by rw [hs1])
      (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs1, readReg64_writeReg64_gpr])
  exact llm_cleanup_mapped_run (target := .h17) (exitCode := 1#64) (osBefore := s0.cpu.os) (trBefore := tr)
    (by decide) h1_inv (by rw [hs1]; rfl) (by rw [hs1]; simp [readReg64_writeReg64_gpr])
    hOpenCnt hCloseCnt (fun fd hf => by rw [hs1]; exact hSlotsOut fd hf) rfl
    (by rcases hOsDelta with ⟨ev, h1, h2, h3⟩; exact ⟨ev, by rw [hs1]; exact h1, h2, h3⟩)

set_option maxHeartbeats 800000 in
private theorem fn_read_loop_trunc_fs {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (n : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {dst retPc allowClean : BitVec 64}
      {got rem : Nat} {avail : List (BitVec 8)} {d0 : AsmCore.FdEntry},
      s.dev.eintrBudget + avail.length ≤ n →
      avail.length < rem →
      dst.toNat + rem ≤ USER_VA_LIMIT →
      got + rem < 2 ^ 64 →
      (allowClean = 0#64 ∨ 0 < got + avail.length) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 546 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x9 = dst →
      s.cpu.readReg64 .x10 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 .x11 = BitVec.ofNat 64 got →
      s.cpu.readReg64 .x12 = allowClean →
      s.cpu.readReg64 .x14 = -EINTR →
      s.cpu.readReg64 (.gpr 30#5) = retPc →
      s.cpu.mem.canWrite dst rem = true →
      s.cpu.os.fs.fds 0#64 = some d0 →
      d0.kind = .stdio →
      d0.accMode.canRead = true →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = avail →
      s.cpu.os.fs.stdinQueue = [] →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = retPc →
        s'.cpu.readReg64 .x0 = 2#64 →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ a, (∀ j < rem, a ≠ dst + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os.fs.stdinQueue = s.cpu.os.fs.stdinQueue →
        s'.cpu.os.fs.stdioClosed = s.cpu.os.fs.stdioClosed →
        (∃ d0', s'.cpu.os.fs.fds 0#64 = some d0' ∧ d0'.kind = .stdio ∧ d0'.accMode.canRead = true) →
        (∀ fd, fd ≠ 0#64 → s'.cpu.os.fs.fds fd = s.cpu.os.fs.fds fd) →
        s'.dev.ane = s.dev.ane →
        (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 →
          r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 14#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s tr dst retPc allowClean got rem avail d0 hmeas havLt hva hsum hCond
      hrun hpc hcode hx9 hx10 hx11 hx12 hx14 hlr hcw hfd0 hdk0 hdr0 hdrop hqueue hcont
    cases hav : avail with
    | nil =>
      rw [hav] at hdrop hCond havLt
      refine fn_read_loop_eof s.dev.eintrBudget (s := s) (dst := dst) (retPc := retPc)
        (allowClean := allowClean) (got := got) (rem := rem) (d0 := d0)
        (Nat.le_refl _) (by simpa using havLt) hva hrun hpc hcode
        hx9 hx10 hx11 hx12 hx14 hlr hfd0 hdk0 hdr0 hdrop hqueue ?_
      intro s' hrun' hpc' hx0' hmem' hos' hane' hreg'
      have hx0_2 : s'.cpu.readReg64 .x0 = 2#64 := by
        rw [hx0']
        rcases hCond with rfl | hpos
        · simp
        · simp only [List.length_nil, Nat.add_zero] at hpos
          have hgotNe : BitVec.ofNat 64 got ≠ 0#64 :=
            bss_addr_ne_of_disjoint (a := got) (b := 0) (by omega) (by omega) (by decide)
          simp [beq_false_of_ne hgotNe]
      exact hcont s' hrun' hpc' hx0_2 (hmem' ▸ MemFramePreserved.refl _) (fun _ _ => by rw [hmem'])
        (by rw [hos']) (by rw [hos']) ⟨d0, by rw [hos']; exact hfd0, hdk0, hdr0⟩ (fun _ _ => by rw [hos'])
        hane' ⟨[], by simp [hos'], rfl, rfl⟩ hreg'
    | cons b bs =>
      have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
      have hremPos : 0 < rem := by omega
      have hne0 : BitVec.ofNat 64 rem ≠ 0#64 :=
        bss_addr_ne_of_disjoint (a := rem) (b := 0) (by omega) (by omega) (by decide)
      refine ls_cbz_false 546 .x10 0x54#64 hrun hpc hcode (by rw [hx10]; exact hne0) ?_
      refine ls_movz 547 .x0 0#16 0 0#64 (by simp [hrun]) rfl hcode ?_
      refine ls_movReg 548 .x1 .x9 dst (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx9]) ?_
      refine ls_movReg 549 .x2 .x10 (BitVec.ofNat 64 rem) (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx10]) ?_
      refine ls_movz 550 .x8 63#16 0 SYS_READ (by simp [hrun]) rfl hcode ?_
      apply srv_with_state; intro sPre hsPre
      have hPre_run : sPre.cpu.status = .Running := by rw [hsPre]; simp [hrun]
      have hPre_pc : sPre.cpu.pc = pcAt 551 := by rw [hsPre]; rfl
      have hPre_mem : sPre.cpu.mem = s.cpu.mem := by rw [hsPre]; rfl
      have hPre_os : sPre.cpu.os = s.cpu.os := by rw [hsPre]; rfl
      have hPre_dev : sPre.dev = s.dev := by rw [hsPre]
      have hPre_x1 : sPre.cpu.readReg64 .x1 = dst := by rw [hsPre]; simp [readReg64_writeReg64_gpr]
      have hPre_x2 : sPre.cpu.readReg64 .x2 = BitVec.ofNat 64 rem := by rw [hsPre]; simp [readReg64_writeReg64_gpr]
      refine step_srv_read_pipe_avail (idx := 551) (desc := d0) hPre_run hPre_pc
        (hPre_pc ▸ (hPre_mem ▸ hcode).fetch_eq (idx := 551) (by decide) rfl)
        (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
        (by rw [hPre_os]; exact hfd0) hdk0 hdr0
        (by rw [hPre_x1, hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hva)
        (by rw [hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.lt_min.mpr ⟨hremPos, by decide⟩)
        (by rw [hPre_os, hdrop, hav]; rfl)
        (fun k _ hk2 => by
          rw [hPre_x1, hPre_mem]
          have hkle : k ≤ rem := by
            rw [hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hk2
            exact Nat.le_trans hk2 (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _))
          exact (canWrite_split_add (a := k) (b := rem - k) (by simpa [Nat.add_sub_cancel' hkle] using hcw)).1) ?_ ?_
      · intro hbud sve' _
        apply srv_with_state; intro sE hsE
        have hE_run : sE.cpu.status = .Running := by rw [hsE]; simp [hPre_run]
        have hE_mem : sE.cpu.mem = s.cpu.mem := by rw [hsE]; simp [hPre_mem]
        have hE_code : LlmCodeLoaded sE.cpu.mem := hE_mem ▸ hcode
        have hE_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 →
            sE.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h8 => by
          rw [hsE, hsPre]; by_cases h31 : r = 31#5; · subst h31; rfl
          · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
              beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h8]
        have hE_x0 : sE.cpu.readReg64 .x0 = -EINTR := by rw [hsE]; simp [syscallRetState_readReg64]
        refine ls_cmpReg 552 .x0 .x14 hE_run (by rw [hsE]; rfl) hE_code ?_
        refine ls_bCond_true 553 546 .EQ 0xffffffffffffffe4#64 (by simp [hE_run]) rfl (by simpa using hE_code)
          (by simp [(condHolds_after_cmp64 _ _).1, hE_x0, hE_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14]) ?_
        apply srv_with_state; intro sL hsL
        have hL_mem : sL.cpu.mem = s.cpu.mem := by rw [hsL, hsE]; simp [hPre_mem]
        have hL_os : sL.cpu.os = s.cpu.os := by rw [hsL, hsE]; simp [hPre_os]
        refine ih (sL.dev.eintrBudget + avail.length)
          (by rw [hsL, hsE, hPre_dev]; rw [hPre_dev] at hbud; simp [VaneDeviceState.consumeEintr]; omega)
          (dst := dst) (retPc := retPc) (allowClean := allowClean) (got := got) (rem := rem)
          (avail := avail) (d0 := d0)
          (Nat.le_refl _) havLt hva hsum hCond (by rw [hsL]; simp [hE_run]) (by rw [hsL]; rfl) (hL_mem ▸ hcode)
          (by rw [hsL]; simp [hE_reg 9#5 (by decide) (by decide) (by decide) (by decide), hx9])
          (by rw [hsL]; simp [hE_reg 10#5 (by decide) (by decide) (by decide) (by decide), hx10])
          (by rw [hsL]; simp [hE_reg 11#5 (by decide) (by decide) (by decide) (by decide), hx11])
          (by rw [hsL]; simp [hE_reg 12#5 (by decide) (by decide) (by decide) (by decide), hx12])
          (by rw [hsL]; simp [hE_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14])
          (by rw [hsL]; simp [hE_reg 30#5 (by decide) (by decide) (by decide) (by decide), hlr])
          (hL_mem ▸ hcw) (hL_os ▸ hfd0) hdk0 hdr0 (hL_os ▸ hdrop) (hL_os ▸ hqueue) ?_
        intro s' hrun' hpc' hx0' hf' hout' hq' hsc' hfd0' hfds' hane' ⟨ev, htr', ho', he'⟩ hreg'
        refine hcont s' hrun' hpc' hx0' (hL_mem ▸ hf') (fun a ha => (hout' a ha).trans (by rw [hL_mem]))
          (hq'.trans (by rw [hL_os])) (hsc'.trans (by rw [hL_os])) hfd0' (fun fd hfd => (hfds' fd hfd).trans (by rw [hL_os]))
          (hane'.trans (by rw [hsL, hsE, hPre_dev]; rfl)) ⟨ev, by rw [htr', hL_os], ho', he'⟩ ?_
        intro r h0 h1 h2 h8 h9 h10 h11 h12 h14
        rw [hreg' r h0 h1 h2 h8 h9 h10 h11 h12 h14, hsL]; exact hE_reg r h0 h1 h2 h8
      · intro k hk1 hk2 sve' _
        have hkleAv : k ≤ avail.length := by
          rw [hPre_os, hdrop] at hk2; exact Nat.le_trans hk2 (Nat.min_le_right _ _)
        have hkle : k ≤ rem := by omega
        have htakeEq : (sPre.cpu.os.fs.stdin.drop sPre.cpu.os.fs.stdinPos).take k = avail.take k := by
          rw [hPre_os, hdrop]
        have htkLen : (avail.take k).length = k := List.length_take_of_le hkleAv
        have hcwSp : s.cpu.mem.canWrite dst k = true ∧ s.cpu.mem.canWrite (dst + BitVec.ofNat 64 k) (rem - k) = true := by
          have hsp : rem = k + (rem - k) := by omega
          exact canWrite_split_add (hsp ▸ hcw)
        have hfStep := memFramePreserved_writeBytes (m := s.cpu.mem) (addr := dst) (avail.take k) (by rw [htkLen]; exact hcwSp.1)
        apply srv_with_state; intro sR hsR
        have hR_run : sR.cpu.status = .Running := by rw [hsR]; simp [hPre_run]
        have hR_memEq : sR.cpu.mem = s.cpu.mem.writeBytes dst (avail.take k) := by
          rw [hsR]; simp [hPre_mem, hPre_x1, htakeEq]
        have hR_code : LlmCodeLoaded sR.cpu.mem := hR_memEq ▸ hfStep.codeLoaded hcode
        have hR_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 →
            sR.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h8 => by
          rw [hsR, hsPre]; by_cases h31 : r = 31#5; · subst h31; rfl
          · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
              beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h8]
        have hR_x0 : sR.cpu.readReg64 .x0 = BitVec.ofNat 64 k := by rw [hsR]; simp [syscallRetState_readReg64]
        have hkNeEintr : (BitVec.ofNat 64 k == -EINTR) = false := beq_false_of_ne fun heq => by
          have := congrArg BitVec.toNat heq; have hE : (-EINTR : BitVec 64).toNat = 2 ^ 64 - 4 := by decide
          rw [hE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega
        have hkNe0 : BitVec.ofNat 64 k ≠ 0#64 := bss_addr_ne_of_disjoint (a := k) (b := 0) (by omega) (by omega) (by decide)
        refine ls_cmpReg 552 .x0 .x14 hR_run (by rw [hsR]; rfl) hR_code ?_
        refine ls_bCond_false 553 .EQ 0xffffffffffffffe4#64 (by simp [hR_run]) rfl (by simpa using hR_code)
          (by simp [(condHolds_after_cmp64 _ _).1, hR_x0, hR_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14, hkNeEintr]) ?_
        refine ls_cbz_false 554 .x0 0x1c#64 (by simp [hR_run]) rfl (by simpa using hR_code) (by simp [hR_x0, hkNe0]) ?_
        refine ls_cmpImm 555 .x0 0#12 false (by simp [hR_run]) rfl (by simpa using hR_code) ?_
        refine ls_bCond_false 556 .LT 0x24#64 (by simp [hR_run]) rfl (by simpa using hR_code)
          (by simpa [hR_x0] using condHolds_lt_of_lt_2_63 (v := BitVec.ofNat 64 k) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)) ?_
        refine ls_addRegLsl 557 .x9 .x9 .x0 0 (dst + BitVec.ofNat 64 k) (by simp [hR_run]) rfl (by simpa using hR_code)
          (by simp [hR_x0, hR_reg 9#5 (by decide) (by decide) (by decide) (by decide), hx9]) ?_
        refine ls_addRegLsl 558 .x11 .x11 .x0 0 (BitVec.ofNat 64 (got + k)) (by simp [hR_run]) rfl (by simpa using hR_code)
          (by simp [readReg64_writeReg64_gpr, hR_x0, hR_reg 11#5 (by decide) (by decide) (by decide) (by decide), hx11, bv64_add_ofNat]) ?_
        refine ls_subReg 559 .x10 .x10 .x0 (BitVec.ofNat 64 (rem - k)) (by simp [hR_run]) rfl (by simpa using hR_code)
          (by simp [readReg64_writeReg64_gpr, hR_x0, hR_reg 10#5 (by decide) (by decide) (by decide) (by decide), hx10, bv64_sub_ofNat hkle (by omega)]) ?_
        refine ls_b 560 546 0xffffffffffffffc8#64 (by simp [hR_run]) rfl (by simpa using hR_code) ?_
        apply srv_with_state; intro sNext hsNext
        have hNext_mem : sNext.cpu.mem = s.cpu.mem.writeBytes dst (avail.take k) := by rw [hsNext]; simpa using hR_memEq
        have hNext_os : sNext.cpu.os = (s.cpu.os.setFs ({ s.cpu.os.fs with stdinPos := s.cpu.os.fs.stdinPos + k }.setFd 0#64 (some { d0 with offset := s.cpu.os.fs.stdinPos + k }))).appendTrace (TraceEvent.ofStdinBytes (avail.take k)) := by
          rw [hsNext, hsR]; simp only [setPC_os, writeReg64_os, setPState_os, syscallRetState_os]; rw [htakeEq, hPre_os]
        have hNext_drop : sNext.cpu.os.fs.stdin.drop sNext.cpu.os.fs.stdinPos = avail.drop k := by
          rw [hNext_os]; simp only [appendTrace_fs, setFs_fs, FsState.setFd]; rw [← List.drop_drop, hdrop]
        have hNext_va : (dst + BitVec.ofNat 64 k).toNat + (rem - k) ≤ USER_VA_LIMIT := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hNext_outErr := traceBytes_ofStdinBytes (avail.take k)
        refine ih (sNext.dev.eintrBudget + (avail.drop k).length)
          (by rw [hsNext, hsR, hPre_dev, List.length_drop]; omega)
          (dst := dst + BitVec.ofNat 64 k) (retPc := retPc) (allowClean := allowClean)
          (got := got + k) (rem := rem - k) (avail := avail.drop k)
          (d0 := { d0 with offset := s.cpu.os.fs.stdinPos + k })
          (Nat.le_refl _) (by rw [List.length_drop]; omega) hNext_va (by omega)
          (Or.inr (by omega))
          (by rw [hsNext]; simp [hR_run]) (by rw [hsNext]; rfl) (hNext_mem ▸ hfStep.codeLoaded hcode)
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hR_reg 12#5 (by decide) (by decide) (by decide) (by decide), hx12])
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hR_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14])
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hR_reg 30#5 (by decide) (by decide) (by decide) (by decide), hlr])
          (by rw [hNext_mem]; exact hfStep.canWrite hcwSp.2)
          (by rw [hNext_os]; simp [setFd_fds_eq]) hdk0 hdr0 hNext_drop
          (by rw [hNext_os]; simp [FsState.setFd, hqueue]) ?_
        intro s' hrun' hpc' hx0' hf' hout' hq' hsc' hfd0' hfds' hane' ⟨ev, htr', ho', he'⟩ hreg'
        refine hcont s' hrun' hpc' hx0' (hfStep.trans (hNext_mem ▸ hf')) ?_
          (hq'.trans (by rw [hNext_os]; simp [FsState.setFd]))
          (hsc'.trans (by rw [hNext_os]; simp [FsState.setFd]))
          hfd0'
          (fun fd hfd => (hfds' fd hfd).trans (by rw [hNext_os]; simp [setFd_fds_eq, beq_false_of_ne hfd]))
          (hane'.trans (by rw [hsNext, hsR, hPre_dev]))
          ⟨TraceEvent.ofStdinBytes (avail.take k) ++ ev, by rw [htr', hNext_os]; simp [List.append_assoc],
            by rw [stdoutBytesOfTrace_append, hNext_outErr.1, ho']; rfl,
            by rw [stderrBytesOfTrace_append, hNext_outErr.2, he']; rfl⟩ ?_
        · intro a ha
          rw [hout' a (fun j hj heq => by rw [bv64_add_ofNat_eq] at heq; exact ha (k + j) (by omega) heq), hNext_mem]
          exact writeBytes_read8_disjoint s.cpu.mem _ fun j hj heq => ha j (by rw [htkLen] at hj; omega) heq
        · intro r h0 h1 h2 h8 h9 h10 h11 h12 h14
          rw [hreg' r h0 h1 h2 h8 h9 h10 h11 h12 h14, hsNext]
          by_cases h31 : r = 31#5; · subst h31; rfl
          · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9,
              beq_false_of_ne h10, beq_false_of_ne h11, hR_reg r h0 h1 h2 h8]

private theorem fn_read_exact_trunc_fs {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {dst retPc allowClean : BitVec 64}
    {len : Nat} {avail : List (BitVec 8)} {d0 : AsmCore.FdEntry}
    (havLt : avail.length < len) (hva : dst.toNat + len ≤ USER_VA_LIMIT)
    (hCond : allowClean = 0#64 ∨ 0 < avail.length)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt 541) (hcode : LlmCodeLoaded s.cpu.mem)
    (hx0 : s.cpu.readReg64 .x0 = dst) (hx1 : s.cpu.readReg64 .x1 = BitVec.ofNat 64 len)
    (hx2 : s.cpu.readReg64 .x2 = allowClean) (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hcw : s.cpu.mem.canWrite dst len = true)
    (hfd0 : s.cpu.os.fs.fds 0#64 = some d0) (hdk0 : d0.kind = .stdio) (hdr0 : d0.accMode.canRead = true)
    (hdrop : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = avail) (hqueue : s.cpu.os.fs.stdinQueue = [])
    (hcont : ∀ s',
      s'.cpu.status = .Running → s'.cpu.pc = retPc → s'.cpu.readReg64 .x0 = 2#64 →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      (∀ a, (∀ j < len, a ≠ dst + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os.fs.stdinQueue = s.cpu.os.fs.stdinQueue →
      s'.cpu.os.fs.stdioClosed = s.cpu.os.fs.stdioClosed →
      (∃ d0', s'.cpu.os.fs.fds 0#64 = some d0' ∧ d0'.kind = .stdio ∧ d0'.accMode.canRead = true) →
      (∀ fd, fd ≠ 0#64 → s'.cpu.os.fs.fds fd = s.cpu.os.fs.fds fd) →
      s'.dev.ane = s.dev.ane →
      (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 →
        r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 14#5 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  refine ls_movReg 541 .x9 .x0 dst hrun hpc hcode hx0 ?_
  refine ls_movReg 542 .x10 .x1 (BitVec.ofNat 64 len) (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx1]) ?_
  refine ls_movz 543 .x11 0#16 0 0#64 (by simp [hrun]) rfl hcode ?_
  refine ls_movReg 544 .x12 .x2 allowClean (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx2]) ?_
  refine ls_movn 545 .x14 3#16 0 (-EINTR) (by simp [hrun]) rfl hcode ?_
  apply srv_with_state; intro s0 hs0
  refine fn_read_loop_trunc_fs (s0.dev.eintrBudget + avail.length) (s := s0) (dst := dst) (retPc := retPc)
    (allowClean := allowClean) (got := 0) (rem := len) (avail := avail) (d0 := d0)
    (Nat.le_refl _) havLt hva (by omega) (by simpa using hCond)
    (by rw [hs0]; simp [hrun]) (by rw [hs0]; rfl) (by rw [hs0]; exact hcode)
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr, hlr])
    (by rw [hs0]; exact hcw) (by rw [hs0]; exact hfd0) hdk0 hdr0 (by rw [hs0]; exact hdrop) (by rw [hs0]; exact hqueue) ?_
  intro s' hrun' hpc' hx0' hf' hout' hq' hsc' hfd0' hfds' hane' htr' hreg'
  refine hcont s' hrun' hpc' hx0' (by rw [hs0] at hf'; exact hf')
    (fun a ha => (hout' a ha).trans (by rw [hs0]; rfl))
    (hq'.trans (by rw [hs0]; rfl)) (hsc'.trans (by rw [hs0]; rfl)) hfd0'
    (fun fd hfd => (hfds' fd hfd).trans (by rw [hs0]; rfl))
    (hane'.trans (by rw [hs0])) (by rw [hs0] at htr'; exact htr') ?_
  intro r h0 h1 h2 h8 h9 h10 h11 h12 h14
  rw [hreg' r h0 h1 h2 h8 h9 h10 h11 h12 h14, hs0]
  by_cases h31 : r = 31#5; · subst h31; rfl
  · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9,
      beq_false_of_ne h10, beq_false_of_ne h11, beq_false_of_ne h12, beq_false_of_ne h14]

private theorem take_append_ge {α : Type} {a b : List α} {n : Nat} (hle : a.length ≤ n) :
    (a ++ b).take n = a ++ b.take (n - a.length) := by
  rw [List.take_append, List.take_of_length_le hle]

/-- **Clause (5)** of `S_vaneServer_e2e_sound`: any `IsTruncatedFrame` on `unreadStdin` exits
    cleanly with `exitCode = 1#64`, empty stdout/stderr deltas, zero loads/execs, balanced ANE fds,
    and `allAneFdsClosed`. -/
private theorem encodePacketHeader_len (hdr : VanePacketHeader) :
    (encodePacketHeader hdr).length = 16 := by
  simp [encodePacketHeader, encodeU32LE, encodeU64LE]

set_option maxHeartbeats 1600000 in
theorem llm_shutdown_trunc {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {σ : LlmServerState} {s : VaneState} {tr : List VaneEffect}
    (hInvS : LlmServerInv P σ s tr)
    (_hRun : s.cpu.status = .Running)
    (hTrunc : IsTruncatedFrame (validLlmServerReq spec) encodeLlmServerReq σ s.cpu.os.fs.unreadStdin) :
    VaneServerStepReachesTrace .h17
      (fun sf trf =>
        ∃ out, AsmCore.Process.ProcessTerminatedOutcome (vaneServerMachine .h17) sf out ∧
          out.exitCode = 1#64 ∧
          out.signal = none ∧
          stdoutDelta s.cpu.os sf.cpu.os = [] ∧
          stderrDelta s.cpu.os sf.cpu.os = [] ∧
          aneLoadCount (trf.drop tr.length) = 0 ∧
          accelExecCount (trf.drop tr.length) = 0 ∧
          aneOpenCount trf = aneCloseCount trf ∧
          allAneFdsClosed sf.dev.ane)
      s tr := by
  rcases hInvS with ⟨ctx, wBase, shmBase, hinv, hpc, hOpenCnt, hCloseCnt, hSlotsOut⟩
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hReqPre := P.L.bssBounds.reqBuf_ge_prefill
  have hReqDec := P.L.bssBounds.reqBuf_ge_decode
  let bs := s.cpu.os.fs.unreadStdin
  have hDrop0 : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = bs := by
    dsimp only [bs]; exact (unreadStdin_eq_drop hinv.stdinQueueNil).symm
  rcases hTrunc with ⟨hbsNe, hTruncCase⟩
  have hbsPos : 0 < bs.length := by
    cases h : bs with
    | nil => exact absurd h hbsNe
    | cons _ _ => simp
  -- Helper for short header (`0 < bs.length < 16`)
  have hShortHdr : bs.length < 16 →
      VaneServerStepReachesTrace .h17
        (fun sf trf =>
          ∃ out, AsmCore.Process.ProcessTerminatedOutcome (vaneServerMachine .h17) sf out ∧
            out.exitCode = 1#64 ∧ out.signal = none ∧
            stdoutDelta s.cpu.os sf.cpu.os = [] ∧ stderrDelta s.cpu.os sf.cpu.os = [] ∧
            aneLoadCount (trf.drop tr.length) = 0 ∧ accelExecCount (trf.drop tr.length) = 0 ∧
            aneOpenCount trf = aneCloseCount trf ∧ allAneFdsClosed sf.dev.ane)
        s tr := by
    intro hLt16
    have hmem := hinv.memOk; have hcode := hmem.codeLoaded
    have hCfg6 := llmCfg_bss_at hmem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    rcases hinv.fd0 with ⟨d0, hfd0, hdk0, hdr0⟩
    refine ls_ldr64 96 .x0 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
      (llmBssAddr P.L P.L.bundle.bss.reqBufOff) hinv.running hpc hcode (by rw [hinv.x19_eq]) hCfg6.1 hCfg6.2.1 ?_
    refine ls_movz 97 .x1 16#16 0 16#64 (by simp [hinv.running]) rfl hcode ?_
    refine ls_movz 98 .x2 1#16 0 1#64 (by simp [hinv.running]) rfl hcode ?_
    refine ls_bl 99 541 0x6e8#64 (by simp [hinv.running]) rfl hcode ?_
    apply srv_with_state; intro s0 hs0
    have h0_mem : s0.cpu.mem = s.cpu.mem := by rw [hs0]; rfl
    have h0_os : s0.cpu.os = s.cpu.os := by rw [hs0]; rfl
    have h0_dev : s0.dev = s.dev := by rw [hs0]
    have hva : (llmBssAddr P.L P.L.bundle.bss.reqBufOff).toNat + 16 ≤ USER_VA_LIMIT := by
      unfold llmBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
    refine fn_read_exact_trunc_fs (dst := llmBssAddr P.L P.L.bundle.bss.reqBufOff) (retPc := pcAt 100)
      (allowClean := 1#64) (len := 16) (avail := bs) (d0 := d0)
      hLt16 hva (Or.inr hbsPos) (by rw [hs0]; simp [hinv.running]) (by rw [hs0]; rfl) (h0_mem ▸ hcode)
      (by rw [hs0]; simp [readReg64_writeReg64_gpr])
      (by rw [hs0]; simp [readReg64_writeReg64_gpr])
      (by rw [hs0]; simp [readReg64_writeReg64_gpr])
      (by rw [hs0]; simp [readReg64_writeReg64_gpr])
      (by rw [h0_mem]; exact llmBss_canWrite hmem (by omega))
      (by rw [h0_os]; exact hfd0) hdk0 hdr0 (by rw [h0_os]; exact hDrop0) (by rw [h0_os]; exact hinv.stdinQueueNil) ?_
    intro s1 h1r h1pc h1x0 hf1' h1Out' h1Q h1SC h1Fd0 h1Fds h1Ane' h1Tr' h1Reg
    have h1_inv := (llmExecInv_of_read_reqBuf (off := 0) (len := 16) hinv (by omega) h1r (h0_mem ▸ hf1')
      (fun a ha => (h1Out' a (by simpa [Nat.add_zero] using ha)).trans (by rw [h0_mem]))
      (h1Q.trans (by rw [h0_os])) (h1SC.trans (by rw [h0_os])) h1Fd0
      (fun fd hfd => (h1Fds fd hfd).trans (by rw [h0_os]))
      (h1Ane'.trans (by rw [h0_dev]))
      (fun r hr => by
        have hne : ∀ k < 15, r ≠ BitVec.ofNat 5 k := fun k hk heq => by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
            (have := congrArg BitVec.toNat heq; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
        rw [h1Reg r (hne 0 (by omega)) (hne 1 (by omega)) (hne 2 (by omega)) (hne 8 (by omega))
            (hne 9 (by omega)) (hne 10 (by omega)) (hne 11 (by omega)) (hne 12 (by omega)) (hne 14 (by omega)), hs0]
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr])).1
    have h1Ane : s1.dev.ane = s.dev.ane := h1Ane'.trans (by rw [h0_dev])
    refine ls_cmpImm 100 .x0 1#12 false h1r h1pc h1_inv.memOk.codeLoaded ?_
    refine ls_bCond_false 101 .EQ 0x650#64 (by simp [h1r]) rfl h1_inv.memOk.codeLoaded
      (by simp only [setPC_pstate, setPState_pstate, h1x0, show BitVec.zeroExtend 64 1#12 = 1#64 from rfl]
          rw [(condHolds_after_cmp64 _ _).1]; decide) ?_
    refine ls_cbnz_true 102 507 .x0 0x654#64 (by simp [h1r]) rfl h1_inv.memOk.codeLoaded (by simp [h1x0]) ?_
    apply srv_with_state; intro s2 hs2
    have h2_inv : LlmExecInv P ctx σ s2 P.L.bundle.numProgs wBase shmBase :=
      llmExecInv_of_unchanged h1_inv (by rw [hs2]; simp [h1r]) (by rw [hs2]; rfl) (by rw [hs2]; rfl) (by rw [hs2])
        (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs2])
    exact llm_finish_trunc_at_507 h2_inv (by rw [hs2]; rfl) hOpenCnt hCloseCnt
      (fun fd hf => by rw [hs2]; change s1.dev.ane.slots fd = none; rw [h1Ane]; exact hSlotsOut fd hf)
      (by rcases h1Tr' with ⟨ev, htr, ho, he⟩; rw [h0_os] at htr; exact ⟨ev, by rw [hs2]; exact htr, ho, he⟩)
  rcases hTruncCase with hLt16 | ⟨req, hValidReq, hLenLt, hBsEq⟩
  · exact hShortHdr hLt16
  · change bs.length < _ at hLenLt
    change bs = _ at hBsEq
    by_cases hLt16 : bs.length < 16
    · exact hShortHdr hLt16
    · have hGe16 : 16 ≤ bs.length := by omega
      cases req with
      | badTag hdr =>
        have h16 : (encodeLlmServerReq (.badTag hdr)).length = 16 := encodePacketHeader_len hdr
        omega
      | freeSlot reqId kvSlot =>
        let hdr : VanePacketHeader := { tag := TAG_FREE_SLOT, reqId := reqId }
        have hEncEq : encodeLlmServerReq (.freeSlot reqId kvSlot) = encodePacketHeader hdr ++ encodeU32LE kvSlot := rfl
        have hTotLen : (encodeLlmServerReq (.freeSlot reqId kvSlot)).length = 20 := by
          rw [hEncEq, List.length_append, encodePacketHeader_len]; simp [encodeU32LE]
        let rest := (encodeU32LE kvSlot).take (bs.length - 16)
        have hRestLen : rest.length < 4 := by dsimp only [rest]; rw [List.length_take]; simp [encodeU32LE]; omega
        have hBsSplit : bs = encodePacketHeader hdr ++ rest := by
          rw [hBsEq, hEncEq, take_append_ge (by rw [encodePacketHeader_len]; omega), encodePacketHeader_len]
        refine llm_read_hdr_from_96 (hdr := hdr) (rest := rest) hinv hpc (hBsSplit ▸ hDrop0) ?_
        intro s1 h1_inv h1pc h1Tag _ h1Drop h1Ane _ ⟨ev1, h1Tr, h1Out, h1Err⟩
        have h1mem := h1_inv.memOk; have h1code := h1mem.codeLoaded
        have hCfg6_1 := llmCfg_bss_at h1mem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
        refine ls_ldr64 103 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
          (llmBssAddr P.L P.L.bundle.bss.reqBufOff) h1_inv.running h1pc h1code (by rw [h1_inv.x19_eq]) hCfg6_1.1 hCfg6_1.2.1 ?_
        refine ls_ldr32 104 .x10 .x9 0#64 (llmBssAddr P.L P.L.bundle.bss.reqBufOff) TAG_FREE_SLOT.toBitVec
          (by simp [h1_inv.running]) rfl h1code (by simp [readReg64_writeReg64_gpr]) (llmBss_canRead h1mem (by omega)) h1Tag ?_
        refine ls_cmpImm 105 .x10 2#12 false (by simp [h1_inv.running]) rfl h1code ?_
        refine ls_bCond_false 106 .EQ 0x88#64 (by simp [h1_inv.running]) rfl h1code
          (by simp [readReg64_writeReg64_gpr]; decide) ?_
        refine ls_cmpImm 107 .x10 3#12 false (by simp [h1_inv.running]) rfl h1code ?_
        refine ls_bCond_false 108 .EQ 0x2a0#64 (by simp [h1_inv.running]) rfl h1code
          (by simp [readReg64_writeReg64_gpr]; decide) ?_
        refine ls_cmpImm 109 .x10 4#12 false (by simp [h1_inv.running]) rfl h1code ?_
        refine ls_bCond_true 110 113 .EQ 0xc#64 (by simp [h1_inv.running]) rfl h1code
          (by simp [readReg64_writeReg64_gpr]; decide) ?_
        refine ls_ldr64 113 .x0 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
          (llmBssAddr P.L P.L.bundle.bss.reqBufOff) (by simp [h1_inv.running]) rfl h1code
          (by simp [readReg64_writeReg64_gpr, h1_inv.x19_eq]) hCfg6_1.1 hCfg6_1.2.1 ?_
        refine ls_addImm 114 .x0 .x0 16#12 false (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16))
          (by simp [h1_inv.running]) rfl h1code
          (by simp [readReg64_writeReg64_gpr, show BitVec.zeroExtend 64 16#12 = BitVec.ofNat 64 16 from rfl, llmBssAddr_add]) ?_
        refine ls_movz 115 .x1 4#16 0 4#64 (by simp [h1_inv.running]) rfl h1code ?_
        refine ls_movz 116 .x2 0#16 0 0#64 (by simp [h1_inv.running]) rfl h1code ?_
        refine ls_bl 117 541 0x6a0#64 (by simp [h1_inv.running]) rfl h1code ?_
        apply srv_with_state; intro s1b hs1b
        have h1b_mem : s1b.cpu.mem = s1.cpu.mem := by rw [hs1b]; rfl
        have h1b_os : s1b.cpu.os = s1.cpu.os := by rw [hs1b]; rfl
        have h1b_dev : s1b.dev = s1.dev := by rw [hs1b]
        rcases h1_inv.fd0 with ⟨d0, hfd0, hdk0, hdr0⟩
        have hva16 : (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)).toNat + 4 ≤ USER_VA_LIMIT := by
          unfold llmBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        refine fn_read_exact_trunc_fs (dst := llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) (retPc := pcAt 118)
          (allowClean := 0#64) (len := 4) (avail := rest) (d0 := d0)
          hRestLen hva16 (Or.inl rfl) (by rw [hs1b]; simp [h1_inv.running]) (by rw [hs1b]; rfl) (h1b_mem ▸ h1code)
          (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
          (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
          (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
          (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
          (by rw [h1b_mem]; exact llmBss_canWrite h1mem (by omega))
          (by rw [h1b_os]; exact hfd0) hdk0 hdr0 (by rw [h1b_os]; exact h1Drop) (by rw [h1b_os]; exact h1_inv.stdinQueueNil) ?_
        intro s2 h2r h2pc h2x0 hf2' h2Out' h2Q h2SC h2Fd0 h2Fds h2Ane' ⟨ev2, h2TrEq, h2Out, h2Err⟩ h2Reg
        have h2_inv := (llmExecInv_of_read_reqBuf (off := 16) (len := 4) h1_inv (by omega) h2r (h1b_mem ▸ hf2')
          (fun a ha => (h2Out' a ha).trans (by rw [h1b_mem]))
          (h2Q.trans (by rw [h1b_os])) (h2SC.trans (by rw [h1b_os])) h2Fd0
          (fun fd hfd => (h2Fds fd hfd).trans (by rw [h1b_os]))
          (h2Ane'.trans (by rw [h1b_dev]))
          (fun r hr => by
            have hne : ∀ k < 15, r ≠ BitVec.ofNat 5 k := fun k hk heq => by
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
                (have := congrArg BitVec.toNat heq; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
            rw [h2Reg r (hne 0 (by omega)) (hne 1 (by omega)) (hne 2 (by omega)) (hne 8 (by omega))
                (hne 9 (by omega)) (hne 10 (by omega)) (hne 11 (by omega)) (hne 12 (by omega)) (hne 14 (by omega)), hs1b]
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr])).1
        have h2Ane : s2.dev.ane = s.dev.ane := (h2Ane'.trans (by rw [h1b_dev])).trans h1Ane
        rw [h1b_os] at h2TrEq
        refine ls_cbnz_true 118 507 .x0 0x614#64 h2r h2pc h2_inv.memOk.codeLoaded (by simp [h2x0]) ?_
        apply srv_with_state; intro s3 hs3
        have h3_inv : LlmExecInv P ctx σ s3 P.L.bundle.numProgs wBase shmBase :=
          llmExecInv_of_unchanged h2_inv (by rw [hs3]; simp [h2r]) (by rw [hs3]; rfl) (by rw [hs3]; rfl) (by rw [hs3])
            (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs3])
        exact llm_finish_trunc_at_507 h3_inv (by rw [hs3]; rfl) hOpenCnt hCloseCnt
          (fun fd hf => by rw [hs3]; change s2.dev.ane.slots fd = none; rw [h2Ane]; exact hSlotsOut fd hf)
          ⟨ev1 ++ ev2, by rw [hs3]; change s2.cpu.os.trace = _; rw [h2TrEq, h1Tr, List.append_assoc],
            by rw [stdoutBytesOfTrace_append, h1Out, h2Out]; rfl,
            by rw [stderrBytesOfTrace_append, h1Err, h2Err]; rfl⟩
      | prefillChunk reqId kvSlot startPos tokens =>
        have hLenLe : tokens.length ≤ spec.maxPrefillTokens := hValidReq
        have hMaxPreLt : spec.maxPrefillTokens < 2 ^ 32 := by
          have := specValid_maxPrefillLe P.specValid; have := specValid_ctxLt P.specValid
          have : POS_POISONED.toNat = 2 ^ 32 - 1 := rfl; omega
        let hdr : VanePacketHeader := { tag := TAG_PREFILL_CHUNK, reqId := reqId }
        let hdr12 : List (BitVec 8) := encodeU32LE kvSlot ++ encodeU32LE startPos ++ encodeU32LE tokens.length.toUInt32
        have hHdr12Len : hdr12.length = 12 := by simp [hdr12, encodeU32LE]
        have hEncEq : encodeLlmServerReq (.prefillChunk reqId kvSlot startPos tokens) =
            encodePacketHeader hdr ++ (hdr12 ++ tokens.flatMap encodeU32LE) := by
          simp [encodeLlmServerReq, encodeVaneRequest, hdr, hdr12, List.append_assoc]
        have hTotLen : (encodeLlmServerReq (.prefillChunk reqId kvSlot startPos tokens)).length =
            28 + 4 * tokens.length := by
          rw [hEncEq, List.length_append, List.length_append, encodePacketHeader_len, hHdr12Len,
              flatMap_encodeU32LE_len]; omega
        let rest := (hdr12 ++ tokens.flatMap encodeU32LE).take (bs.length - 16)
        have hBsSplit : bs = encodePacketHeader hdr ++ rest := by
          rw [hBsEq, hEncEq, take_append_ge (by rw [encodePacketHeader_len]; omega), encodePacketHeader_len]
        refine llm_read_hdr_from_96 (hdr := hdr) (rest := rest) hinv hpc (hBsSplit ▸ hDrop0) ?_
        intro s1 h1_inv h1pc h1Tag _ h1Drop h1Ane _ ⟨ev1, h1Tr, h1Out, h1Err⟩
        have h1mem := h1_inv.memOk; have h1code := h1mem.codeLoaded
        have hCfg6_1 := llmCfg_bss_at h1mem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
        refine ls_ldr64 103 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
          (llmBssAddr P.L P.L.bundle.bss.reqBufOff) h1_inv.running h1pc h1code (by rw [h1_inv.x19_eq]) hCfg6_1.1 hCfg6_1.2.1 ?_
        refine ls_ldr32 104 .x10 .x9 0#64 (llmBssAddr P.L P.L.bundle.bss.reqBufOff) TAG_PREFILL_CHUNK.toBitVec
          (by simp [h1_inv.running]) rfl h1code (by simp [readReg64_writeReg64_gpr]) (llmBss_canRead h1mem (by omega)) h1Tag ?_
        refine ls_cmpImm 105 .x10 2#12 false (by simp [h1_inv.running]) rfl h1code ?_
        refine ls_bCond_true 106 140 .EQ 0x88#64 (by simp [h1_inv.running]) rfl h1code
          (by simp [readReg64_writeReg64_gpr]; decide) ?_
        refine ls_ldr64 140 .x0 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
          (llmBssAddr P.L P.L.bundle.bss.reqBufOff) (by simp [h1_inv.running]) rfl h1code
          (by simp [readReg64_writeReg64_gpr, h1_inv.x19_eq]) hCfg6_1.1 hCfg6_1.2.1 ?_
        refine ls_addImm 141 .x0 .x0 16#12 false (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16))
          (by simp [h1_inv.running]) rfl h1code
          (by simp [readReg64_writeReg64_gpr, show BitVec.zeroExtend 64 16#12 = BitVec.ofNat 64 16 from rfl, llmBssAddr_add]) ?_
        refine ls_movz 142 .x1 12#16 0 12#64 (by simp [h1_inv.running]) rfl h1code ?_
        refine ls_movz 143 .x2 0#16 0 0#64 (by simp [h1_inv.running]) rfl h1code ?_
        refine ls_bl 144 541 0x634#64 (by simp [h1_inv.running]) rfl h1code ?_
        apply srv_with_state; intro s1b hs1b
        have h1b_mem : s1b.cpu.mem = s1.cpu.mem := by rw [hs1b]; rfl
        have h1b_os : s1b.cpu.os = s1.cpu.os := by rw [hs1b]; rfl
        have h1b_dev : s1b.dev = s1.dev := by rw [hs1b]
        rcases h1_inv.fd0 with ⟨d0, hfd0, hdk0, hdr0⟩
        have hva16 : (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)).toNat + 12 ≤ USER_VA_LIMIT := by
          unfold llmBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        by_cases hLt28 : bs.length < 28
        · have hRestLt : rest.length < 12 := by
            dsimp only [rest]; rw [List.length_take, List.length_append, hHdr12Len]; omega
          refine fn_read_exact_trunc_fs (dst := llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) (retPc := pcAt 145)
            (allowClean := 0#64) (len := 12) (avail := rest) (d0 := d0)
            hRestLt hva16 (Or.inl rfl) (by rw [hs1b]; simp [h1_inv.running]) (by rw [hs1b]; rfl) (h1b_mem ▸ h1code)
            (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
            (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
            (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
            (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
            (by rw [h1b_mem]; exact llmBss_canWrite h1mem (by omega))
            (by rw [h1b_os]; exact hfd0) hdk0 hdr0 (by rw [h1b_os]; exact h1Drop) (by rw [h1b_os]; exact h1_inv.stdinQueueNil) ?_
          intro s2 h2r h2pc h2x0 hf2' h2Out' h2Q h2SC h2Fd0 h2Fds h2Ane' ⟨ev2, h2TrEq, h2Out, h2Err⟩ h2Reg
          have h2_inv := (llmExecInv_of_read_reqBuf (off := 16) (len := 12) h1_inv (by omega) h2r (h1b_mem ▸ hf2')
            (fun a ha => (h2Out' a ha).trans (by rw [h1b_mem]))
            (h2Q.trans (by rw [h1b_os])) (h2SC.trans (by rw [h1b_os])) h2Fd0
            (fun fd hfd => (h2Fds fd hfd).trans (by rw [h1b_os]))
            (h2Ane'.trans (by rw [h1b_dev]))
            (fun r hr => by
              have hne : ∀ k < 15, r ≠ BitVec.ofNat 5 k := fun k hk heq => by
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
                  (have := congrArg BitVec.toNat heq; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
              rw [h2Reg r (hne 0 (by omega)) (hne 1 (by omega)) (hne 2 (by omega)) (hne 8 (by omega))
                  (hne 9 (by omega)) (hne 10 (by omega)) (hne 11 (by omega)) (hne 12 (by omega)) (hne 14 (by omega)), hs1b]
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr])).1
          have h2Ane : s2.dev.ane = s.dev.ane := (h2Ane'.trans (by rw [h1b_dev])).trans h1Ane
          rw [h1b_os] at h2TrEq
          refine ls_cbnz_true 145 507 .x0 0x5a8#64 h2r h2pc h2_inv.memOk.codeLoaded (by simp [h2x0]) ?_
          apply srv_with_state; intro s3 hs3
          have h3_inv : LlmExecInv P ctx σ s3 P.L.bundle.numProgs wBase shmBase :=
            llmExecInv_of_unchanged h2_inv (by rw [hs3]; simp [h2r]) (by rw [hs3]; rfl) (by rw [hs3]; rfl) (by rw [hs3])
              (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs3])
          exact llm_finish_trunc_at_507 h3_inv (by rw [hs3]; rfl) hOpenCnt hCloseCnt
            (fun fd hf => by rw [hs3]; change s2.dev.ane.slots fd = none; rw [h2Ane]; exact hSlotsOut fd hf)
            ⟨ev1 ++ ev2, by rw [hs3]; change s2.cpu.os.trace = _; rw [h2TrEq, h1Tr, List.append_assoc],
              by rw [stdoutBytesOfTrace_append, h1Out, h2Out]; rfl,
              by rw [stderrBytesOfTrace_append, h1Err, h2Err]; rfl⟩
        · let tokRest := (tokens.flatMap encodeU32LE).take (bs.length - 28)
          have hRestSplit : rest = hdr12 ++ tokRest := by
            dsimp only [rest, tokRest]
            rw [take_append_ge (by omega), hHdr12Len, show bs.length - 16 - 12 = bs.length - 28 by omega]
          have hTokRestLt : tokRest.length < 4 * tokens.length := by
            dsimp only [tokRest]; rw [List.length_take, flatMap_encodeU32LE_len]; omega
          refine fn_read_exact_full (dst := llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) (retPc := pcAt 145)
            (allowClean := 0#64) (len := 12) (chunk := hdr12) (rest := tokRest) (d0 := d0)
            hva16 hHdr12Len (by rw [hs1b]; simp [h1_inv.running]) (by rw [hs1b]; rfl) (h1b_mem ▸ h1code)
            (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
            (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
            (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
            (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
            (by rw [h1b_mem]; exact llmBss_canWrite h1mem (by omega))
            (by rw [h1b_os]; exact hfd0) hdk0 hdr0 (by rw [h1b_os, ← hRestSplit]; exact h1Drop) ?_
          intro s2 h2r h2pc h2x0 hf2' h2Bytes h2Out' h2Drop h2Q h2SC h2Fd0 h2Fds h2Ane' ⟨ev2, h2TrEq, h2Out, h2Err⟩ h2Reg
          have h2_inv := (llmExecInv_of_read_reqBuf (off := 16) (len := 12) h1_inv (by omega) h2r (h1b_mem ▸ hf2')
            (fun a ha => (h2Out' a ha).trans (by rw [h1b_mem]))
            (h2Q.trans (by rw [h1b_os])) (h2SC.trans (by rw [h1b_os])) h2Fd0
            (fun fd hfd => (h2Fds fd hfd).trans (by rw [h1b_os]))
            (h2Ane'.trans (by rw [h1b_dev]))
            (fun r hr => by
              have hne : ∀ k < 15, r ≠ BitVec.ofNat 5 k := fun k hk heq => by
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
                  (have := congrArg BitVec.toNat heq; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
              rw [h2Reg r (hne 0 (by omega)) (hne 1 (by omega)) (hne 2 (by omega)) (hne 8 (by omega))
                  (hne 9 (by omega)) (hne 10 (by omega)) (hne 11 (by omega)) (hne 12 (by omega)) (hne 14 (by omega)), hs1b]
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr])).1
          have h2Ane : s2.dev.ane = s.dev.ane := (h2Ane'.trans (by rw [h1b_dev])).trans h1Ane
          rw [h1b_os] at h2TrEq
          have h2Cnt : s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 24)) = BitVec.ofNat 32 tokens.length := by
            have h12 : s2.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) (4 + 8) =
                encodeU32LE kvSlot ++ (encodeU32LE startPos ++ encodeU32LE tokens.length.toUInt32) := by
              simpa [hdr12, List.append_assoc] using h2Bytes
            obtain ⟨_, hr1⟩ := readBytes_split_left (a := 4) (b := 8) (by simp [encodeU32LE]) h12
            obtain ⟨_, hb2⟩ := readBytes_split_left (a := 4) (b := 4) (by simp [encodeU32LE]) hr1
            rw [llmBssAddr_add, llmBssAddr_add] at hb2
            have h32 := read32_of_readBytes_u32 hb2
            rw [show P.L.bundle.bss.reqBufOff + 16 + 4 + 4 = P.L.bundle.bss.reqBufOff + 24 by omega] at h32
            exact h32
          have h2mem := h2_inv.memOk; have h2code := h2mem.codeLoaded
          have hCfg6_2 := llmCfg_bss_at h2mem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
          have hCfg17_2 := llmCfg_at h2mem 17 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
          have hCntZE : (BitVec.ofNat 32 tokens.length).zeroExtend 64 = BitVec.ofNat 64 tokens.length := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : tokens.length < 2 ^ 32), Nat.mod_eq_of_lt (by omega : tokens.length < 2 ^ 64)]
          have hCntShl2 : (BitVec.ofNat 64 tokens.length) <<< 2 = BitVec.ofNat 64 (4 * tokens.length) :=
            bv64_shl_nat (by omega)
          have hHiF : ConditionHolds .HI (AddWithCarry64 (BitVec.ofNat 64 tokens.length) (~~~BitVec.ofNat 64 spec.maxPrefillTokens) true).2 = false := by
            rw [(condHolds_after_cmp64 _ _).2.2.2.2.1]
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            simp [show ¬(spec.maxPrefillTokens < tokens.length) by omega]
          refine ls_cbnz_false 145 .x0 0x5a8#64 h2r h2pc h2code h2x0 ?_
          refine ls_ldr64 146 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
            (llmBssAddr P.L P.L.bundle.bss.reqBufOff) (by simp [h2r]) rfl h2code (by simp [h2_inv.x19_eq]) hCfg6_2.1 hCfg6_2.2.1 ?_
          refine ls_ldr32 147 .x10 .x9 0x18#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 24)) (BitVec.ofNat 32 tokens.length)
            (by simp [h2r]) rfl h2code (by simp [readReg64_writeReg64_gpr, llmBssAddr_add]) (llmBss_canRead h2mem (by omega)) h2Cnt ?_
          refine ls_ldr64 148 .x11 (.gpr 19#5) 0x88#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x88#64)
            (BitVec.ofNat 64 spec.maxPrefillTokens) (by simp [h2r]) rfl h2code
            (by simp [readReg64_writeReg64_gpr, h2_inv.x19_eq]) hCfg17_2.1 hCfg17_2.2.1 ?_
          refine ls_cmpReg 149 .x10 .x11 (by simp [h2r]) rfl h2code ?_
          refine ls_bCond_false 150 .HI 0x594#64 (by simp [h2r]) rfl h2code
            (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
                  show (10#5 == 31#5) = false by decide, show (11#5 == 31#5) = false by decide,
                  show (10#5 == 11#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                  hCntZE]; exact hHiF) ?_
          refine ls_addImm 151 .x0 .x9 28#12 false (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28))
            (by simp [h2r]) rfl h2code
            (by simp [readReg64_writeReg64_gpr, show BitVec.zeroExtend 64 28#12 = BitVec.ofNat 64 28 from rfl, llmBssAddr_add]) ?_
          refine ls_addRegLsl 152 .x1 .xzr .x10 2 (BitVec.ofNat 64 (4 * tokens.length))
            (by simp [h2r]) rfl h2code (by simp [readReg64_writeReg64_gpr, hCntZE, hCntShl2]; rfl) ?_
          refine ls_movz 153 .x2 0#16 0 0#64 (by simp [h2r]) rfl h2code ?_
          refine ls_bl 154 541 0x60c#64 (by simp [h2r]) rfl h2code ?_
          apply srv_with_state; intro s2b hs2b
          have h2b_mem : s2b.cpu.mem = s2.cpu.mem := by rw [hs2b]; rfl
          have h2b_os : s2b.cpu.os = s2.cpu.os := by rw [hs2b]; rfl
          have h2b_dev : s2b.dev = s2.dev := by rw [hs2b]
          rcases h2_inv.fd0 with ⟨d0', hfd0', hdk0', hdr0'⟩
          have hva28 : (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28)).toNat + 4 * tokens.length ≤ USER_VA_LIMIT := by
            unfold llmBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          refine fn_read_exact_trunc_fs (dst := llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28)) (retPc := pcAt 155)
            (allowClean := 0#64) (len := 4 * tokens.length) (avail := tokRest) (d0 := d0')
            hTokRestLt hva28 (Or.inl rfl) (by rw [hs2b]; simp [h2r]) (by rw [hs2b]; rfl) (h2b_mem ▸ h2code)
            (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
            (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
            (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
            (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
            (by rw [h2b_mem]; exact llmBss_canWrite h2mem (by omega))
            (by rw [h2b_os]; exact hfd0') hdk0' hdr0' (by rw [h2b_os]; exact h2Drop) (by rw [h2b_os]; exact h2_inv.stdinQueueNil) ?_
          intro s3 h3r h3pc h3x0 hf3' h3Out' h3Q h3SC h3Fd0 h3Fds h3Ane' ⟨ev3, h3TrEq, h3Out, h3Err⟩ h3Reg
          have h3_inv := (llmExecInv_of_read_reqBuf (off := 28) (len := 4 * tokens.length) h2_inv (by omega) h3r (h2b_mem ▸ hf3')
            (fun a ha => (h3Out' a ha).trans (by rw [h2b_mem]))
            (h3Q.trans (by rw [h2b_os])) (h3SC.trans (by rw [h2b_os])) h3Fd0
            (fun fd hfd => (h3Fds fd hfd).trans (by rw [h2b_os]))
            (h3Ane'.trans (by rw [h2b_dev]))
            (fun r hr => by
              have hne : ∀ k < 15, r ≠ BitVec.ofNat 5 k := fun k hk heq => by
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
                  (have := congrArg BitVec.toNat heq; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
              rw [h3Reg r (hne 0 (by omega)) (hne 1 (by omega)) (hne 2 (by omega)) (hne 8 (by omega))
                  (hne 9 (by omega)) (hne 10 (by omega)) (hne 11 (by omega)) (hne 12 (by omega)) (hne 14 (by omega)), hs2b]
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr])).1
          have h3Ane : s3.dev.ane = s.dev.ane := (h3Ane'.trans (by rw [h2b_dev])).trans h2Ane
          rw [h2b_os] at h3TrEq
          refine ls_cbnz_true 155 507 .x0 0x580#64 h3r h3pc h3_inv.memOk.codeLoaded (by simp [h3x0]) ?_
          apply srv_with_state; intro s4 hs4
          have h4_inv : LlmExecInv P ctx σ s4 P.L.bundle.numProgs wBase shmBase :=
            llmExecInv_of_unchanged h3_inv (by rw [hs4]; simp [h3r]) (by rw [hs4]; rfl) (by rw [hs4]; rfl) (by rw [hs4])
              (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs4])
          exact llm_finish_trunc_at_507 h4_inv (by rw [hs4]; rfl) hOpenCnt hCloseCnt
            (fun fd hf => by rw [hs4]; change s3.dev.ane.slots fd = none; rw [h3Ane]; exact hSlotsOut fd hf)
            ⟨(ev1 ++ ev2) ++ ev3, by rw [hs4]; change s3.cpu.os.trace = _; rw [h3TrEq, h2TrEq, h1Tr]; simp [List.append_assoc],
              by rw [stdoutBytesOfTrace_append, stdoutBytesOfTrace_append, h1Out, h2Out, h3Out]; rfl,
              by rw [stderrBytesOfTrace_append, stderrBytesOfTrace_append, h1Err, h2Err, h3Err]; rfl⟩
      | decodeBatch reqId seed items =>
        have hLenLe : items.length ≤ spec.maxSlots := hValidReq
        have hSlotsLt := specValid_maxSlotsLt P.specValid
        have hTIV : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl
        let hdr : VanePacketHeader := { tag := TAG_DECODE_BATCH, reqId := reqId }
        let hdr16 : List (BitVec 8) := encodeU32LE items.length.toUInt32 ++ encodeU32LE 0 ++ encodeU64LE seed
        have hHdr16Len : hdr16.length = 16 := by simp [hdr16, encodeU32LE, encodeU64LE]
        have hEncEq : encodeLlmServerReq (.decodeBatch reqId seed items) =
            encodePacketHeader hdr ++ (hdr16 ++ items.flatMap encodeDecodeBatchItem) := by
          simp [encodeLlmServerReq, encodeVaneRequest, hdr, hdr16, List.append_assoc]
        have hTotLen : (encodeLlmServerReq (.decodeBatch reqId seed items)).length =
            32 + 16 * items.length := by
          rw [hEncEq, List.length_append, List.length_append, encodePacketHeader_len, hHdr16Len,
              flatMap_encodeDecodeBatchItem_len]; omega
        let rest := (hdr16 ++ items.flatMap encodeDecodeBatchItem).take (bs.length - 16)
        have hBsSplit : bs = encodePacketHeader hdr ++ rest := by
          rw [hBsEq, hEncEq, take_append_ge (by rw [encodePacketHeader_len]; omega), encodePacketHeader_len]
        refine llm_read_hdr_from_96 (hdr := hdr) (rest := rest) hinv hpc (hBsSplit ▸ hDrop0) ?_
        intro s1 h1_inv h1pc h1Tag _ h1Drop h1Ane _ ⟨ev1, h1Tr, h1Out, h1Err⟩
        have h1mem := h1_inv.memOk; have h1code := h1mem.codeLoaded
        have hCfg6_1 := llmCfg_bss_at h1mem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
        refine ls_ldr64 103 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
          (llmBssAddr P.L P.L.bundle.bss.reqBufOff) h1_inv.running h1pc h1code (by rw [h1_inv.x19_eq]) hCfg6_1.1 hCfg6_1.2.1 ?_
        refine ls_ldr32 104 .x10 .x9 0#64 (llmBssAddr P.L P.L.bundle.bss.reqBufOff) TAG_DECODE_BATCH.toBitVec
          (by simp [h1_inv.running]) rfl h1code (by simp [readReg64_writeReg64_gpr]) (llmBss_canRead h1mem (by omega)) h1Tag ?_
        refine ls_cmpImm 105 .x10 2#12 false (by simp [h1_inv.running]) rfl h1code ?_
        refine ls_bCond_false 106 .EQ 0x88#64 (by simp [h1_inv.running]) rfl h1code
          (by simp [readReg64_writeReg64_gpr]; decide) ?_
        refine ls_cmpImm 107 .x10 3#12 false (by simp [h1_inv.running]) rfl h1code ?_
        refine ls_bCond_true 108 276 .EQ 0x2a0#64 (by simp [h1_inv.running]) rfl h1code
          (by simp [readReg64_writeReg64_gpr]; decide) ?_
        refine ls_ldr64 276 .x0 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
          (llmBssAddr P.L P.L.bundle.bss.reqBufOff) (by simp [h1_inv.running]) rfl h1code
          (by simp [readReg64_writeReg64_gpr, h1_inv.x19_eq]) hCfg6_1.1 hCfg6_1.2.1 ?_
        refine ls_addImm 277 .x0 .x0 16#12 false (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16))
          (by simp [h1_inv.running]) rfl h1code
          (by simp [readReg64_writeReg64_gpr, show BitVec.zeroExtend 64 16#12 = BitVec.ofNat 64 16 from rfl, llmBssAddr_add]) ?_
        refine ls_movz 278 .x1 16#16 0 16#64 (by simp [h1_inv.running]) rfl h1code ?_
        refine ls_movz 279 .x2 0#16 0 0#64 (by simp [h1_inv.running]) rfl h1code ?_
        refine ls_bl 280 541 0x414#64 (by simp [h1_inv.running]) rfl h1code ?_
        apply srv_with_state; intro s1b hs1b
        have h1b_mem : s1b.cpu.mem = s1.cpu.mem := by rw [hs1b]; rfl
        have h1b_os : s1b.cpu.os = s1.cpu.os := by rw [hs1b]; rfl
        have h1b_dev : s1b.dev = s1.dev := by rw [hs1b]
        rcases h1_inv.fd0 with ⟨d0, hfd0, hdk0, hdr0⟩
        have hva16 : (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)).toNat + 16 ≤ USER_VA_LIMIT := by
          unfold llmBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
        by_cases hLt32 : bs.length < 32
        · have hRestLt : rest.length < 16 := by
            dsimp only [rest]; rw [List.length_take, List.length_append, hHdr16Len]; omega
          refine fn_read_exact_trunc_fs (dst := llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) (retPc := pcAt 281)
            (allowClean := 0#64) (len := 16) (avail := rest) (d0 := d0)
            hRestLt hva16 (Or.inl rfl) (by rw [hs1b]; simp [h1_inv.running]) (by rw [hs1b]; rfl) (h1b_mem ▸ h1code)
            (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
            (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
            (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
            (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
            (by rw [h1b_mem]; exact llmBss_canWrite h1mem (by omega))
            (by rw [h1b_os]; exact hfd0) hdk0 hdr0 (by rw [h1b_os]; exact h1Drop) (by rw [h1b_os]; exact h1_inv.stdinQueueNil) ?_
          intro s2 h2r h2pc h2x0 hf2' h2Out' h2Q h2SC h2Fd0 h2Fds h2Ane' ⟨ev2, h2TrEq, h2Out, h2Err⟩ h2Reg
          have h2_inv := (llmExecInv_of_read_reqBuf (off := 16) (len := 16) h1_inv (by omega) h2r (h1b_mem ▸ hf2')
            (fun a ha => (h2Out' a ha).trans (by rw [h1b_mem]))
            (h2Q.trans (by rw [h1b_os])) (h2SC.trans (by rw [h1b_os])) h2Fd0
            (fun fd hfd => (h2Fds fd hfd).trans (by rw [h1b_os]))
            (h2Ane'.trans (by rw [h1b_dev]))
            (fun r hr => by
              have hne : ∀ k < 15, r ≠ BitVec.ofNat 5 k := fun k hk heq => by
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
                  (have := congrArg BitVec.toNat heq; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
              rw [h2Reg r (hne 0 (by omega)) (hne 1 (by omega)) (hne 2 (by omega)) (hne 8 (by omega))
                  (hne 9 (by omega)) (hne 10 (by omega)) (hne 11 (by omega)) (hne 12 (by omega)) (hne 14 (by omega)), hs1b]
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr])).1
          have h2Ane : s2.dev.ane = s.dev.ane := (h2Ane'.trans (by rw [h1b_dev])).trans h1Ane
          rw [h1b_os] at h2TrEq
          refine ls_cbnz_true 281 507 .x0 0x388#64 h2r h2pc h2_inv.memOk.codeLoaded (by simp [h2x0]) ?_
          apply srv_with_state; intro s3 hs3
          have h3_inv : LlmExecInv P ctx σ s3 P.L.bundle.numProgs wBase shmBase :=
            llmExecInv_of_unchanged h2_inv (by rw [hs3]; simp [h2r]) (by rw [hs3]; rfl) (by rw [hs3]; rfl) (by rw [hs3])
              (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs3])
          exact llm_finish_trunc_at_507 h3_inv (by rw [hs3]; rfl) hOpenCnt hCloseCnt
            (fun fd hf => by rw [hs3]; change s2.dev.ane.slots fd = none; rw [h2Ane]; exact hSlotsOut fd hf)
            ⟨ev1 ++ ev2, by rw [hs3]; change s2.cpu.os.trace = _; rw [h2TrEq, h1Tr, List.append_assoc],
              by rw [stdoutBytesOfTrace_append, h1Out, h2Out]; rfl,
              by rw [stderrBytesOfTrace_append, h1Err, h2Err]; rfl⟩
        · let itemRest := (items.flatMap encodeDecodeBatchItem).take (bs.length - 32)
          have hRestSplit : rest = hdr16 ++ itemRest := by
            dsimp only [rest, itemRest]
            rw [take_append_ge (by omega), hHdr16Len, show bs.length - 16 - 16 = bs.length - 32 by omega]
          have hItemRestLt : itemRest.length < 16 * items.length := by
            dsimp only [itemRest]; rw [List.length_take, flatMap_encodeDecodeBatchItem_len]; omega
          refine fn_read_exact_full (dst := llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) (retPc := pcAt 281)
            (allowClean := 0#64) (len := 16) (chunk := hdr16) (rest := itemRest) (d0 := d0)
            hva16 hHdr16Len (by rw [hs1b]; simp [h1_inv.running]) (by rw [hs1b]; rfl) (h1b_mem ▸ h1code)
            (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
            (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
            (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
            (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
            (by rw [h1b_mem]; exact llmBss_canWrite h1mem (by omega))
            (by rw [h1b_os]; exact hfd0) hdk0 hdr0 (by rw [h1b_os, ← hRestSplit]; exact h1Drop) ?_
          intro s2 h2r h2pc h2x0 hf2' h2Bytes h2Out' h2Drop h2Q h2SC h2Fd0 h2Fds h2Ane' ⟨ev2, h2TrEq, h2Out, h2Err⟩ h2Reg
          have h2_inv := (llmExecInv_of_read_reqBuf (off := 16) (len := 16) h1_inv (by omega) h2r (h1b_mem ▸ hf2')
            (fun a ha => (h2Out' a ha).trans (by rw [h1b_mem]))
            (h2Q.trans (by rw [h1b_os])) (h2SC.trans (by rw [h1b_os])) h2Fd0
            (fun fd hfd => (h2Fds fd hfd).trans (by rw [h1b_os]))
            (h2Ane'.trans (by rw [h1b_dev]))
            (fun r hr => by
              have hne : ∀ k < 15, r ≠ BitVec.ofNat 5 k := fun k hk heq => by
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
                  (have := congrArg BitVec.toNat heq; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
              rw [h2Reg r (hne 0 (by omega)) (hne 1 (by omega)) (hne 2 (by omega)) (hne 8 (by omega))
                  (hne 9 (by omega)) (hne 10 (by omega)) (hne 11 (by omega)) (hne 12 (by omega)) (hne 14 (by omega)), hs1b]
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr])).1
          have h2Ane : s2.dev.ane = s.dev.ane := (h2Ane'.trans (by rw [h1b_dev])).trans h1Ane
          rw [h1b_os] at h2TrEq
          have h2Cnt : s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) = BitVec.ofNat 32 items.length := by
            have h16 : s2.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) (4 + 12) =
                encodeU32LE items.length.toUInt32 ++ (encodeU32LE 0 ++ encodeU64LE seed) := by
              simpa [hdr16, List.append_assoc] using h2Bytes
            obtain ⟨hb0, _⟩ := readBytes_split_left (a := 4) (b := 12) (by simp [encodeU32LE]) h16
            exact read32_of_readBytes_u32 hb0
          have h2mem := h2_inv.memOk; have h2code := h2mem.codeLoaded
          have hCfg6_2 := llmCfg_bss_at h2mem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
          have hCfg15_2 := llmCfg_at h2mem 15 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
          have hCntZE : (BitVec.ofNat 32 items.length).zeroExtend 64 = BitVec.ofNat 64 items.length := by
            apply BitVec.eq_of_toNat_eq
            simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : items.length < 2 ^ 32), Nat.mod_eq_of_lt (by omega : items.length < 2 ^ 64)]
          have hCntShl4 : (BitVec.ofNat 64 items.length) <<< 4 = BitVec.ofNat 64 (16 * items.length) :=
            bv64_shl_nat (by omega)
          have hHiF : ConditionHolds .HI (AddWithCarry64 (BitVec.ofNat 64 items.length) (~~~BitVec.ofNat 64 spec.maxSlots) true).2 = false := by
            rw [(condHolds_after_cmp64 _ _).2.2.2.2.1]
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            simp [show ¬(spec.maxSlots < items.length) by omega]
          refine ls_cbnz_false 281 .x0 0x388#64 h2r h2pc h2code h2x0 ?_
          refine ls_ldr64 282 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
            (llmBssAddr P.L P.L.bundle.bss.reqBufOff) (by simp [h2r]) rfl h2code (by simp [h2_inv.x19_eq]) hCfg6_2.1 hCfg6_2.2.1 ?_
          refine ls_ldr32 283 .x10 .x9 0x10#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) (BitVec.ofNat 32 items.length)
            (by simp [h2r]) rfl h2code (by simp [readReg64_writeReg64_gpr, llmBssAddr_add]) (llmBss_canRead h2mem (by omega)) h2Cnt ?_
          refine ls_ldr64 284 .x11 (.gpr 19#5) 0x78#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x78#64)
            (BitVec.ofNat 64 spec.maxSlots) (by simp [h2r]) rfl h2code
            (by simp [readReg64_writeReg64_gpr, h2_inv.x19_eq]) hCfg15_2.1 hCfg15_2.2.1 ?_
          refine ls_cmpReg 285 .x10 .x11 (by simp [h2r]) rfl h2code ?_
          refine ls_bCond_false 286 .HI 0x374#64 (by simp [h2r]) rfl h2code
            (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
                  show (10#5 == 31#5) = false by decide, show (11#5 == 31#5) = false by decide,
                  show (10#5 == 11#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                  hCntZE]; exact hHiF) ?_
          refine ls_addImm 287 .x0 .x9 32#12 false (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32))
            (by simp [h2r]) rfl h2code
            (by simp [readReg64_writeReg64_gpr, show BitVec.zeroExtend 64 32#12 = BitVec.ofNat 64 32 from rfl, llmBssAddr_add]) ?_
          refine ls_addRegLsl 288 .x1 .xzr .x10 4 (BitVec.ofNat 64 (16 * items.length))
            (by simp [h2r]) rfl h2code (by simp [readReg64_writeReg64_gpr, hCntZE, hCntShl4]; rfl) ?_
          refine ls_movz 289 .x2 0#16 0 0#64 (by simp [h2r]) rfl h2code ?_
          refine ls_bl 290 541 0x3ec#64 (by simp [h2r]) rfl h2code ?_
          apply srv_with_state; intro s2b hs2b
          have h2b_mem : s2b.cpu.mem = s2.cpu.mem := by rw [hs2b]; rfl
          have h2b_os : s2b.cpu.os = s2.cpu.os := by rw [hs2b]; rfl
          have h2b_dev : s2b.dev = s2.dev := by rw [hs2b]
          rcases h2_inv.fd0 with ⟨d0', hfd0', hdk0', hdr0'⟩
          have hva32 : (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32)).toNat + 16 * items.length ≤ USER_VA_LIMIT := by
            unfold llmBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
          refine fn_read_exact_trunc_fs (dst := llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32)) (retPc := pcAt 291)
            (allowClean := 0#64) (len := 16 * items.length) (avail := itemRest) (d0 := d0')
            hItemRestLt hva32 (Or.inl rfl) (by rw [hs2b]; simp [h2r]) (by rw [hs2b]; rfl) (h2b_mem ▸ h2code)
            (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
            (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
            (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
            (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
            (by rw [h2b_mem]; exact llmBss_canWrite h2mem (by omega))
            (by rw [h2b_os]; exact hfd0') hdk0' hdr0' (by rw [h2b_os]; exact h2Drop) (by rw [h2b_os]; exact h2_inv.stdinQueueNil) ?_
          intro s3 h3r h3pc h3x0 hf3' h3Out' h3Q h3SC h3Fd0 h3Fds h3Ane' ⟨ev3, h3TrEq, h3Out, h3Err⟩ h3Reg
          have h3_inv := (llmExecInv_of_read_reqBuf (off := 32) (len := 16 * items.length) h2_inv (by omega) h3r (h2b_mem ▸ hf3')
            (fun a ha => (h3Out' a ha).trans (by rw [h2b_mem]))
            (h3Q.trans (by rw [h2b_os])) (h3SC.trans (by rw [h2b_os])) h3Fd0
            (fun fd hfd => (h3Fds fd hfd).trans (by rw [h2b_os]))
            (h3Ane'.trans (by rw [h2b_dev]))
            (fun r hr => by
              have hne : ∀ k < 15, r ≠ BitVec.ofNat 5 k := fun k hk heq => by
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
                  (have := congrArg BitVec.toNat heq; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega)
              rw [h3Reg r (hne 0 (by omega)) (hne 1 (by omega)) (hne 2 (by omega)) (hne 8 (by omega))
                  (hne 9 (by omega)) (hne 10 (by omega)) (hne 11 (by omega)) (hne 12 (by omega)) (hne 14 (by omega)), hs2b]
              rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr])).1
          have h3Ane : s3.dev.ane = s.dev.ane := (h3Ane'.trans (by rw [h2b_dev])).trans h2Ane
          rw [h2b_os] at h3TrEq
          refine ls_cbnz_true 291 507 .x0 0x360#64 h3r h3pc h3_inv.memOk.codeLoaded (by simp [h3x0]) ?_
          apply srv_with_state; intro s4 hs4
          have h4_inv : LlmExecInv P ctx σ s4 P.L.bundle.numProgs wBase shmBase :=
            llmExecInv_of_unchanged h3_inv (by rw [hs4]; simp [h3r]) (by rw [hs4]; rfl) (by rw [hs4]; rfl) (by rw [hs4])
              (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs4])
          exact llm_finish_trunc_at_507 h4_inv (by rw [hs4]; rfl) hOpenCnt hCloseCnt
            (fun fd hf => by rw [hs4]; change s3.dev.ane.slots fd = none; rw [h3Ane]; exact hSlotsOut fd hf)
            ⟨(ev1 ++ ev2) ++ ev3, by rw [hs4]; change s3.cpu.os.trace = _; rw [h3TrEq, h2TrEq, h1Tr]; simp [List.append_assoc],
              by rw [stdoutBytesOfTrace_append, stdoutBytesOfTrace_append, h1Out, h2Out, h3Out]; rfl,
              by rw [stderrBytesOfTrace_append, stderrBytesOfTrace_append, h1Err, h2Err, h3Err]; rfl⟩


end Vane.Proofs.Elf.LlmRequest
