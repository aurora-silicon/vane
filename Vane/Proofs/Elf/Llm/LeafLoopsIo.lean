module

public import Vane.Proofs.Elf.Llm.LeafLoopsMem
import all Vane.Proofs.Elf.Llm.StepRules
import Vane.Proofs.Elf.Server.Inv
import Vane.Proofs.Elf.Server.Syscalls
import Vane.Proofs.Elf.ServerStepComb

public section

/-!
# Leaf I/O Loops (`Vane.Proofs.Elf.LlmLeafLoopsIo`)

`fn_read_exact` (`pcAt 541`) — full read, clean EOF, and truncated EOF cases — and
`fn_write_exact_spec` (`pcAt 569`), both with finite demonic `-EINTR` retry loops. Submodule
of `Vane.Proofs.Elf.LlmLeafLoops`.
-/
namespace Vane.Proofs.Elf.LlmLeafLoops

open AsmCore
open AsmCore.Process
open Arm64
open Vane.Elf
open Vane.Elf.AArch64
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.ServerSyscalls
open Vane.Proofs.Elf.LlmStepRules

-- ============================================================================
-- 3. `fn_read_exact` (`pcAt 541`): Full Read, Clean EOF, Truncated EOF
-- ============================================================================

private theorem fn_read_loop_full {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (n : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {dst retPc allowClean : BitVec 64}
      {got rem : Nat} {chunk rest : List (BitVec 8)} {d0 : AsmCore.FdEntry},
      s.dev.eintrBudget + rem ≤ n →
      dst.toNat + rem ≤ USER_VA_LIMIT →
      got + rem < 2 ^ 64 →
      chunk.length = rem →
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
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = chunk ++ rest →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = retPc →
        s'.cpu.readReg64 .x0 = 0#64 →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        s'.cpu.mem.readBytes dst rem = chunk →
        (∀ a, (∀ j < rem, a ≠ dst + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os.fs.stdin.drop s'.cpu.os.fs.stdinPos = rest →
        s'.cpu.os.fs.stdinQueue = s.cpu.os.fs.stdinQueue →
        s'.cpu.os.fs.stdioClosed = s.cpu.os.fs.stdioClosed →
        (∃ d0', s'.cpu.os.fs.fds 0#64 = some d0' ∧ d0'.kind = .stdio ∧ d0'.accMode.canRead = true) →
        (∀ fd : BitVec 64, fd ≠ 0#64 → s'.cpu.os.fs.fds fd = s.cpu.os.fs.fds fd) →
        s'.dev.ane = s.dev.ane →
        (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 →
          r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 14#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s tr dst retPc allowClean got rem chunk rest d0 hmeas hva hsum hclen
      hrun hpc hcode hx9 hx10 hx11 hx12 hx14 hlr hcw hfd0 hdk0 hdr0 hdrop hcont
    cases rem with
    | zero =>
      have hcnil : chunk = [] := List.eq_nil_of_length_eq_zero hclen; subst hcnil
      refine ls_cbz_true 546 567 .x10 0x54#64 hrun hpc hcode (by simpa using hx10) ?_
      refine ls_movz 567 .x0 0#16 0 0#64 (by simp [hrun]) rfl hcode ?_
      refine ls_ret 568 retPc (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hlr]) ?_
      refine hcont _ (by simp [hrun]) rfl (by simp [readReg64_writeReg64_gpr])
        (MemFramePreserved.refl _) rfl (fun _ _ => rfl) (by simpa using hdrop) rfl rfl
        ⟨d0, hfd0, hdk0, hdr0⟩ (fun _ _ => rfl) rfl ⟨[], by simp, rfl, rfl⟩ ?_
      intro r hr0 _ _ _ _ _ _ _ _
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne hr0]
    | succ rem' =>
      have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
      have hne0 : BitVec.ofNat 64 (rem' + 1) ≠ 0#64 :=
        bss_addr_ne_of_disjoint (a := rem' + 1) (b := 0) (by omega) (by omega) (by decide)
      refine ls_cbz_false 546 .x10 0x54#64 hrun hpc hcode (by rw [hx10]; exact hne0) ?_
      refine ls_movz 547 .x0 0#16 0 0#64 (by simp [hrun]) rfl hcode ?_
      refine ls_movReg 548 .x1 .x9 dst (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx9]) ?_
      refine ls_movReg 549 .x2 .x10 (BitVec.ofNat 64 (rem' + 1)) (by simp [hrun]) rfl hcode
        (by simp [readReg64_writeReg64_gpr, hx10]) ?_
      refine ls_movz 550 .x8 63#16 0 SYS_READ (by simp [hrun]) rfl hcode ?_
      apply srv_with_state; intro sPre hsPre
      have hPre_run : sPre.cpu.status = .Running := by rw [hsPre]; simp [hrun]
      have hPre_pc : sPre.cpu.pc = pcAt 551 := by rw [hsPre]; rfl
      have hPre_memEq : sPre.cpu.mem = s.cpu.mem := by rw [hsPre]; rfl
      have hPre_os : sPre.cpu.os = s.cpu.os := by rw [hsPre]; rfl
      have hPre_dev : sPre.dev = s.dev := by rw [hsPre]
      have hPre_x1 : sPre.cpu.readReg64 .x1 = dst := by rw [hsPre]; simp [readReg64_writeReg64_gpr]
      have hPre_x2 : sPre.cpu.readReg64 .x2 = BitVec.ofNat 64 (rem' + 1) := by rw [hsPre]; simp [readReg64_writeReg64_gpr]
      have hNonEmpty : (sPre.cpu.os.fs.stdin.drop sPre.cpu.os.fs.stdinPos).isEmpty = false := by
        rw [hPre_os, hdrop]; cases hc : chunk with | nil => simp [hc] at hclen | cons _ _ => rfl
      refine step_srv_read_pipe_avail (idx := 551) (desc := d0) hPre_run hPre_pc
        (hPre_pc ▸ (hPre_memEq ▸ hcode).fetch_eq (idx := 551) (by decide) rfl)
        (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
        (by rw [hPre_os]; exact hfd0) hdk0 hdr0
        (by rw [hPre_x1, hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hva)
        (by rw [hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.lt_min.mpr ⟨Nat.succ_pos _, by decide⟩)
        hNonEmpty
        (fun k _ hk2 => by
          rw [hPre_x1, hPre_memEq]
          have hkle : k ≤ rem' + 1 := by
            rw [hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hk2
            exact Nat.le_trans hk2 (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _))
          have hsp : rem' + 1 = k + (rem' + 1 - k) := by omega
          exact (canWrite_split_add (hsp ▸ hcw)).1) ?_ ?_
      · intro hbud sve' _
        apply srv_with_state; intro sE hsE
        have hE_run : sE.cpu.status = .Running := by rw [hsE]; simp [hPre_run]
        have hE_memEq : sE.cpu.mem = s.cpu.mem := by rw [hsE]; simp [hPre_memEq]
        have hE_code : LlmCodeLoaded sE.cpu.mem := hE_memEq ▸ hcode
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
        have hL_mem : sL.cpu.mem = s.cpu.mem := by rw [hsL, hsE]; simp [hPre_memEq]
        have hL_os : sL.cpu.os = s.cpu.os := by rw [hsL, hsE]; simp [hPre_os]
        refine ih (sL.dev.eintrBudget + (rem' + 1))
          (by rw [hsL, hsE, hPre_dev]; rw [hPre_dev] at hbud; simp [VaneDeviceState.consumeEintr]; omega)
          (dst := dst) (retPc := retPc) (allowClean := allowClean) (got := got) (rem := rem' + 1)
          (chunk := chunk) (rest := rest) (d0 := d0)
          (Nat.le_refl _) hva hsum hclen (by rw [hsL]; simp [hE_run]) (by rw [hsL]; rfl)
          (hL_mem ▸ hcode)
          (by rw [hsL]; simp [hE_reg 9#5 (by decide) (by decide) (by decide) (by decide), hx9])
          (by rw [hsL]; simp [hE_reg 10#5 (by decide) (by decide) (by decide) (by decide), hx10])
          (by rw [hsL]; simp [hE_reg 11#5 (by decide) (by decide) (by decide) (by decide), hx11])
          (by rw [hsL]; simp [hE_reg 12#5 (by decide) (by decide) (by decide) (by decide), hx12])
          (by rw [hsL]; simp [hE_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14])
          (by rw [hsL]; simp [hE_reg 30#5 (by decide) (by decide) (by decide) (by decide), hlr])
          (hL_mem ▸ hcw) (hL_os ▸ hfd0) hdk0 hdr0 (hL_os ▸ hdrop) ?_
        intro s' hrun' hpc' hx0' hf' hrb' hout' hdrop' hq' hcl' hfd0' hfdn' hane' ⟨ev, htr', ho', he'⟩ hreg'
        refine hcont s' hrun' hpc' hx0' (hL_mem ▸ hf') hrb' (fun a ha => (hout' a ha).trans (by rw [hL_mem]))
          hdrop' (hq'.trans (by rw [hL_os])) (hcl'.trans (by rw [hL_os])) hfd0'
          (fun fd hfd => (hfdn' fd hfd).trans (by rw [hL_os]))
          (hane'.trans (by rw [hsL, hsE, hPre_dev]; rfl)) ⟨ev, by rw [htr', hL_os], ho', he'⟩ ?_
        intro r h0 h1 h2 h8 h9 h10 h11 h12 h14
        rw [hreg' r h0 h1 h2 h8 h9 h10 h11 h12 h14, hsL]; exact hE_reg r h0 h1 h2 h8
      · intro k hk1 hk2 sve' _
        have hkle : k ≤ rem' + 1 := by
          rw [hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hk2
          exact Nat.le_trans hk2 (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _))
        have htakeEq : (sPre.cpu.os.fs.stdin.drop sPre.cpu.os.fs.stdinPos).take k = chunk.take k := by
          rw [hPre_os, hdrop, List.take_append_of_le_length (by omega)]
        have htkLen : (chunk.take k).length = k := List.length_take_of_le (by omega)
        have hcwSp : s.cpu.mem.canWrite dst k = true ∧ s.cpu.mem.canWrite (dst + BitVec.ofNat 64 k) (rem' + 1 - k) = true := by
          have hsp : rem' + 1 = k + (rem' + 1 - k) := by omega
          exact canWrite_split_add (hsp ▸ hcw)
        have hfStep := memFramePreserved_writeBytes (m := s.cpu.mem) (addr := dst) (chunk.take k) (by rw [htkLen]; exact hcwSp.1)
        apply srv_with_state; intro sR hsR
        have hR_run : sR.cpu.status = .Running := by rw [hsR]; simp [hPre_run]
        have hR_memEq : sR.cpu.mem = s.cpu.mem.writeBytes dst (chunk.take k) := by
          rw [hsR]; simp [hPre_memEq, hPre_x1, htakeEq]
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
        refine ls_subReg 559 .x10 .x10 .x0 (BitVec.ofNat 64 (rem' + 1 - k)) (by simp [hR_run]) rfl (by simpa using hR_code)
          (by simp [readReg64_writeReg64_gpr, hR_x0, hR_reg 10#5 (by decide) (by decide) (by decide) (by decide), hx10, bv64_sub_ofNat hkle (by omega)]) ?_
        refine ls_b 560 546 0xffffffffffffffc8#64 (by simp [hR_run]) rfl (by simpa using hR_code) ?_
        apply srv_with_state; intro sNext hsNext
        have hNext_mem : sNext.cpu.mem = s.cpu.mem.writeBytes dst (chunk.take k) := by rw [hsNext]; simpa using hR_memEq
        have hNext_os : sNext.cpu.os = (s.cpu.os.setFs ({ s.cpu.os.fs with stdinPos := s.cpu.os.fs.stdinPos + k }.setFd 0#64 (some { d0 with offset := s.cpu.os.fs.stdinPos + k }))).appendTrace (TraceEvent.ofStdinBytes (chunk.take k)) := by
          rw [hsNext, hsR]; simp only [setPC_os, writeReg64_os, setPState_os, syscallRetState_os]; rw [htakeEq, hPre_os]
        have hNext_drop : sNext.cpu.os.fs.stdin.drop sNext.cpu.os.fs.stdinPos = chunk.drop k ++ rest := by
          rw [hNext_os]; simp only [appendTrace_fs, setFs_fs, FsState.setFd]
          rw [← List.drop_drop, hdrop, List.drop_append_of_le_length (by omega)]
        have hNext_va : (dst + BitVec.ofNat 64 k).toNat + (rem' + 1 - k) ≤ USER_VA_LIMIT := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hNext_outErr := traceBytes_ofStdinBytes (chunk.take k)
        refine ih (sNext.dev.eintrBudget + (rem' + 1 - k))
          (by rw [hsNext, hsR, hPre_dev]; omega)
          (dst := dst + BitVec.ofNat 64 k) (retPc := retPc) (allowClean := allowClean)
          (got := got + k) (rem := rem' + 1 - k) (chunk := chunk.drop k) (rest := rest)
          (d0 := { d0 with offset := s.cpu.os.fs.stdinPos + k })
          (Nat.le_refl _) hNext_va (by omega) (by simp [hclen])
          (by rw [hsNext]; simp [hR_run]) (by rw [hsNext]; rfl) (hNext_mem ▸ hfStep.codeLoaded hcode)
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hR_reg 12#5 (by decide) (by decide) (by decide) (by decide), hx12])
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hR_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14])
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hR_reg 30#5 (by decide) (by decide) (by decide) (by decide), hlr])
          (by rw [hNext_mem]; exact hfStep.canWrite hcwSp.2)
          (by rw [hNext_os]; simp [setFd_fds_eq]) hdk0 hdr0 hNext_drop ?_
        intro s' hrun' hpc' hx0' hf' hrb' hout' hdrop' hq' hcl' hfd0' hfdn' hane' ⟨ev, htr', ho', he'⟩ hreg'
        have hrbFull : s'.cpu.mem.readBytes dst (rem' + 1) = chunk := by
          have hsp : rem' + 1 = k + (rem' + 1 - k) := by omega
          rw [hsp, readBytes_append_split, hrb']
          have hfirst : s'.cpu.mem.readBytes dst k = chunk.take k := by
            have hrb0 : sNext.cpu.mem.readBytes dst k = chunk.take k := by
              rw [hNext_mem]
              simpa [htkLen] using writeBytes_readBytes_eq s.cpu.mem dst (chunk.take k) (by omega)
            rw [← hrb0]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
            intro i hi1 _; have hi : i < k := by rw [readBytes_len] at hi1; exact hi1
            rw [readBytes_getElem _ _ _ i hi, readBytes_getElem _ _ _ i hi]
            exact hout' _ (fun j hj heq => by
              rw [bv64_add_ofNat_eq] at heq
              exact bv64_add_ne_of_lt (by omega) (by omega) (by omega) heq)
          rw [hfirst, List.take_append_drop]
        refine hcont s' hrun' hpc' hx0' (hfStep.trans (hNext_mem ▸ hf')) hrbFull ?_ hdrop'
          (hq'.trans (by rw [hNext_os]; simp [FsState.setFd]))
          (hcl'.trans (by rw [hNext_os]; simp [FsState.setFd]))
          hfd0'
          (fun fd hfd => (hfdn' fd hfd).trans (by rw [hNext_os]; simp [setFd_fds_eq, beq_false_of_ne hfd]))
          (hane'.trans (by rw [hsNext, hsR, hPre_dev]))
          ⟨TraceEvent.ofStdinBytes (chunk.take k) ++ ev, by rw [htr', hNext_os]; simp [List.append_assoc],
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

/-- Full read specification of `fn_read_exact` (`pcAt 541`): reads `len` bytes into `dst` under
    arbitrary partial pipe reads and finite demonic `-EINTR`, returning `x0 = 0#64`. -/
theorem fn_read_exact_full {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {dst retPc allowClean : BitVec 64}
    {len : Nat} {chunk rest : List (BitVec 8)} {d0 : AsmCore.FdEntry}
    (hva : dst.toNat + len ≤ USER_VA_LIMIT) (hclen : chunk.length = len)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt 541) (hcode : LlmCodeLoaded s.cpu.mem)
    (hx0 : s.cpu.readReg64 .x0 = dst) (hx1 : s.cpu.readReg64 .x1 = BitVec.ofNat 64 len)
    (hx2 : s.cpu.readReg64 .x2 = allowClean) (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hcw : s.cpu.mem.canWrite dst len = true)
    (hfd0 : s.cpu.os.fs.fds 0#64 = some d0) (hdk0 : d0.kind = .stdio) (hdr0 : d0.accMode.canRead = true)
    (hdrop : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = chunk ++ rest)
    (hcont : ∀ s',
      s'.cpu.status = .Running → s'.cpu.pc = retPc → s'.cpu.readReg64 .x0 = 0#64 →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      s'.cpu.mem.readBytes dst len = chunk →
      (∀ a, (∀ j < len, a ≠ dst + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os.fs.stdin.drop s'.cpu.os.fs.stdinPos = rest →
      s'.cpu.os.fs.stdinQueue = s.cpu.os.fs.stdinQueue →
      s'.cpu.os.fs.stdioClosed = s.cpu.os.fs.stdioClosed →
      (∃ d0', s'.cpu.os.fs.fds 0#64 = some d0' ∧ d0'.kind = .stdio ∧ d0'.accMode.canRead = true) →
      (∀ fd : BitVec 64, fd ≠ 0#64 → s'.cpu.os.fs.fds fd = s.cpu.os.fs.fds fd) →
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
  refine fn_read_loop_full (s0.dev.eintrBudget + len) (s := s0) (dst := dst) (retPc := retPc)
    (allowClean := allowClean) (got := 0) (rem := len) (chunk := chunk) (rest := rest) (d0 := d0)
    (Nat.le_refl _) hva (by omega) hclen (by rw [hs0]; simp [hrun]) (by rw [hs0]; rfl)
    (by rw [hs0]; exact hcode)
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr, hlr])
    (by rw [hs0]; exact hcw) (by rw [hs0]; exact hfd0) hdk0 hdr0 (by rw [hs0]; exact hdrop) ?_
  intro s' hrun' hpc' hx0' hf' hrb' hout' hdrop' hq' hcl' hfd0' hfdn' hane' htr' hreg'
  refine hcont s' hrun' hpc' hx0' (by rw [hs0] at hf'; exact hf') hrb'
    (fun a ha => (hout' a ha).trans (by rw [hs0]; rfl)) hdrop'
    (hq'.trans (by rw [hs0]; rfl)) (hcl'.trans (by rw [hs0]; rfl)) hfd0'
    (fun fd hfd => (hfdn' fd hfd).trans (by rw [hs0]; rfl))
    (hane'.trans (by rw [hs0])) (by rw [hs0] at htr'; exact htr') ?_
  intro r h0 h1 h2 h8 h9 h10 h11 h12 h14
  rw [hreg' r h0 h1 h2 h8 h9 h10 h11 h12 h14, hs0]
  by_cases h31 : r = 31#5; · subst h31; rfl
  · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9,
      beq_false_of_ne h10, beq_false_of_ne h11, beq_false_of_ne h12, beq_false_of_ne h14]

theorem fn_read_loop_eof {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (budget : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {dst retPc allowClean : BitVec 64}
      {got rem : Nat} {d0 : AsmCore.FdEntry},
      s.dev.eintrBudget ≤ budget →
      0 < rem →
      dst.toNat + rem ≤ USER_VA_LIMIT →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 546 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x9 = dst →
      s.cpu.readReg64 .x10 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 .x11 = BitVec.ofNat 64 got →
      s.cpu.readReg64 .x12 = allowClean →
      s.cpu.readReg64 .x14 = -EINTR →
      s.cpu.readReg64 (.gpr 30#5) = retPc →
      s.cpu.os.fs.fds 0#64 = some d0 →
      d0.kind = .stdio →
      d0.accMode.canRead = true →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = [] →
      s.cpu.os.fs.stdinQueue = [] →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = retPc →
        s'.cpu.readReg64 .x0 = (if allowClean != 0#64 && BitVec.ofNat 64 got == 0#64 then 1#64 else 2#64) →
        s'.cpu.mem = s.cpu.mem →
        s'.cpu.os = s.cpu.os →
        s'.dev.ane = s.dev.ane →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 →
          r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 14#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction budget using Nat.strongRecOn with
  | ind budget ih =>
    intro s tr dst retPc allowClean got rem d0 hbud hremPos hva hrun hpc hcode
      hx9 hx10 hx11 hx12 hx14 hlr hfd0 hdk0 hdr0 hdrop hqueue hcont
    have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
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
    refine step_srv_read_pipe_eof (idx := 551) (desc := d0) hPre_run hPre_pc
      (hPre_pc ▸ (hPre_mem ▸ hcode).fetch_eq (idx := 551) (by decide) rfl)
      (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
      (by rw [hPre_os]; exact hfd0) hdk0 hdr0
      (by have hx1' : sPre.cpu.readReg64 .x1 = dst := by rw [hsPre]; simp [readReg64_writeReg64_gpr]
          have hx2' : sPre.cpu.readReg64 .x2 = BitVec.ofNat 64 rem := by rw [hsPre]; simp [readReg64_writeReg64_gpr]
          rw [hx1', hx2', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hva)
      (by have hx2' : sPre.cpu.readReg64 .x2 = BitVec.ofNat 64 rem := by rw [hsPre]; simp [readReg64_writeReg64_gpr]
          rw [hx2', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.lt_min.mpr ⟨hremPos, by decide⟩)
      (by rw [hPre_os, hdrop]; rfl) (by rw [hPre_os]; exact hqueue) ?_ ?_
    · intro hpos sve' _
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
      refine ih sL.dev.eintrBudget
        (by rw [hsL, hsE, hPre_dev]; rw [hPre_dev] at hpos; simp [VaneDeviceState.consumeEintr]; omega)
        (dst := dst) (retPc := retPc) (allowClean := allowClean) (got := got) (rem := rem) (d0 := d0)
        (Nat.le_refl _) hremPos hva (by rw [hsL]; simp [hE_run]) (by rw [hsL]; rfl) (hL_mem ▸ hcode)
        (by rw [hsL]; simp [hE_reg 9#5 (by decide) (by decide) (by decide) (by decide), hx9])
        (by rw [hsL]; simp [hE_reg 10#5 (by decide) (by decide) (by decide) (by decide), hx10])
        (by rw [hsL]; simp [hE_reg 11#5 (by decide) (by decide) (by decide) (by decide), hx11])
        (by rw [hsL]; simp [hE_reg 12#5 (by decide) (by decide) (by decide) (by decide), hx12])
        (by rw [hsL]; simp [hE_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14])
        (by rw [hsL]; simp [hE_reg 30#5 (by decide) (by decide) (by decide) (by decide), hlr])
        (hL_os ▸ hfd0) hdk0 hdr0 (hL_os ▸ hdrop) (hL_os ▸ hqueue) ?_
      intro s' hrun' hpc' hx0' hmem' hos' hane' hreg'
      refine hcont s' hrun' hpc' hx0' (hmem'.trans hL_mem) (hos'.trans hL_os)
        (hane'.trans (by rw [hsL, hsE, hPre_dev]; rfl)) ?_
      intro r h0 h1 h2 h8 h9 h10 h11 h12 h14
      rw [hreg' r h0 h1 h2 h8 h9 h10 h11 h12 h14, hsL]; exact hE_reg r h0 h1 h2 h8
    · intro sve' _
      apply srv_with_state; intro sR hsR
      have hR_run : sR.cpu.status = .Running := by rw [hsR]; simp [hPre_run]
      have hR_mem : sR.cpu.mem = s.cpu.mem := by rw [hsR]; simp [hPre_mem]
      have hR_code : LlmCodeLoaded sR.cpu.mem := hR_mem ▸ hcode
      have hR_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 →
          sR.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h8 => by
        rw [hsR, hsPre]; by_cases h31 : r = 31#5; · subst h31; rfl
        · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
            beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h8]
      have hR_x0 : sR.cpu.readReg64 .x0 = 0#64 := by rw [hsR]; simp [syscallRetState_readReg64]
      refine ls_cmpReg 552 .x0 .x14 hR_run (by rw [hsR]; rfl) hR_code ?_
      refine ls_bCond_false 553 .EQ 0xffffffffffffffe4#64 (by simp [hR_run]) rfl (by simpa using hR_code)
        (by simp [(condHolds_after_cmp64 _ _).1, hR_x0, hR_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14]; decide) ?_
      refine ls_cbz_true 554 561 .x0 0x1c#64 (by simp [hR_run]) rfl (by simpa using hR_code) (by simp [hR_x0]) ?_
      by_cases hAllow : allowClean = 0#64
      · refine ls_cbz_true 561 565 .x12 0x10#64 (by simp [hR_run]) rfl (by simpa using hR_code)
          (by simp [hR_reg 12#5 (by decide) (by decide) (by decide) (by decide), hx12, hAllow]) ?_
        refine ls_movz 565 .x0 2#16 0 2#64 (by simp [hR_run]) rfl (by simpa using hR_code) ?_
        refine ls_ret 566 retPc (by simp [hR_run]) rfl (by simpa using hR_code)
          (by simp [readReg64_writeReg64_gpr, hR_reg 30#5 (by decide) (by decide) (by decide) (by decide), hlr]) ?_
        refine hcont _ (by simp [hR_run]) rfl (by simp [readReg64_writeReg64_gpr, hAllow])
          (by simp [hR_mem]) (by rw [hsR]; simp [hPre_os]) (by rw [hsR]; simp [hPre_dev]) ?_
        intro r h0 h1 h2 h8 _ _ _ _ _
        by_cases h31 : r = 31#5; · subst h31; rfl
        · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0, hR_reg r h0 h1 h2 h8]
      · refine ls_cbz_false 561 .x12 0x10#64 (by simp [hR_run]) rfl (by simpa using hR_code)
          (by simp [hR_reg 12#5 (by decide) (by decide) (by decide) (by decide), hx12, hAllow]) ?_
        by_cases hGot : BitVec.ofNat 64 got = 0#64
        · refine ls_cbnz_false 562 .x11 0xc#64 (by simp [hR_run]) rfl (by simpa using hR_code)
            (by simp [hR_reg 11#5 (by decide) (by decide) (by decide) (by decide), hx11, hGot]) ?_
          refine ls_movz 563 .x0 1#16 0 1#64 (by simp [hR_run]) rfl (by simpa using hR_code) ?_
          refine ls_ret 564 retPc (by simp [hR_run]) rfl (by simpa using hR_code)
            (by simp [readReg64_writeReg64_gpr, hR_reg 30#5 (by decide) (by decide) (by decide) (by decide), hlr]) ?_
          refine hcont _ (by simp [hR_run]) rfl
            (by simp [readReg64_writeReg64_gpr, bne_iff_ne, hAllow, hGot])
            (by simp [hR_mem]) (by rw [hsR]; simp [hPre_os]) (by rw [hsR]; simp [hPre_dev]) ?_
          intro r h0 h1 h2 h8 _ _ _ _ _
          by_cases h31 : r = 31#5; · subst h31; rfl
          · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0, hR_reg r h0 h1 h2 h8]
        · refine ls_cbnz_true 562 565 .x11 0xc#64 (by simp [hR_run]) rfl (by simpa using hR_code)
            (by simp [hR_reg 11#5 (by decide) (by decide) (by decide) (by decide), hx11, hGot]) ?_
          refine ls_movz 565 .x0 2#16 0 2#64 (by simp [hR_run]) rfl (by simpa using hR_code) ?_
          refine ls_ret 566 retPc (by simp [hR_run]) rfl (by simpa using hR_code)
            (by simp [readReg64_writeReg64_gpr, hR_reg 30#5 (by decide) (by decide) (by decide) (by decide), hlr]) ?_
          refine hcont _ (by simp [hR_run]) rfl
            (by simp [readReg64_writeReg64_gpr, beq_false_of_ne hGot])
            (by simp [hR_mem]) (by rw [hsR]; simp [hPre_os]) (by rw [hsR]; simp [hPre_dev]) ?_
          intro r h0 h1 h2 h8 _ _ _ _ _
          by_cases h31 : r = 31#5; · subst h31; rfl
          · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0, hR_reg r h0 h1 h2 h8]

/-- Clean EOF at byte 0 for `fn_read_exact` (`pcAt 541`): when `0 < len`, `allowClean ≠ 0`, and
    `stdin` is at EOF (`stdinQueue = []`), returns `x0 = 1#64` with memory, `os`, and `dev.ane`
    completely unchanged. -/
theorem fn_read_exact_clean_eof {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {dst retPc allowClean : BitVec 64}
    {len : Nat} {d0 : AsmCore.FdEntry}
    (hLenPos : 0 < len) (hva : dst.toNat + len ≤ USER_VA_LIMIT) (hAllow : allowClean ≠ 0#64)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt 541) (hcode : LlmCodeLoaded s.cpu.mem)
    (hx0 : s.cpu.readReg64 .x0 = dst) (hx1 : s.cpu.readReg64 .x1 = BitVec.ofNat 64 len)
    (hx2 : s.cpu.readReg64 .x2 = allowClean) (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hfd0 : s.cpu.os.fs.fds 0#64 = some d0) (hdk0 : d0.kind = .stdio) (hdr0 : d0.accMode.canRead = true)
    (hdrop : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = []) (hqueue : s.cpu.os.fs.stdinQueue = [])
    (hcont : ∀ s',
      s'.cpu.status = .Running → s'.cpu.pc = retPc → s'.cpu.readReg64 .x0 = 1#64 →
      s'.cpu.mem = s.cpu.mem → s'.cpu.os = s.cpu.os → s'.dev.ane = s.dev.ane →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 →
        r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 14#5 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  refine ls_movReg 541 .x9 .x0 dst hrun hpc hcode hx0 ?_
  refine ls_movReg 542 .x10 .x1 (BitVec.ofNat 64 len) (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx1]) ?_
  refine ls_movz 543 .x11 0#16 0 0#64 (by simp [hrun]) rfl hcode ?_
  refine ls_movReg 544 .x12 .x2 allowClean (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx2]) ?_
  refine ls_movn 545 .x14 3#16 0 (-EINTR) (by simp [hrun]) rfl hcode ?_
  apply srv_with_state; intro s0 hs0
  refine fn_read_loop_eof s0.dev.eintrBudget (s := s0) (dst := dst) (retPc := retPc)
    (allowClean := allowClean) (got := 0) (rem := len) (d0 := d0)
    (Nat.le_refl _) hLenPos hva (by rw [hs0]; simp [hrun]) (by rw [hs0]; rfl) (by rw [hs0]; exact hcode)
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr, hlr])
    (by rw [hs0]; exact hfd0) hdk0 hdr0 (by rw [hs0]; exact hdrop) (by rw [hs0]; exact hqueue) ?_
  intro s' hrun' hpc' hx0' hmem' hos' hane' hreg'
  have hx0_1 : s'.cpu.readReg64 .x0 = 1#64 := by
    rw [hx0']; simp [bne_iff_ne, hAllow]
  refine hcont s' hrun' hpc' hx0_1 (hmem'.trans (by rw [hs0]; rfl))
    (hos'.trans (by rw [hs0]; rfl)) (hane'.trans (by rw [hs0])) ?_
  intro r h0 h1 h2 h8 h9 h10 h11 h12 h14
  rw [hreg' r h0 h1 h2 h8 h9 h10 h11 h12 h14, hs0]
  by_cases h31 : r = 31#5; · subst h31; rfl
  · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9,
      beq_false_of_ne h10, beq_false_of_ne h11, beq_false_of_ne h12, beq_false_of_ne h14]

private theorem fn_read_loop_trunc {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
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
        intro s' hrun' hpc' hx0' hf' hout' hane' ⟨ev, htr', ho', he'⟩ hreg'
        refine hcont s' hrun' hpc' hx0' (hL_mem ▸ hf') (fun a ha => (hout' a ha).trans (by rw [hL_mem]))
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
        intro s' hrun' hpc' hx0' hf' hout' hane' ⟨ev, htr', ho', he'⟩ hreg'
        refine hcont s' hrun' hpc' hx0' (hfStep.trans (hNext_mem ▸ hf')) ?_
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

/-- Truncated read / disallowed EOF specification of `fn_read_exact` (`pcAt 541`): when
    `avail.length < len` and either `allowClean = 0` or `0 < avail.length`, returns `x0 = 2#64`. -/
theorem fn_read_exact_trunc {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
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
  refine fn_read_loop_trunc (s0.dev.eintrBudget + avail.length) (s := s0) (dst := dst) (retPc := retPc)
    (allowClean := allowClean) (got := 0) (rem := len) (avail := avail) (d0 := d0)
    (Nat.le_refl _) havLt hva (by omega) (by simpa using hCond)
    (by rw [hs0]; simp [hrun]) (by rw [hs0]; rfl) (by rw [hs0]; exact hcode)
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr, hlr])
    (by rw [hs0]; exact hcw) (by rw [hs0]; exact hfd0) hdk0 hdr0
    (by rw [hs0]; exact hdrop) (by rw [hs0]; exact hqueue) ?_
  intro s' hrun' hpc' hx0' hf' hout' hane' htr' hreg'
  refine hcont s' hrun' hpc' hx0' (by rw [hs0] at hf'; exact hf')
    (fun a ha => (hout' a ha).trans (by rw [hs0]; rfl))
    (hane'.trans (by rw [hs0])) (by rw [hs0] at htr'; exact htr') ?_
  intro r h0 h1 h2 h8 h9 h10 h11 h12 h14
  rw [hreg' r h0 h1 h2 h8 h9 h10 h11 h12 h14, hs0]
  by_cases h31 : r = 31#5; · subst h31; rfl
  · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9,
      beq_false_of_ne h10, beq_false_of_ne h11, beq_false_of_ne h12, beq_false_of_ne h14]

-- ============================================================================
-- 4. `fn_write_exact` (`pcAt 569`)
-- ============================================================================

private theorem fn_write_loop_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (n : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {src retPc : BitVec 64} {rem : Nat} {d1 : AsmCore.FdEntry},
      s.dev.eintrBudget + rem ≤ n →
      src.toNat + rem ≤ USER_VA_LIMIT →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 572 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x9 = src →
      s.cpu.readReg64 .x10 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 .x14 = -EINTR →
      s.cpu.readReg64 (.gpr 30#5) = retPc →
      s.cpu.mem.canRead src rem = true →
      s.cpu.os.fs.fds 1#64 = some d1 →
      d1.kind = .stdio →
      d1.accMode.canWrite = true →
      s.cpu.os.fs.isStdioClosed 1#64 = false →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = retPc →
        s'.cpu.readReg64 .x0 = 0#64 →
        s'.cpu.mem = s.cpu.mem →
        s'.cpu.os.fs = s.cpu.os.fs →
        s'.dev.ane = s.dev.ane →
        (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧
          stdoutBytesOfTrace ev = s.cpu.mem.readBytes src rem ∧ stderrBytesOfTrace ev = []) →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 14#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s tr src retPc rem d1 hmeas hva hrun hpc hcode hx9 hx10 hx14 hlr hcr hfd1 hdk1 hdw1 hopen hcont
    cases rem with
    | zero =>
      refine ls_cbz_true 572 587 .x10 0x3c#64 hrun hpc hcode (by simpa using hx10) ?_
      refine ls_movz 587 .x0 0#16 0 0#64 (by simp [hrun]) rfl hcode ?_
      refine ls_ret 588 retPc (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hlr]) ?_
      refine hcont _ (by simp [hrun]) rfl (by simp [readReg64_writeReg64_gpr]) rfl rfl rfl
        ⟨[], by simp, rfl, rfl⟩ ?_
      intro r h0 _ _ _ _ _ _
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0]
    | succ rem' =>
      have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
      have hne0 : BitVec.ofNat 64 (rem' + 1) ≠ 0#64 :=
        bss_addr_ne_of_disjoint (a := rem' + 1) (b := 0) (by omega) (by omega) (by decide)
      refine ls_cbz_false 572 .x10 0x3c#64 hrun hpc hcode (by rw [hx10]; exact hne0) ?_
      refine ls_movz 573 .x0 1#16 0 1#64 (by simp [hrun]) rfl hcode ?_
      refine ls_movReg 574 .x1 .x9 src (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx9]) ?_
      refine ls_movReg 575 .x2 .x10 (BitVec.ofNat 64 (rem' + 1)) (by simp [hrun]) rfl hcode
        (by simp [readReg64_writeReg64_gpr, hx10]) ?_
      refine ls_movz 576 .x8 64#16 0 SYS_WRITE (by simp [hrun]) rfl hcode ?_
      apply srv_with_state; intro sPre hsPre
      have hPre_run : sPre.cpu.status = .Running := by rw [hsPre]; simp [hrun]
      have hPre_pc : sPre.cpu.pc = pcAt 577 := by rw [hsPre]; rfl
      have hPre_mem : sPre.cpu.mem = s.cpu.mem := by rw [hsPre]; rfl
      have hPre_os : sPre.cpu.os = s.cpu.os := by rw [hsPre]; rfl
      have hPre_dev : sPre.dev = s.dev := by rw [hsPre]
      have hPre_x1 : sPre.cpu.readReg64 .x1 = src := by rw [hsPre]; simp [readReg64_writeReg64_gpr]
      have hPre_x2 : sPre.cpu.readReg64 .x2 = BitVec.ofNat 64 (rem' + 1) := by rw [hsPre]; simp [readReg64_writeReg64_gpr]
      have hcrMin : sPre.cpu.mem.canRead (sPre.cpu.readReg64 .x1) (min (sPre.cpu.readReg64 .x2).toNat MAX_RW_COUNT) = true := by
        rw [hPre_mem, hPre_x1, hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hle : min (rem' + 1) MAX_RW_COUNT ≤ rem' + 1 := Nat.min_le_left _ _
        exact (canRead_split_add (a := min (rem' + 1) MAX_RW_COUNT) (b := rem' + 1 - min (rem' + 1) MAX_RW_COUNT)
          (by simpa [Nat.add_sub_cancel' hle] using hcr)).1
      refine step_srv_write_pipe (idx := 577) (desc := d1) hPre_run hPre_pc
        (hPre_pc ▸ (hPre_mem ▸ hcode).fetch_eq (idx := 577) (by decide) rfl)
        (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
        (by rw [hPre_os]; exact hfd1) hdk1 hdw1 (by rw [hPre_os]; exact hopen)
        (by rw [hPre_x1, hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hva)
        (by rw [hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.lt_min.mpr ⟨Nat.succ_pos _, by decide⟩)
        hcrMin ?_ ?_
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
        refine ls_cmpReg 578 .x0 .x14 hE_run (by rw [hsE]; rfl) hE_code ?_
        refine ls_bCond_true 579 572 .EQ 0xffffffffffffffe4#64 (by simp [hE_run]) rfl (by simpa using hE_code)
          (by simp [(condHolds_after_cmp64 _ _).1, hE_x0, hE_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14]) ?_
        apply srv_with_state; intro sL hsL
        have hL_mem : sL.cpu.mem = s.cpu.mem := by rw [hsL, hsE]; simp [hPre_mem]
        have hL_os : sL.cpu.os = s.cpu.os := by rw [hsL, hsE]; simp [hPre_os]
        refine ih (sL.dev.eintrBudget + (rem' + 1))
          (by rw [hsL, hsE, hPre_dev]; rw [hPre_dev] at hbud; simp [VaneDeviceState.consumeEintr]; omega)
          (src := src) (retPc := retPc) (rem := rem' + 1) (d1 := d1)
          (Nat.le_refl _) hva (by rw [hsL]; simp [hE_run]) (by rw [hsL]; rfl) (hL_mem ▸ hcode)
          (by rw [hsL]; simp [hE_reg 9#5 (by decide) (by decide) (by decide) (by decide), hx9])
          (by rw [hsL]; simp [hE_reg 10#5 (by decide) (by decide) (by decide) (by decide), hx10])
          (by rw [hsL]; simp [hE_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14])
          (by rw [hsL]; simp [hE_reg 30#5 (by decide) (by decide) (by decide) (by decide), hlr])
          (hL_mem ▸ hcr) (hL_os ▸ hfd1) hdk1 hdw1 (hL_os ▸ hopen) ?_
        intro s' hrun' hpc' hx0' hmem' hfs' hane' ⟨ev, htr', ho', he'⟩ hreg'
        refine hcont s' hrun' hpc' hx0' (hmem'.trans hL_mem) (hfs'.trans (by rw [hL_os]))
          (hane'.trans (by rw [hsL, hsE, hPre_dev]; rfl))
          ⟨ev, by rw [htr', hL_os], by rw [ho', hL_mem], he'⟩ ?_
        intro r h0 h1 h2 h8 h9 h10 h14
        rw [hreg' r h0 h1 h2 h8 h9 h10 h14, hsL]; exact hE_reg r h0 h1 h2 h8
      · intro k hk1 hk2 sve' _
        have hkle : k ≤ rem' + 1 := by
          rw [hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hk2
          exact Nat.le_trans hk2 (Nat.min_le_left _ _)
        apply srv_with_state; intro sW hsW
        have hW_run : sW.cpu.status = .Running := by rw [hsW]; simp [hPre_run]
        have hW_mem : sW.cpu.mem = s.cpu.mem := by rw [hsW]; simp [hPre_mem]
        have hW_code : LlmCodeLoaded sW.cpu.mem := hW_mem ▸ hcode
        have hW_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 →
            sW.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h8 => by
          rw [hsW, hsPre]; by_cases h31 : r = 31#5; · subst h31; rfl
          · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
              beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h8]
        have hW_x0 : sW.cpu.readReg64 .x0 = BitVec.ofNat 64 k := by rw [hsW]; simp [syscallRetState_readReg64]
        have hkNeEintr : (BitVec.ofNat 64 k == -EINTR) = false := beq_false_of_ne fun heq => by
          have := congrArg BitVec.toNat heq; have hE : (-EINTR : BitVec 64).toNat = 2 ^ 64 - 4 := by decide
          rw [hE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega
        have hkNotLe0 : ConditionHolds .LE (AddWithCarry64 (BitVec.ofNat 64 k) (~~~(BitVec.zeroExtend 64 0#12)) true).2 = false := by
          have h1 : (AddWithCarry64 (BitVec.ofNat 64 k) (~~~0#64) true).2.z = false ∧
              (AddWithCarry64 (BitVec.ofNat 64 k) (~~~0#64) true).2.n = (AddWithCarry64 (BitVec.ofNat 64 k) (~~~0#64) true).2.v := by
            have hlt := condHolds_lt_of_lt_2_63 (v := BitVec.ofNat 64 k) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
            have hne := bss_addr_ne_of_disjoint (a := k) (b := 0) (by omega) (by omega) (by decide)
            have hz : (AddWithCarry64 (BitVec.ofNat 64 k) (~~~0#64) true).2.z = false := by
              have := (condHolds_after_cmp64 (BitVec.ofNat 64 k) 0#64).1
              simp only [ConditionHolds, beq_false_of_ne hne] at this; exact this
            simp only [ConditionHolds, bne_eq_false_iff_eq] at hlt
            exact ⟨hz, hlt⟩
          have hz0 : BitVec.zeroExtend 64 0#12 = 0#64 := rfl
          rw [hz0]; simp only [ConditionHolds, h1.1, h1.2, beq_self_eq_true]; rfl
        refine ls_cmpReg 578 .x0 .x14 hW_run (by rw [hsW]; rfl) hW_code ?_
        refine ls_bCond_false 579 .EQ 0xffffffffffffffe4#64 (by simp [hW_run]) rfl (by simpa using hW_code)
          (by simp [(condHolds_after_cmp64 _ _).1, hW_x0, hW_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14, hkNeEintr]) ?_
        refine ls_cmpImm 580 .x0 0#12 false (by simp [hW_run]) rfl (by simpa using hW_code) ?_
        refine ls_bCond_false 581 .LE 0x10#64 (by simp [hW_run]) rfl (by simpa using hW_code)
          (by simpa [hW_x0] using hkNotLe0) ?_
        refine ls_addRegLsl 582 .x9 .x9 .x0 0 (src + BitVec.ofNat 64 k) (by simp [hW_run]) rfl (by simpa using hW_code)
          (by simp [hW_x0, hW_reg 9#5 (by decide) (by decide) (by decide) (by decide), hx9]) ?_
        refine ls_subReg 583 .x10 .x10 .x0 (BitVec.ofNat 64 (rem' + 1 - k)) (by simp [hW_run]) rfl (by simpa using hW_code)
          (by simp [readReg64_writeReg64_gpr, hW_x0, hW_reg 10#5 (by decide) (by decide) (by decide) (by decide), hx10, bv64_sub_ofNat hkle (by omega)]) ?_
        refine ls_b 584 572 0xffffffffffffffd0#64 (by simp [hW_run]) rfl (by simpa using hW_code) ?_
        apply srv_with_state; intro sNext hsNext
        have hNext_mem : sNext.cpu.mem = s.cpu.mem := by rw [hsNext]; simpa using hW_mem
        have hNext_os : sNext.cpu.os = s.cpu.os.appendTrace (TraceEvent.ofBytes .stdout (s.cpu.mem.readBytes src k)) := by
          rw [hsNext, hsW]; simp only [setPC_os, writeReg64_os, setPState_os, syscallRetState_os]; rw [hPre_os, hPre_mem, hPre_x1]
        have hNext_va : (src + BitVec.ofNat 64 k).toNat + (rem' + 1 - k) ≤ USER_VA_LIMIT := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hcrRest : s.cpu.mem.canRead (src + BitVec.ofNat 64 k) (rem' + 1 - k) = true := by
          have hsp : rem' + 1 = k + (rem' + 1 - k) := by omega
          exact (canRead_split_add (hsp ▸ hcr)).2
        have hOutErr := traceBytes_ofStdoutBytes (s.cpu.mem.readBytes src k)
        refine ih (sNext.dev.eintrBudget + (rem' + 1 - k))
          (by rw [hsNext, hsW, hPre_dev]; omega)
          (src := src + BitVec.ofNat 64 k) (retPc := retPc) (rem := rem' + 1 - k) (d1 := d1)
          (Nat.le_refl _) hNext_va (by rw [hsNext]; simp [hW_run]) (by rw [hsNext]; rfl) (hNext_mem ▸ hcode)
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hW_reg 14#5 (by decide) (by decide) (by decide) (by decide), hx14])
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hW_reg 30#5 (by decide) (by decide) (by decide) (by decide), hlr])
          (hNext_mem ▸ hcrRest) (by rw [hNext_os]; simp [hfd1]) hdk1 hdw1 (by rw [hNext_os]; simp [hopen]) ?_
        intro s' hrun' hpc' hx0' hmem' hfs' hane' ⟨ev, htr', ho', he'⟩ hreg'
        refine hcont s' hrun' hpc' hx0' (hmem'.trans hNext_mem) (hfs'.trans (by rw [hNext_os]; rfl))
          (hane'.trans (by rw [hsNext, hsW, hPre_dev]))
          ⟨TraceEvent.ofBytes .stdout (s.cpu.mem.readBytes src k) ++ ev,
            by rw [htr', hNext_os]; simp [List.append_assoc],
            by rw [stdoutBytesOfTrace_append, hOutErr.1, ho', hNext_mem, ← readBytes_append_split,
                   Nat.add_sub_cancel' hkle],
            by rw [stderrBytesOfTrace_append, hOutErr.2, he']; rfl⟩ ?_
        intro r h0 h1 h2 h8 h9 h10 h14
        rw [hreg' r h0 h1 h2 h8 h9 h10 h14, hsNext]
        by_cases h31 : r = 31#5; · subst h31; rfl
        · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9,
            beq_false_of_ne h10, hW_reg r h0 h1 h2 h8]

/-- Exact specification of `fn_write_exact` (`pcAt 569`): writes `len` bytes from `src` to `stdout`
    under arbitrary partial pipe writes and finite demonic `-EINTR`, returning `x0 = 0#64` with
    zero `stderr` output, memory and `fs` unchanged, and preserving all registers outside
    `{x0, x1, x2, x8, x9, x10, x14}`. -/
theorem fn_write_exact_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {src retPc : BitVec 64} {len : Nat} {d1 : AsmCore.FdEntry}
    (hva : src.toNat + len ≤ USER_VA_LIMIT)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt 569) (hcode : LlmCodeLoaded s.cpu.mem)
    (hx0 : s.cpu.readReg64 .x0 = src) (hx1 : s.cpu.readReg64 .x1 = BitVec.ofNat 64 len)
    (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hcr : s.cpu.mem.canRead src len = true)
    (hfd1 : s.cpu.os.fs.fds 1#64 = some d1) (hdk1 : d1.kind = .stdio) (hdw1 : d1.accMode.canWrite = true)
    (hopen : s.cpu.os.fs.isStdioClosed 1#64 = false)
    (hcont : ∀ s',
      s'.cpu.status = .Running → s'.cpu.pc = retPc → s'.cpu.readReg64 .x0 = 0#64 →
      s'.cpu.mem = s.cpu.mem → s'.cpu.os.fs = s.cpu.os.fs → s'.dev.ane = s.dev.ane →
      (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧
        stdoutBytesOfTrace ev = s.cpu.mem.readBytes src len ∧ stderrBytesOfTrace ev = []) →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 14#5 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  refine ls_movReg 569 .x9 .x0 src hrun hpc hcode hx0 ?_
  refine ls_movReg 570 .x10 .x1 (BitVec.ofNat 64 len) (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx1]) ?_
  refine ls_movn 571 .x14 3#16 0 (-EINTR) (by simp [hrun]) rfl hcode ?_
  apply srv_with_state; intro s0 hs0
  refine fn_write_loop_spec (s0.dev.eintrBudget + len) (s := s0) (src := src) (retPc := retPc)
    (rem := len) (d1 := d1) (Nat.le_refl _) hva
    (by rw [hs0]; simp [hrun]) (by rw [hs0]; rfl) (by rw [hs0]; exact hcode)
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr, hlr])
    (by rw [hs0]; exact hcr) (by rw [hs0]; exact hfd1) hdk1 hdw1 (by rw [hs0]; exact hopen) ?_
  intro s' hrun' hpc' hx0' hmem' hfs' hane' htr' hreg'
  refine hcont s' hrun' hpc' hx0' (hmem'.trans (by rw [hs0]; rfl)) (hfs'.trans (by rw [hs0]; rfl))
    (hane'.trans (by rw [hs0])) (by rw [hs0] at htr'; exact htr') ?_
  intro r h0 h1 h2 h8 h9 h10 h14
  rw [hreg' r h0 h1 h2 h8 h9 h10 h14, hs0]
  by_cases h31 : r = 31#5; · subst h31; rfl
  · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9,
      beq_false_of_ne h10, beq_false_of_ne h14]

end Vane.Proofs.Elf.LlmLeafLoops
