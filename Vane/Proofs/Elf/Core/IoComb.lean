module

public import Vane.Proofs.Elf.Core.Plan
public import Vane.Proofs.Elf.Core.LeafMem
import Vane.Proofs.Elf.Core.StepComb
import Vane.Proofs.Elf.Core.SyscallComb

public section

/-!
# Shared Relational Pipe I/O Loop Combinators (`Vane.Proofs.Elf.Core.IoComb`)

Server-agnostic strong-induction proofs for relational partial pipe I/O + finite demonic
`-EINTR` retry loops, shared across `Vane/Proofs/Elf/Server/IoLoops.lean` and
`Vane/Proofs/Elf/Llm/LeafLoopsIo.lean`:
1. `ReadLoopFetches` + `pipe_read_loop_full`, `pipe_read_loop_eof`, `pipe_read_loop_trunc`
   (15-instruction `read_exact` loop with `x11 = got` counter).
2. `ReadNoGotLoopFetches` + `pipe_read_nogot_loop_full`, `pipe_read_nogot_loop_trunc`
   (13-instruction payload `read_exact` loop without `x11` counter).
3. `WriteLoopFetches` + `pipe_write_loop_full`
   (13-instruction `write_exact` loop appending atomically to `stdout` with zero `stderr`).
-/

namespace Vane.Proofs.Elf.Core.IoComb

open AsmCore
open AsmCore.Process
open Arm64
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Core.StepComb
open Vane.Proofs.Elf.Core.LeafMem
open Vane.Proofs.Elf.Core.SyscallComb

-- ============================================================================
-- 0. Self-Contained Trace, Memory-Readback, & Compact Framing Abbreviations
-- ============================================================================

private theorem stdoutBytesOfTrace_append_core (a b : List AsmCore.TraceEvent) :
    stdoutBytesOfTrace (a ++ b) = stdoutBytesOfTrace a ++ stdoutBytesOfTrace b := List.filterMap_append

private theorem stderrBytesOfTrace_append_core (a b : List AsmCore.TraceEvent) :
    stderrBytesOfTrace (a ++ b) = stderrBytesOfTrace a ++ stderrBytesOfTrace b := List.filterMap_append

private theorem traceBytes_ofStdinBytes_core (bs : List (BitVec 8)) :
    stdoutBytesOfTrace (TraceEvent.ofStdinBytes bs) = [] ∧ stderrBytesOfTrace (TraceEvent.ofStdinBytes bs) = [] :=
  ⟨by induction bs with | nil => rfl | cons _ _ _ => simp [TraceEvent.ofStdinBytes, stdoutBytesOfTrace],
   by induction bs with | nil => rfl | cons _ _ _ => simp [TraceEvent.ofStdinBytes, stderrBytesOfTrace]⟩

private theorem traceBytes_ofStdoutBytes_core (bs : List (BitVec 8)) :
    stdoutBytesOfTrace (TraceEvent.ofBytes .stdout bs) = bs ∧ stderrBytesOfTrace (TraceEvent.ofBytes .stdout bs) = [] :=
  ⟨by induction bs with | nil => rfl | cons _ _ ih => simpa [TraceEvent.ofBytes, stdoutBytesOfTrace] using ih,
   by induction bs with | nil => rfl | cons _ _ _ => simp [TraceEvent.ofBytes, stderrBytesOfTrace]⟩

private theorem readBytes_append_split_core (m : Arm64.Memory) (addr : BitVec 64) (a b : Nat) :
    m.readBytes addr (a + b) = m.readBytes addr a ++ m.readBytes (addr + BitVec.ofNat 64 a) b := by
  induction a generalizing addr with
  | zero => simp [Mem.readBytes]
  | succ k ih =>
    rw [Nat.succ_add]; simp only [Mem.readBytes, List.cons_append]; congr 1
    rw [ih (addr + 1#64), BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm]

private theorem writeBytes_readBytes_eq_core (m : Arm64.Memory) (dst : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64) : (m.writeBytes dst bs).readBytes dst bs.length = bs := by
  induction bs generalizing m dst with
  | nil => rfl
  | cons b rest ih =>
    simp only [Mem.writeBytes, List.length_cons, Mem.readBytes]; congr 1
    · have hne : ∀ j < rest.length, dst ≠ (dst + 1#64) + BitVec.ofNat 64 j := fun j hj heq => by
        rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
            ← BitVec.ofNat_add, Nat.add_comm] at heq
        have hsub := congrArg (· - dst) heq
        simp only [BitVec.sub_self, BitVec.add_comm dst, BitVec.add_sub_cancel] at hsub
        have hnat := congrArg BitVec.toNat hsub
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by rw [List.length_cons] at hlen; omega : j + 1 < 2 ^ 64)] at hnat
        omega
      rw [writeBytes_read8_disjoint (m := m.write8 dst b) rest hne, write8_read8_self]
    · exact ih (m.write8 dst b) (dst + 1#64) (by rw [List.length_cons] at hlen; omega)

private theorem bv64_ofNat_ne_neg_eintr {k : Nat} (hk : k < 2 ^ 63) :
    (BitVec.ofNat 64 k == -EINTR) = false :=
  beq_false_of_ne fun heq => by
    have := congrArg BitVec.toNat heq; have hE : (-EINTR : BitVec 64).toNat = 2 ^ 64 - 4 := by decide
    rw [hE, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; omega

private abbrev KeepSys (r : BitVec 5) : Prop := r ≠ 0#5 ∧ r ≠ 1#5 ∧ r ≠ 2#5 ∧ r ≠ 8#5
private abbrev Keep13 (r : BitVec 5) : Prop := KeepSys r ∧ r ≠ 9#5 ∧ r ≠ 10#5
private abbrev Keep15 (r : BitVec 5) : Prop := Keep13 r ∧ r ≠ 11#5
private abbrev RegEq (P : BitVec 5 → Prop) (s s' : VaneState) : Prop :=
  ∀ r, P r → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)

private abbrev ReadRetryCont (target : TaskStream.Target) (done : VaneState → List VaneEffect → Prop)
    (pcLoop : Nat) (s : VaneState) (tr : List VaneEffect) : Prop :=
  ∀ sL, 0 < s.dev.eintrBudget → sL.dev = s.dev.consumeEintr →
    sL.cpu.status = .Running → sL.cpu.pc = pcAt pcLoop → sL.cpu.mem = s.cpu.mem → sL.cpu.os = s.cpu.os →
    RegEq KeepSys s sL → VaneServerStepReachesTrace target done sL tr

private abbrev ReadStepCont (target : TaskStream.Target) (done : VaneState → List VaneEffect → Prop)
    (pcLoop : Nat) (Inv : VaneState → Nat → Prop) (RK : BitVec 5 → Prop)
    (s : VaneState) (tr : List VaneEffect) (dst : BitVec 64) (got rem : Nat)
    (avail : List (BitVec 8)) (d0 : AsmCore.FdEntry) : Prop :=
  ∀ (k : Nat) (sNext : VaneState), 1 ≤ k → k ≤ rem → k ≤ avail.length →
    sNext.cpu.status = .Running → sNext.cpu.pc = pcAt pcLoop → Inv sNext (got + k) →
    sNext.cpu.mem = s.cpu.mem.writeBytes dst (avail.take k) →
    sNext.cpu.os = (s.cpu.os.setFs ({ s.cpu.os.fs with stdinPos := s.cpu.os.fs.stdinPos + k }.setFd 0#64 (some { d0 with offset := s.cpu.os.fs.stdinPos + k }))).appendTrace (TraceEvent.ofStdinBytes (avail.take k)) →
    sNext.dev = s.dev → sNext.cpu.readReg64 .x9 = dst + BitVec.ofNat 64 k →
    sNext.cpu.readReg64 .x10 = BitVec.ofNat 64 (rem - k) → RegEq RK s sNext →
    MemFramePreserved s.cpu.mem sNext.cpu.mem → VaneServerStepReachesTrace target done sNext tr

private abbrev ReadStepSpec (target : TaskStream.Target) (done : VaneState → List VaneEffect → Prop)
    (pcLoop : Nat) (Inv : VaneState → Nat → Prop) (RK : BitVec 5 → Prop) : Prop :=
  ∀ (s : VaneState) (tr : List VaneEffect) (dst : BitVec 64) (got rem : Nat) (avail : List (BitVec 8)) (d0 : AsmCore.FdEntry),
    0 < rem → dst.toNat + rem ≤ USER_VA_LIMIT → avail.isEmpty = false →
    s.cpu.status = .Running → s.cpu.pc = pcAt pcLoop → Inv s got →
    s.cpu.readReg64 .x9 = dst → s.cpu.readReg64 .x10 = BitVec.ofNat 64 rem →
    s.cpu.readReg64 (.gpr 14#5) = -EINTR → s.cpu.mem.canWrite dst rem = true →
    s.cpu.os.fs.fds 0#64 = some d0 → d0.kind = .stdio → d0.accMode.canRead = true →
    s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = avail →
    ReadRetryCont target done pcLoop s tr →
    ReadStepCont target done pcLoop Inv RK s tr dst got rem avail d0 →
    VaneServerStepReachesTrace target done s tr

private theorem pipe_io_prologue {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcLoop : Nat} {offDone : BitVec 64} {fdImm nrImm : BitVec 16} (fdVal nrVal : BitVec 64)
    {s : VaneState} {tr : List VaneEffect} {buf : BitVec 64} {rem : Nat}
    (hremPos : 0 < rem) (hremLt : rem < 2 ^ 64) (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt pcLoop)
    (fCbz : baseCpuProgram.fetchMem s.cpu.mem (pcAt pcLoop) = some (.cbz .W64 false .x10 offDone))
    (fFd : baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcLoop + 1)) = some (.moveWide .W64 .MOVZ .x0 fdImm 0))
    (fBuf : baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcLoop + 2)) = some (.logicalShift .W64 .ORR .x1 .xzr .x9 .LSL 0))
    (fCnt : baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcLoop + 3)) = some (.logicalShift .W64 .ORR .x2 .xzr .x10 .LSL 0))
    (fNr : baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcLoop + 4)) = some (.moveWide .W64 .MOVZ .x8 nrImm 0))
    (hFdVal : fdImm.zeroExtend 64 <<< 0 = fdVal) (hNrVal : nrImm.zeroExtend 64 <<< 0 = nrVal)
    (hx9 : s.cpu.readReg64 .x9 = buf) (hx10 : s.cpu.readReg64 .x10 = BitVec.ofNat 64 rem)
    (hcont : ∀ sPre,
      sPre.cpu.status = .Running → sPre.cpu.pc = pcAt (pcLoop + 5) →
      sPre.cpu.mem = s.cpu.mem → sPre.cpu.os = s.cpu.os → sPre.dev = s.dev →
      sPre.cpu.readReg64 .x0 = fdVal → sPre.cpu.readReg64 .x1 = buf →
      sPre.cpu.readReg64 .x2 = BitVec.ofNat 64 rem → sPre.cpu.readReg64 .x8 = nrVal →
      RegEq KeepSys s sPre → VaneServerStepReachesTrace target done sPre tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hne0 : BitVec.ofNat 64 rem ≠ 0#64 := bss_addr_ne_of_disjoint (a := rem) (b := 0) (by omega) (by omega) (by decide)
  refine step_cbz_false pcLoop .x10 offDone hrun hpc fCbz (by rw [hx10]; exact hne0) ?_
  refine step_movz (pcLoop + 1) .x0 fdImm 0 fdVal (by simp [hrun]) rfl fFd ?_ hFdVal
  refine step_movReg (pcLoop + 2) .x1 .x9 buf (by simp [hrun]) rfl fBuf (by simp [readReg64_writeReg64_gpr, hx9]) ?_
  refine step_movReg (pcLoop + 3) .x2 .x10 (BitVec.ofNat 64 rem) (by simp [hrun]) rfl fCnt (by simp [readReg64_writeReg64_gpr, hx10]) ?_
  refine step_movz (pcLoop + 4) .x8 nrImm 0 nrVal (by simp [hrun]) rfl fNr ?_ hNrVal
  apply with_state; intro sPre hsPre
  refine hcont sPre (by rw [hsPre]; simp [hrun]) (by rw [hsPre]; rfl) (by rw [hsPre]; rfl)
    (by rw [hsPre]; rfl) (by rw [hsPre]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) ?_
  intro r ⟨h0, h1, h2, h8⟩; rw [hsPre]; by_cases h31 : r = 31#5; · subst h31; rfl
  · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h8]

private theorem pipe_eintr_retry {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcLoop : Nat} {s sPre : VaneState} {tr : List VaneEffect} {sve' : SveState}
    (hPre_run : sPre.cpu.status = .Running) (hPre_mem : sPre.cpu.mem = s.cpu.mem)
    (hPre_os : sPre.cpu.os = s.cpu.os) (hPre_dev : sPre.dev = s.dev) (hPre_reg : RegEq KeepSys s sPre)
    (hx14 : s.cpu.readReg64 (.gpr 14#5) = -EINTR)
    (fCmp : baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcLoop + 6)) = some (.addSubShift .W64 .SUBS .xzr .x0 (.gpr 14#5) .LSL 0))
    (fBeq : baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcLoop + 7)) = some (.bCond .EQ 0xffffffffffffffe4#64))
    (hcont : ∀ sL, sL.dev = s.dev.consumeEintr → sL.cpu.status = .Running → sL.cpu.pc = pcAt pcLoop →
      sL.cpu.mem = s.cpu.mem → sL.cpu.os = s.cpu.os → RegEq KeepSys s sL → VaneServerStepReachesTrace target done sL tr) :
    VaneServerStepReachesTrace target done
      ⟨syscallRetState sPre.cpu sPre.cpu.mem sPre.cpu.os (-EINTR) sve' (pcAt (pcLoop + 5 + 1)), sPre.dev.consumeEintr⟩ tr := by
  have hEinDst : pcAt (pcLoop + 7) + 0xffffffffffffffe4#64 = pcAt pcLoop := pcAt_sub_const pcLoop 7 0xffffffffffffffe4#64 (by decide)
  apply with_state; intro sE hsE
  have hE_run : sE.cpu.status = .Running := by rw [hsE]; simp [hPre_run]
  have hE_mem : sE.cpu.mem = s.cpu.mem := by rw [hsE]; simp [hPre_mem]
  have hE_reg : RegEq KeepSys s sE := fun r hr => by
    rw [hsE]; by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [syscallRetState_readReg64, beq_false_of_ne h31, beq_false_of_ne hr.1, hPre_reg r hr]
  have hE_x0 : sE.cpu.readReg64 .x0 = -EINTR := by rw [hsE]; simp [syscallRetState_readReg64]
  refine step_cmpReg (pcLoop + 6) .x0 (.gpr 14#5) hE_run (by rw [hsE]; rfl) (hE_mem ▸ fCmp) ?_
  refine step_bCond_true (pcLoop + 7) pcLoop .EQ 0xffffffffffffffe4#64 (by simp [hE_run]) rfl (hE_mem ▸ fBeq)
    (by simp only [CpuState.setPC, CpuState.setPState, hE_x0, hE_reg 14#5 (by decide), hx14, (condHolds_after_cmp64 _ _).1, beq_self_eq_true]) ?_ hEinDst
  exact hcont _ (by rw [hsE, hPre_dev]) (by simp [hE_run]) rfl (by simp [hE_mem]) (by rw [hsE]; simp [hPre_os]) hE_reg

private theorem pipe_read_avail_prefix {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcLoop : Nat} {offDone : BitVec 64} {s : VaneState} {tr : List VaneEffect}
    {dst : BitVec 64} {rem : Nat} {avail : List (BitVec 8)} {d0 : AsmCore.FdEntry}
    (hremPos : 0 < rem) (hva : dst.toNat + rem ≤ USER_VA_LIMIT) (hAvailNe : avail.isEmpty = false)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt pcLoop)
    (fCbz : baseCpuProgram.fetchMem s.cpu.mem (pcAt pcLoop) = some (.cbz .W64 false .x10 offDone))
    (fFd : baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcLoop + 1)) = some (.moveWide .W64 .MOVZ .x0 0#16 0))
    (fBuf : baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcLoop + 2)) = some (.logicalShift .W64 .ORR .x1 .xzr .x9 .LSL 0))
    (fCnt : baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcLoop + 3)) = some (.logicalShift .W64 .ORR .x2 .xzr .x10 .LSL 0))
    (fNr : baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcLoop + 4)) = some (.moveWide .W64 .MOVZ .x8 63#16 0))
    (fSvc : baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcLoop + 5)) = some (.system false 0#16))
    (fCmp : ∀ m', MemFramePreserved s.cpu.mem m' → baseCpuProgram.fetchMem m' (pcAt (pcLoop + 6)) = some (.addSubShift .W64 .SUBS .xzr .x0 (.gpr 14#5) .LSL 0))
    (fBeq : ∀ m', MemFramePreserved s.cpu.mem m' → baseCpuProgram.fetchMem m' (pcAt (pcLoop + 7)) = some (.bCond .EQ 0xffffffffffffffe4#64))
    (hx9 : s.cpu.readReg64 .x9 = dst) (hx10 : s.cpu.readReg64 .x10 = BitVec.ofNat 64 rem)
    (hx14 : s.cpu.readReg64 (.gpr 14#5) = -EINTR) (hcw : s.cpu.mem.canWrite dst rem = true)
    (hfd0 : s.cpu.os.fs.fds 0#64 = some d0) (hdk0 : d0.kind = .stdio) (hdr0 : d0.accMode.canRead = true)
    (hdrop : s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = avail)
    (hRetry : ReadRetryCont target done pcLoop s tr)
    (hPost : ∀ (k : Nat) (sR : VaneState), 1 ≤ k → k ≤ rem → k ≤ avail.length →
      sR.cpu.status = .Running → sR.cpu.pc = pcAt (pcLoop + 8) →
      sR.cpu.mem = s.cpu.mem.writeBytes dst (avail.take k) → MemFramePreserved s.cpu.mem sR.cpu.mem →
      sR.cpu.os = (s.cpu.os.setFs ({ s.cpu.os.fs with stdinPos := s.cpu.os.fs.stdinPos + k }.setFd 0#64 (some { d0 with offset := s.cpu.os.fs.stdinPos + k }))).appendTrace (TraceEvent.ofStdinBytes (avail.take k)) →
      sR.dev = s.dev → sR.cpu.readReg64 .x0 = BitVec.ofNat 64 k → RegEq KeepSys s sR →
      VaneServerStepReachesTrace target done sR tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  refine pipe_io_prologue 0#64 SYS_READ hremPos (by omega) hrun hpc fCbz fFd fBuf fCnt fNr (by decide) (by decide) hx9 hx10 ?_
  intro sPre hPre_run hPre_pc hPre_mem hPre_os hPre_dev hPre_x0 hPre_x1 hPre_x2 hPre_x8 hPre_reg
  refine step_read_pipe_avail (idx := pcLoop + 5) (desc := d0) hPre_run hPre_pc (by rw [hPre_pc, hPre_mem]; exact fSvc) hPre_x8 hPre_x0
    (by rw [hPre_os]; exact hfd0) hdk0 hdr0
    (by rw [hPre_x1, hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hva)
    (by rw [hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.lt_min.mpr ⟨hremPos, by decide⟩)
    (by rw [hPre_os, hdrop]; exact hAvailNe)
    (fun k _ hk2 => by
      rw [hPre_x1, hPre_mem]
      have hkle : k ≤ rem := by rw [hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hk2; exact Nat.le_trans hk2 (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _))
      exact (canWrite_split_add (a := k) (b := rem - k) (by simpa [Nat.add_sub_cancel' hkle] using hcw)).1) ?_ ?_
  · intro hbud sve' _
    exact pipe_eintr_retry hPre_run hPre_mem hPre_os hPre_dev hPre_reg hx14
      (fCmp _ (MemFramePreserved.refl _)) (fBeq _ (MemFramePreserved.refl _))
      (fun sL hdev hLrun hLpc hLmem hLos hLreg => hRetry sL (hPre_dev ▸ hbud) hdev hLrun hLpc hLmem hLos hLreg)
  · intro k hk1 hk2 sve' _
    have hkle : k ≤ rem := by rw [hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hk2; exact Nat.le_trans hk2 (Nat.le_trans (Nat.min_le_left _ _) (Nat.min_le_left _ _))
    have hkleAv : k ≤ avail.length := by rw [hPre_os, hdrop] at hk2; exact Nat.le_trans hk2 (Nat.min_le_right _ _)
    have htakeEq : (sPre.cpu.os.fs.stdin.drop sPre.cpu.os.fs.stdinPos).take k = avail.take k := by rw [hPre_os, hdrop]
    have htkLen : (avail.take k).length = k := List.length_take_of_le hkleAv
    have hfStep : MemFramePreserved s.cpu.mem (s.cpu.mem.writeBytes dst (avail.take k)) :=
      memFramePreserved_writeBytes (avail.take k) (by rw [htkLen]; exact (canWrite_split_add (a := k) (b := rem - k) (by simpa [Nat.add_sub_cancel' hkle] using hcw)).1)
    apply with_state; intro sR hsR
    have hR_run : sR.cpu.status = .Running := by rw [hsR]; simp [hPre_run]
    have hR_mem : sR.cpu.mem = s.cpu.mem.writeBytes dst (avail.take k) := by rw [hsR]; simp [hPre_mem, hPre_x1, htakeEq]
    have hR_reg : RegEq KeepSys s sR := fun r hr => by
      rw [hsR]; by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [syscallRetState_readReg64, beq_false_of_ne h31, beq_false_of_ne hr.1, hPre_reg r hr]
    have hR_x0 : sR.cpu.readReg64 .x0 = BitVec.ofNat 64 k := by rw [hsR]; simp [syscallRetState_readReg64]
    refine step_cmpReg (pcLoop + 6) .x0 (.gpr 14#5) hR_run (by rw [hsR]; rfl) (hR_mem ▸ fCmp _ hfStep) ?_
    refine step_bCond_false (pcLoop + 7) .EQ 0xffffffffffffffe4#64 (by simp [hR_run]) rfl (by simp only [setPC_mem, setPState_mem, hR_mem]; exact fBeq _ hfStep)
      (by simp only [CpuState.setPC, CpuState.setPState, hR_x0, hR_reg 14#5 (by decide), hx14, (condHolds_after_cmp64 _ _).1, bv64_ofNat_ne_neg_eintr (k := k) (by omega)]) ?_
    exact hPost k _ hk1 hkle hkleAv (by simp [hR_run]) rfl (by simp only [setPC_mem, setPState_mem, hR_mem])
      (by simp only [setPC_mem, setPState_mem, hR_mem]; exact hfStep)
      (by rw [hsR]; simp only [setPC_os, setPState_os, syscallRetState_os]; rw [htakeEq, hPre_os])
      (by rw [hsR, hPre_dev]) (by simp only [setPC_readReg64, setPState_readReg64, hR_x0])
      (fun r hr => by simp only [setPC_readReg64, setPState_readReg64, hR_reg r hr])

private theorem pipe_read_eof_gen {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcLoop : Nat} {offDone : BitVec 64} (budget : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {dst : BitVec 64} {rem : Nat} {d0 : AsmCore.FdEntry},
      s.dev.eintrBudget ≤ budget → 0 < rem → dst.toNat + rem ≤ USER_VA_LIMIT →
      s.cpu.status = .Running → s.cpu.pc = pcAt pcLoop →
      baseCpuProgram.fetchMem s.cpu.mem (pcAt pcLoop) = some (.cbz .W64 false .x10 offDone) →
      baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcLoop + 1)) = some (.moveWide .W64 .MOVZ .x0 0#16 0) →
      baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcLoop + 2)) = some (.logicalShift .W64 .ORR .x1 .xzr .x9 .LSL 0) →
      baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcLoop + 3)) = some (.logicalShift .W64 .ORR .x2 .xzr .x10 .LSL 0) →
      baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcLoop + 4)) = some (.moveWide .W64 .MOVZ .x8 63#16 0) →
      baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcLoop + 5)) = some (.system false 0#16) →
      baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcLoop + 6)) = some (.addSubShift .W64 .SUBS .xzr .x0 (.gpr 14#5) .LSL 0) →
      baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcLoop + 7)) = some (.bCond .EQ 0xffffffffffffffe4#64) →
      s.cpu.readReg64 .x9 = dst → s.cpu.readReg64 .x10 = BitVec.ofNat 64 rem → s.cpu.readReg64 (.gpr 14#5) = -EINTR →
      s.cpu.os.fs.fds 0#64 = some d0 → d0.kind = .stdio → d0.accMode.canRead = true →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = [] → s.cpu.os.fs.stdinQueue = [] →
      (∀ sR, sR.cpu.status = .Running → sR.cpu.pc = pcAt (pcLoop + 8) → sR.cpu.mem = s.cpu.mem →
        sR.cpu.os = s.cpu.os → sR.dev.ane = s.dev.ane → sR.cpu.readReg64 .x0 = 0#64 → RegEq KeepSys s sR →
        VaneServerStepReachesTrace target done sR tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction budget using Nat.strongRecOn with
  | ind budget ih =>
    intro s tr dst rem d0 hbud hremPos hva hrun hpc fCbz fFd fBuf fCnt fNr fSvc fCmp fBeq hx9 hx10 hx14 hfd0 hdk0 hdr0 hdrop hqueue hTail
    have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
    refine pipe_io_prologue 0#64 SYS_READ hremPos (by omega) hrun hpc fCbz fFd fBuf fCnt fNr (by decide) (by decide) hx9 hx10 ?_
    intro sPre hPre_run hPre_pc hPre_mem hPre_os hPre_dev hPre_x0 hPre_x1 hPre_x2 hPre_x8 hPre_reg
    refine step_read_pipe_eof (idx := pcLoop + 5) (desc := d0) hPre_run hPre_pc (by rw [hPre_pc, hPre_mem]; exact fSvc) hPre_x8 hPre_x0
      (by rw [hPre_os]; exact hfd0) hdk0 hdr0
      (by rw [hPre_x1, hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hva)
      (by rw [hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.lt_min.mpr ⟨hremPos, by decide⟩)
      (by rw [hPre_os, hdrop]; rfl) (by rw [hPre_os]; exact hqueue) ?_ ?_
    · intro hpos sve' _
      refine pipe_eintr_retry hPre_run hPre_mem hPre_os hPre_dev hPre_reg hx14 fCmp fBeq ?_
      intro sL hdev hLrun hLpc hLmem hLos hLreg
      refine ih sL.dev.eintrBudget (by rw [hdev]; rw [hPre_dev] at hpos; simp [VaneDeviceState.consumeEintr]; omega)
        (Nat.le_refl _) hremPos hva hLrun hLpc (hLmem ▸ fCbz) (hLmem ▸ fFd) (hLmem ▸ fBuf) (hLmem ▸ fCnt)
        (hLmem ▸ fNr) (hLmem ▸ fSvc) (hLmem ▸ fCmp) (hLmem ▸ fBeq)
        (by rw [hLreg 9#5 (by decide), hx9]) (by rw [hLreg 10#5 (by decide), hx10]) (by rw [hLreg 14#5 (by decide), hx14])
        (hLos ▸ hfd0) hdk0 hdr0 (hLos ▸ hdrop) (hLos ▸ hqueue) ?_
      intro sR hRrun hRpc hRmem hRos hRane hRx0 hRreg
      exact hTail sR hRrun hRpc (hRmem.trans hLmem) (hRos.trans hLos) (hRane.trans (by rw [hdev]; rfl)) hRx0 (fun r hr => (hRreg r hr).trans (hLreg r hr))
    · intro sve' _
      apply with_state; intro sR hsR
      have hR_run : sR.cpu.status = .Running := by rw [hsR]; simp [hPre_run]
      have hR_mem : sR.cpu.mem = s.cpu.mem := by rw [hsR]; simp [hPre_mem]
      have hR_reg : RegEq KeepSys s sR := fun r hr => by
        rw [hsR]; by_cases h31 : r = 31#5; · subst h31; rfl
        · simp [syscallRetState_readReg64, beq_false_of_ne h31, beq_false_of_ne hr.1, hPre_reg r hr]
      have hR_x0 : sR.cpu.readReg64 .x0 = 0#64 := by rw [hsR]; simp [syscallRetState_readReg64]
      refine step_cmpReg (pcLoop + 6) .x0 (.gpr 14#5) hR_run (by rw [hsR]; rfl) (hR_mem ▸ fCmp) ?_
      refine step_bCond_false (pcLoop + 7) .EQ 0xffffffffffffffe4#64 (by simp [hR_run]) rfl (hR_mem ▸ fBeq)
        (by simp only [CpuState.setPC, CpuState.setPState, hR_x0, hR_reg 14#5 (by decide), hx14, (condHolds_after_cmp64 0#64 (-EINTR)).1]; decide) ?_
      exact hTail _ (by simp [hR_run]) rfl (by simp only [setPC_mem, setPState_mem, hR_mem]) (by rw [hsR]; simp [hPre_os])
        (by rw [hsR, hPre_dev]) (by simp only [setPC_readReg64, setPState_readReg64, hR_x0])
        (fun r hr => by simp only [setPC_readReg64, setPState_readReg64, hR_reg r hr])

private theorem pipe_read_full_ind {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcLoop pcDone : Nat} {offDone : BitVec 64} {Inv : VaneState → Nat → Prop} {RK : BitVec 5 → Prop}
    (hSub : ∀ r, RK r → KeepSys r) (hK14 : RK 14#5) (hDoneDst : pcAt pcLoop + offDone = pcAt pcDone)
    (hStep : ReadStepSpec target done pcLoop Inv RK)
    (hInvRetry : ∀ s sL got, Inv s got → sL.cpu.mem = s.cpu.mem → RegEq KeepSys s sL → Inv sL got)
    (hCbz : ∀ s got, Inv s got → baseCpuProgram.fetchMem s.cpu.mem (pcAt pcLoop) = some (.cbz .W64 false .x10 offDone))
    (n : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {dst : BitVec 64} {got rem : Nat} {chunk rest : List (BitVec 8)} {d0 : AsmCore.FdEntry},
      s.dev.eintrBudget + rem ≤ n → dst.toNat + rem ≤ USER_VA_LIMIT → chunk.length = rem →
      s.cpu.status = .Running → s.cpu.pc = pcAt pcLoop → Inv s got →
      s.cpu.readReg64 .x9 = dst → s.cpu.readReg64 .x10 = BitVec.ofNat 64 rem → s.cpu.readReg64 (.gpr 14#5) = -EINTR →
      s.cpu.mem.canWrite dst rem = true → s.cpu.os.fs.fds 0#64 = some d0 → d0.kind = .stdio → d0.accMode.canRead = true →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = chunk ++ rest →
      (∀ s', s'.cpu.status = .Running → s'.cpu.pc = pcAt pcDone → MemFramePreserved s.cpu.mem s'.cpu.mem →
        s'.cpu.mem.readBytes dst rem = chunk → (∀ a, (∀ j < rem, a ≠ dst + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os.fs.stdin.drop s'.cpu.os.fs.stdinPos = rest → s'.cpu.os.fs.stdinQueue = s.cpu.os.fs.stdinQueue →
        s'.cpu.os.fs.stdioClosed = s.cpu.os.fs.stdioClosed →
        (∃ d0', s'.cpu.os.fs.fds 0#64 = some d0' ∧ d0'.kind = .stdio ∧ d0'.accMode.canRead = true) →
        (∀ fd : BitVec 64, fd ≠ 0#64 → s'.cpu.os.fs.fds fd = s.cpu.os.fs.fds fd) → s'.dev.ane = s.dev.ane →
        (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
        RegEq RK s s' → VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s tr dst got rem chunk rest d0 hmeas hva hclen hrun hpc hinv hx9 hx10 hx14 hcw hfd0 hdk0 hdr0 hdrop hcont
    cases rem with
    | zero =>
      have hcnil : chunk = [] := List.eq_nil_of_length_eq_zero hclen; subst hcnil
      refine step_cbz_true pcLoop pcDone .x10 offDone hrun hpc (hCbz s got hinv) (by simpa using hx10) ?_ hDoneDst
      exact hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _) rfl (fun _ _ => rfl) (by simpa using hdrop)
        rfl rfl ⟨d0, hfd0, hdk0, hdr0⟩ (fun _ _ => rfl) rfl ⟨[], by simp, rfl, rfl⟩ (fun _ _ => rfl)
    | succ rem' =>
      have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
      have hne : (chunk ++ rest).isEmpty = false := by cases hc : chunk with | nil => simp [hc] at hclen | cons _ _ => rfl
      refine hStep s tr dst got (rem' + 1) (chunk ++ rest) d0 (Nat.succ_pos _) hva hne hrun hpc hinv hx9 hx10 hx14 hcw hfd0 hdk0 hdr0 hdrop ?_ ?_
      · intro sL hbud hdev hLrun hLpc hLmem hLos hLreg
        refine ih (sL.dev.eintrBudget + (rem' + 1)) (by rw [hdev]; simp [VaneDeviceState.consumeEintr]; omega)
          (Nat.le_refl _) hva hclen hLrun hLpc (hInvRetry s sL got hinv hLmem hLreg)
          (by rw [hLreg 9#5 (by decide), hx9]) (by rw [hLreg 10#5 (by decide), hx10]) (by rw [hLreg 14#5 (by decide), hx14])
          (hLmem ▸ hcw) (hLos ▸ hfd0) hdk0 hdr0 (hLos ▸ hdrop) ?_
        intro s' hrun' hpc' hf' hrb' hout' hdrop' hq' hcl' hfd0' hfdn' hane' ⟨ev, htr', ho', he'⟩ hreg'
        exact hcont s' hrun' hpc' (hLmem ▸ hf') hrb' (fun a ha => (hout' a ha).trans (by rw [hLmem]))
          hdrop' (hq'.trans (by rw [hLos])) (hcl'.trans (by rw [hLos])) hfd0'
          (fun fd hfd => (hfdn' fd hfd).trans (by rw [hLos])) (hane'.trans (by rw [hdev]; rfl))
          ⟨ev, by rw [htr', hLos], ho', he'⟩ (fun r hr => (hreg' r hr).trans (hLreg r (hSub r hr)))
      · intro k sNext hk1 hkle _ hNrun hNpc hNinv hNmem hNos hNdev hNx9 hNx10 hNreg hfStep
        have htkEq : (chunk ++ rest).take k = chunk.take k := List.take_append_of_le_length (by omega)
        have htkLen : (chunk.take k).length = k := List.length_take_of_le (by omega)
        rw [htkEq] at hNmem hNos
        have hNext_va : (dst + BitVec.ofNat 64 k).toNat + (rem' + 1 - k) ≤ USER_VA_LIMIT := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hcwRest : sNext.cpu.mem.canWrite (dst + BitVec.ofNat 64 k) (rem' + 1 - k) = true :=
          hfStep.canWrite (canWrite_split_add (a := k) (b := rem' + 1 - k) (by simpa [Nat.add_sub_cancel' hkle] using hcw)).2
        have hNext_drop : sNext.cpu.os.fs.stdin.drop sNext.cpu.os.fs.stdinPos = chunk.drop k ++ rest := by
          rw [hNos]; dsimp only [LinuxOsState.appendTrace, LinuxOsState.setFs, FsState.setFd]
          rw [← List.drop_drop, hdrop, List.drop_append_of_le_length (by omega)]
        have hOutErr := traceBytes_ofStdinBytes_core (chunk.take k)
        refine ih (sNext.dev.eintrBudget + (rem' + 1 - k)) (by rw [hNdev]; omega)
          (d0 := { d0 with offset := s.cpu.os.fs.stdinPos + k })
          (Nat.le_refl _) hNext_va (by simp [hclen]) hNrun hNpc hNinv hNx9 hNx10
          (by rw [hNreg 14#5 hK14, hx14]) hcwRest (by rw [hNos]; simp [LinuxOsState.appendTrace, LinuxOsState.setFs, FsState.setFd])
          hdk0 hdr0 hNext_drop ?_
        intro s' hrun' hpc' hf' hrb' hout' hdrop' hq' hcl' hfd0' hfdn' hane' ⟨ev, htr', ho', he'⟩ hreg'
        have hrbFull : s'.cpu.mem.readBytes dst (rem' + 1) = chunk := by
          have hsp : rem' + 1 = k + (rem' + 1 - k) := by omega
          rw [hsp, readBytes_append_split_core, hrb']
          have hfirst : s'.cpu.mem.readBytes dst k = chunk.take k := by
            have hrb0 : sNext.cpu.mem.readBytes dst k = chunk.take k := by
              rw [hNmem]; simpa [htkLen] using writeBytes_readBytes_eq_core s.cpu.mem dst (chunk.take k) (by omega)
            rw [← hrb0]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
            intro i hi1 _; have hi : i < k := by rw [readBytes_len] at hi1; exact hi1
            rw [readBytes_getElem _ _ _ i hi, readBytes_getElem _ _ _ i hi]
            exact hout' _ fun j hj heq => by rw [bv64_add_ofNat_eq] at heq; exact bv64_add_ne_of_lt (by omega) (by omega) (by omega) heq
          rw [hfirst, List.take_append_drop]
        refine hcont s' hrun' hpc' (hfStep.trans hf') hrbFull ?_ hdrop'
          (hq'.trans (by rw [hNos]; rfl)) (hcl'.trans (by rw [hNos]; rfl)) hfd0'
          (fun fd hfd => (hfdn' fd hfd).trans (by rw [hNos]; simp [LinuxOsState.appendTrace, LinuxOsState.setFs, FsState.setFd, hfd]))
          (hane'.trans (by rw [hNdev]))
          ⟨TraceEvent.ofStdinBytes (chunk.take k) ++ ev, by rw [htr', hNos]; simp [LinuxOsState.appendTrace, LinuxOsState.setFs, List.append_assoc],
            by rw [stdoutBytesOfTrace_append_core, hOutErr.1, ho']; rfl, by rw [stderrBytesOfTrace_append_core, hOutErr.2, he']; rfl⟩
          (fun r hr => (hreg' r hr).trans (hNreg r hr))
        intro a ha
        rw [hout' a (fun j hj heq => by rw [bv64_add_ofNat_eq] at heq; exact ha (k + j) (by omega) heq), hNmem]
        exact writeBytes_read8_disjoint s.cpu.mem _ fun j hj heq => ha j (by rw [htkLen] at hj; omega) heq

private theorem pipe_read_trunc_ind {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcLoop pcStop : Nat} {Inv Post : VaneState → Nat → Prop} {RK : BitVec 5 → Prop}
    (hSub : ∀ r, RK r → KeepSys r) (hK14 : RK 14#5)
    (hEof : ∀ (s : VaneState) (tr : List VaneEffect) (dst : BitVec 64) (got rem : Nat) (d0 : AsmCore.FdEntry),
      0 < rem → dst.toNat + rem ≤ USER_VA_LIMIT → s.cpu.status = .Running → s.cpu.pc = pcAt pcLoop → Inv s got →
      s.cpu.readReg64 .x9 = dst → s.cpu.readReg64 .x10 = BitVec.ofNat 64 rem → s.cpu.readReg64 (.gpr 14#5) = -EINTR →
      s.cpu.os.fs.fds 0#64 = some d0 → d0.kind = .stdio → d0.accMode.canRead = true →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = [] → s.cpu.os.fs.stdinQueue = [] →
      (∀ s', s'.cpu.status = .Running → s'.cpu.pc = pcAt pcStop → Post s' got →
        s'.cpu.mem = s.cpu.mem → s'.cpu.os = s.cpu.os → s'.dev.ane = s.dev.ane → RegEq RK s s' →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr)
    (hStep : ReadStepSpec target done pcLoop Inv RK)
    (hInvRetry : ∀ s sL got, Inv s got → sL.cpu.mem = s.cpu.mem → RegEq KeepSys s sL → Inv sL got)
    (n : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {dst : BitVec 64} {got rem : Nat} {avail : List (BitVec 8)} {d0 : AsmCore.FdEntry},
      s.dev.eintrBudget + avail.length ≤ n → avail.length < rem → dst.toNat + rem ≤ USER_VA_LIMIT →
      s.cpu.status = .Running → s.cpu.pc = pcAt pcLoop → Inv s got →
      s.cpu.readReg64 .x9 = dst → s.cpu.readReg64 .x10 = BitVec.ofNat 64 rem → s.cpu.readReg64 (.gpr 14#5) = -EINTR →
      s.cpu.mem.canWrite dst rem = true → s.cpu.os.fs.fds 0#64 = some d0 → d0.kind = .stdio → d0.accMode.canRead = true →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = avail → s.cpu.os.fs.stdinQueue = [] →
      (∀ s', s'.cpu.status = .Running → s'.cpu.pc = pcAt pcStop → Post s' (got + avail.length) →
        MemFramePreserved s.cpu.mem s'.cpu.mem → (∀ a, (∀ j < rem, a ≠ dst + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os.fs.stdinQueue = [] → s'.cpu.os.fs.stdioClosed = s.cpu.os.fs.stdioClosed →
        (∃ d0', s'.cpu.os.fs.fds 0#64 = some d0' ∧ d0'.kind = .stdio ∧ d0'.accMode.canRead = true) →
        (∀ fd : BitVec 64, fd ≠ 0#64 → s'.cpu.os.fs.fds fd = s.cpu.os.fs.fds fd) → s'.dev.ane = s.dev.ane →
        (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
        RegEq RK s s' → VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s tr dst got rem avail d0 hmeas havLt hva hrun hpc hinv hx9 hx10 hx14 hcw hfd0 hdk0 hdr0 hdrop hqueue hcont
    cases hav : avail with
    | nil =>
      rw [hav] at hdrop havLt
      refine hEof s tr dst got rem d0 (by simpa using havLt) hva hrun hpc hinv hx9 hx10 hx14 hfd0 hdk0 hdr0 hdrop hqueue ?_
      intro s' hrun' hpc' hpost' hmem' hos' hane' hreg'
      exact hcont s' hrun' hpc' (by simpa [hav] using hpost') (hmem' ▸ MemFramePreserved.refl _) (fun _ _ => by rw [hmem'])
        (by rw [hos']; exact hqueue) (by rw [hos']) ⟨d0, by rw [hos']; exact hfd0, hdk0, hdr0⟩
        (fun _ _ => by rw [hos']) hane' ⟨[], by rw [hos']; simp, rfl, rfl⟩ hreg'
    | cons b bs =>
      have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
      refine hStep s tr dst got rem avail d0 (by omega) hva (by rw [hav]; rfl) hrun hpc hinv hx9 hx10 hx14 hcw hfd0 hdk0 hdr0 hdrop ?_ ?_
      · intro sL hbud hdev hLrun hLpc hLmem hLos hLreg
        refine ih (sL.dev.eintrBudget + avail.length) (by rw [hdev]; simp [VaneDeviceState.consumeEintr]; omega)
          (Nat.le_refl _) havLt hva hLrun hLpc (hInvRetry s sL got hinv hLmem hLreg)
          (by rw [hLreg 9#5 (by decide), hx9]) (by rw [hLreg 10#5 (by decide), hx10]) (by rw [hLreg 14#5 (by decide), hx14])
          (hLmem ▸ hcw) (hLos ▸ hfd0) hdk0 hdr0 (hLos ▸ hdrop) (hLos ▸ hqueue) ?_
        intro s' hrun' hpc' hpost' hf' hout' hq' hcl' hfd0' hfdn' hane' ⟨ev, htr', ho', he'⟩ hreg'
        exact hcont s' hrun' hpc' hpost' (hLmem ▸ hf') (fun a ha => (hout' a ha).trans (by rw [hLmem]))
          hq' (hcl'.trans (by rw [hLos])) hfd0' (fun fd hfd => (hfdn' fd hfd).trans (by rw [hLos]))
          (hane'.trans (by rw [hdev]; rfl)) ⟨ev, by rw [htr', hLos], ho', he'⟩ (fun r hr => (hreg' r hr).trans (hLreg r (hSub r hr)))
      · intro k sNext hk1 hkle hkleAv hNrun hNpc hNinv hNmem hNos hNdev hNx9 hNx10 hNreg hfStep
        have htkLen : (avail.take k).length = k := List.length_take_of_le hkleAv
        have hNext_va : (dst + BitVec.ofNat 64 k).toNat + (rem - k) ≤ USER_VA_LIMIT := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hcwRest : sNext.cpu.mem.canWrite (dst + BitVec.ofNat 64 k) (rem - k) = true :=
          hfStep.canWrite (canWrite_split_add (a := k) (b := rem - k) (by simpa [Nat.add_sub_cancel' hkle] using hcw)).2
        have hNext_drop : sNext.cpu.os.fs.stdin.drop sNext.cpu.os.fs.stdinPos = avail.drop k := by
          rw [hNos]; dsimp only [LinuxOsState.appendTrace, LinuxOsState.setFs, FsState.setFd]; rw [← List.drop_drop, hdrop]
        have hOutErr := traceBytes_ofStdinBytes_core (avail.take k)
        refine ih (sNext.dev.eintrBudget + (avail.drop k).length) (by rw [hNdev, List.length_drop]; omega)
          (d0 := { d0 with offset := s.cpu.os.fs.stdinPos + k })
          (Nat.le_refl _) (by rw [List.length_drop]; omega) hNext_va hNrun hNpc hNinv hNx9 hNx10
          (by rw [hNreg 14#5 hK14, hx14]) hcwRest (by rw [hNos]; simp [LinuxOsState.appendTrace, LinuxOsState.setFs, FsState.setFd])
          hdk0 hdr0 hNext_drop (by rw [hNos]; exact hqueue) ?_
        intro s' hrun' hpc' hpost' hf' hout' hq' hcl' hfd0' hfdn' hane' ⟨ev, htr', ho', he'⟩ hreg'
        have hGotEq : got + k + (avail.drop k).length = got + avail.length := by rw [List.length_drop]; omega
        refine hcont s' hrun' hpc' (by rw [← hGotEq]; exact hpost') (hfStep.trans hf') ?_ hq' (hcl'.trans (by rw [hNos]; rfl)) hfd0'
          (fun fd hfd => (hfdn' fd hfd).trans (by rw [hNos]; simp [LinuxOsState.appendTrace, LinuxOsState.setFs, FsState.setFd, hfd]))
          (hane'.trans (by rw [hNdev]))
          ⟨TraceEvent.ofStdinBytes (avail.take k) ++ ev, by rw [htr', hNos]; simp [LinuxOsState.appendTrace, LinuxOsState.setFs, List.append_assoc],
            by rw [stdoutBytesOfTrace_append_core, hOutErr.1, ho']; rfl, by rw [stderrBytesOfTrace_append_core, hOutErr.2, he']; rfl⟩
          (fun r hr => (hreg' r hr).trans (hNreg r hr))
        intro a ha
        rw [hout' a (fun j hj heq => by rw [bv64_add_ofNat_eq] at heq; exact ha (k + j) (by omega) heq), hNmem]
        exact writeBytes_read8_disjoint s.cpu.mem _ fun j hj heq => ha j (by rw [htkLen] at hj; omega) heq

-- ============================================================================
-- 1. 15-Instruction `read_exact` Loop (With `x11 = got` Counter)
-- ============================================================================

/-- Instruction fetches for the 15-instruction `read_exact` loop (`pcLoop .. pcLoop + 14`)
    shared by `Server/IoLoops` (`pcLoop = 64`) and `Llm/LeafLoopsIo` (`pcLoop = 546`). -/
structure ReadLoopFetches (m : Arm64.Memory) (pcLoop : Nat) (offDone offErr : BitVec 64) : Prop where
  fCbzDone : baseCpuProgram.fetchMem m (pcAt pcLoop) = some (.cbz .W64 false .x10 offDone)
  fMovFd   : baseCpuProgram.fetchMem m (pcAt (pcLoop + 1)) = some (.moveWide .W64 .MOVZ .x0 0#16 0)
  fMovBuf  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 2)) = some (.logicalShift .W64 .ORR .x1 .xzr .x9 .LSL 0)
  fMovCnt  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 3)) = some (.logicalShift .W64 .ORR .x2 .xzr .x10 .LSL 0)
  fMovNr   : baseCpuProgram.fetchMem m (pcAt (pcLoop + 4)) = some (.moveWide .W64 .MOVZ .x8 63#16 0)
  fSvc     : baseCpuProgram.fetchMem m (pcAt (pcLoop + 5)) = some (.system false 0#16)
  fCmpEin  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 6)) = some (.addSubShift .W64 .SUBS .xzr .x0 (.gpr 14#5) .LSL 0)
  fBeqEin  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 7)) = some (.bCond .EQ 0xffffffffffffffe4#64)
  fCbzEof  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 8)) = some (.cbz .W64 false .x0 0x1c#64)
  fCmpZero : baseCpuProgram.fetchMem m (pcAt (pcLoop + 9)) = some (.addSubImm .W64 .SUBS .xzr .x0 0#12 false)
  fBltErr  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 10)) = some (.bCond .LT offErr)
  fAddPtr  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 11)) = some (.addSubShift .W64 .ADD .x9 .x9 .x0 .LSL 0)
  fAddGot  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 12)) = some (.addSubShift .W64 .ADD .x11 .x11 .x0 .LSL 0)
  fSubRem  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 13)) = some (.addSubShift .W64 .SUB .x10 .x10 .x0 .LSL 0)
  fBack    : baseCpuProgram.fetchMem m (pcAt (pcLoop + 14)) = some (.b 0xffffffffffffffc8#64)

private theorem read15_step_avail {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcLoop : Nat} {offDone offErr : BitVec 64} :
    ReadStepSpec target done pcLoop
      (fun st g => (∀ m', MemFramePreserved st.cpu.mem m' → ReadLoopFetches m' pcLoop offDone offErr) ∧ st.cpu.readReg64 .x11 = BitVec.ofNat 64 g)
      Keep15 := by
  intro s tr dst got rem avail d0 hremPos hva hAvailNe hrun hpc hInv hx9 hx10 hx14 hcw hfd0 hdk0 hdr0 hdrop hRetry hStep
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hf0 := hInv.1 s.cpu.mem (MemFramePreserved.refl _)
  have hBackDst : pcAt (pcLoop + 14) + 0xffffffffffffffc8#64 = pcAt pcLoop := pcAt_sub_const pcLoop 14 0xffffffffffffffc8#64 (by decide)
  refine pipe_read_avail_prefix hremPos hva hAvailNe hrun hpc hf0.fCbzDone hf0.fMovFd hf0.fMovBuf hf0.fMovCnt hf0.fMovNr hf0.fSvc
    (fun m' hf => (hInv.1 m' hf).fCmpEin) (fun m' hf => (hInv.1 m' hf).fBeqEin) hx9 hx10 hx14 hcw hfd0 hdk0 hdr0 hdrop hRetry ?_
  intro k sR hk1 hkle hkleAv hR_run hR_pc hR_mem hfStep hR_os hR_dev hR_x0 hR_reg
  have hfR := hInv.1 sR.cpu.mem hfStep
  have hkNe0 : BitVec.ofNat 64 k ≠ 0#64 := bss_addr_ne_of_disjoint (a := k) (b := 0) (by omega) (by omega) (by decide)
  refine step_cbz_false (pcLoop + 8) .x0 0x1c#64 hR_run hR_pc hfR.fCbzEof (by rw [hR_x0]; exact hkNe0) ?_
  refine step_cmpImm (pcLoop + 9) .x0 0#12 false (by simp [hR_run]) rfl hfR.fCmpZero ?_
  refine step_bCond_false (pcLoop + 10) .LT offErr (by simp [hR_run]) rfl (by simp only [setPC_mem, setPState_mem]; exact hfR.fBltErr)
    (by simp only [setPC_readReg64, hR_x0]; dsimp only [CpuState.setPC, CpuState.setPState]
        exact condHolds_lt_of_lt_2_63 (v := BitVec.ofNat 64 k) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)) ?_
  refine step_addRegLsl (pcLoop + 11) .x9 .x9 .x0 0 (dst + BitVec.ofNat 64 k) (by simp [hR_run]) rfl (by simp only [setPC_mem, setPState_mem]; exact hfR.fAddPtr)
    (by simp only [setPC_readReg64, setPState_readReg64, hR_x0, hR_reg 9#5 (by decide), hx9]; simp) ?_
  refine step_addRegLsl (pcLoop + 12) .x11 .x11 .x0 0 (BitVec.ofNat 64 (got + k)) (by simp [hR_run]) rfl (by simp only [setPC_mem, setPState_mem, writeReg64_mem]; exact hfR.fAddGot)
    (by simp only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr, hR_x0, hR_reg 11#5 (by decide), hInv.2]; simp [bv64_add_ofNat]) ?_
  refine step_subReg (pcLoop + 13) .x10 .x10 .x0 (BitVec.ofNat 64 (rem - k)) (by simp [hR_run]) rfl (by simp only [setPC_mem, setPState_mem, writeReg64_mem]; exact hfR.fSubRem)
    (by simp only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr, hR_x0, hR_reg 10#5 (by decide), hx10]; simp [bv64_sub_ofNat hkle (by omega)]) ?_
  refine step_b (pcLoop + 14) pcLoop 0xffffffffffffffc8#64 (by simp [hR_run]) rfl (by simp only [setPC_mem, setPState_mem, writeReg64_mem]; exact hfR.fBack) ?_ hBackDst
  apply with_state; intro sNext hsNext
  have hNmem : sNext.cpu.mem = s.cpu.mem.writeBytes dst (avail.take k) := by rw [hsNext]; simpa using hR_mem
  have hNf : MemFramePreserved s.cpu.mem sNext.cpu.mem := by rw [hsNext]; simpa using hfStep
  refine hStep k sNext hk1 hkle hkleAv (by rw [hsNext]; simp [hR_run]) (by rw [hsNext]; rfl)
    ⟨fun m' hf => hInv.1 m' (hNf.trans hf), by rw [hsNext]; simp [readReg64_writeReg64_gpr]⟩
    hNmem (by rw [hsNext]; simp only [setPC_os, writeReg64_os, setPState_os]; exact hR_os)
    (by rw [hsNext, hR_dev]) (by rw [hsNext]; simp [readReg64_writeReg64_gpr]) (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
    (fun r ⟨⟨hrSys, h9, h10⟩, h11⟩ => by
      rw [hsNext]; by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9, beq_false_of_ne h10, beq_false_of_ne h11, hR_reg r hrSys]) hNf

/-- Full read of `rem` bytes from `pcLoop` to `pcDone` under arbitrary partial reads and
    finite demonic `-EINTR`. -/
theorem pipe_read_loop_full {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcLoop pcDone : Nat} {offDone offErr : BitVec 64}
    (hDoneDst : pcAt pcLoop + offDone = pcAt pcDone)
    (n : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {dst : BitVec 64} {got rem : Nat}
      {chunk rest : List (BitVec 8)} {d0 : AsmCore.FdEntry},
      s.dev.eintrBudget + rem ≤ n → dst.toNat + rem ≤ USER_VA_LIMIT → chunk.length = rem →
      s.cpu.status = .Running → s.cpu.pc = pcAt pcLoop →
      (∀ m', MemFramePreserved s.cpu.mem m' → ReadLoopFetches m' pcLoop offDone offErr) →
      s.cpu.readReg64 .x9 = dst → s.cpu.readReg64 .x10 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 .x11 = BitVec.ofNat 64 got → s.cpu.readReg64 (.gpr 14#5) = -EINTR →
      s.cpu.mem.canWrite dst rem = true →
      s.cpu.os.fs.fds 0#64 = some d0 → d0.kind = .stdio → d0.accMode.canRead = true →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = chunk ++ rest →
      (∀ s',
        s'.cpu.status = .Running → s'.cpu.pc = pcAt pcDone →
        MemFramePreserved s.cpu.mem s'.cpu.mem → s'.cpu.mem.readBytes dst rem = chunk →
        (∀ a, (∀ j < rem, a ≠ dst + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os.fs.stdin.drop s'.cpu.os.fs.stdinPos = rest →
        s'.cpu.os.fs.stdinQueue = s.cpu.os.fs.stdinQueue →
        s'.cpu.os.fs.stdioClosed = s.cpu.os.fs.stdioClosed →
        (∃ d0', s'.cpu.os.fs.fds 0#64 = some d0' ∧ d0'.kind = .stdio ∧ d0'.accMode.canRead = true) →
        (∀ fd : BitVec 64, fd ≠ 0#64 → s'.cpu.os.fs.fds fd = s.cpu.os.fs.fds fd) →
        s'.dev.ane = s.dev.ane →
        (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  intro s tr dst got rem chunk rest d0 hmeas hva hclen hrun hpc hFetch hx9 hx10 hx11 hx14 hcw hfd0 hdk0 hdr0 hdrop hcont
  refine pipe_read_full_ind (RK := Keep15) (fun _ h => h.1.1) (by decide) hDoneDst read15_step_avail
    (fun _ _ _ h hmem hreg => ⟨fun m' hf => h.1 m' (hmem ▸ hf), by rw [hreg 11#5 (by decide), h.2]⟩)
    (fun st _ h => (h.1 st.cpu.mem (MemFramePreserved.refl _)).fCbzDone)
    n hmeas hva hclen hrun hpc ⟨hFetch, hx11⟩ hx9 hx10 hx14 hcw hfd0 hdk0 hdr0 hdrop ?_
  intro s' hrun' hpc' hf' hrb' hout' hdrop' hq' hcl' hfd0' hfdn' hane' htr' hreg'
  exact hcont s' hrun' hpc' hf' hrb' hout' hdrop' hq' hcl' hfd0' hfdn' hane' htr' (fun r h0 h1 h2 h8 h9 h10 h11 => hreg' r ⟨⟨⟨h0, h1, h2, h8⟩, h9, h10⟩, h11⟩)

/-- Immediate EOF at `pcLoop` when `stdin` is empty (`stdinQueue = []`): retries `-EINTR` and
    arrives at `pcAt (pcLoop + 15)` preserving `mem`, `os`, `dev.ane`, and regs outside `{x0,x1,x2,x8}`. -/
theorem pipe_read_loop_eof {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcLoop : Nat} {offDone offErr : BitVec 64}
    (budget : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {dst : BitVec 64} {rem : Nat} {d0 : AsmCore.FdEntry},
      s.dev.eintrBudget ≤ budget → 0 < rem → dst.toNat + rem ≤ USER_VA_LIMIT →
      s.cpu.status = .Running → s.cpu.pc = pcAt pcLoop →
      ReadLoopFetches s.cpu.mem pcLoop offDone offErr →
      s.cpu.readReg64 .x9 = dst → s.cpu.readReg64 .x10 = BitVec.ofNat 64 rem → s.cpu.readReg64 (.gpr 14#5) = -EINTR →
      s.cpu.os.fs.fds 0#64 = some d0 → d0.kind = .stdio → d0.accMode.canRead = true →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = [] → s.cpu.os.fs.stdinQueue = [] →
      (∀ s', s'.cpu.status = .Running → s'.cpu.pc = pcAt (pcLoop + 15) →
        s'.cpu.mem = s.cpu.mem → s'.cpu.os = s.cpu.os → s'.dev.ane = s.dev.ane →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  intro s tr dst rem d0 hbud hremPos hva hrun hpc hf hx9 hx10 hx14 hfd0 hdk0 hdr0 hdrop hqueue hcont
  have hEofDst : pcAt (pcLoop + 8) + 0x1c#64 = pcAt (pcLoop + 15) := by have := pcAt_add_const (pcLoop + 8) 7; simpa [Nat.add_assoc] using this
  refine pipe_read_eof_gen budget hbud hremPos hva hrun hpc hf.fCbzDone hf.fMovFd hf.fMovBuf hf.fMovCnt hf.fMovNr hf.fSvc hf.fCmpEin hf.fBeqEin hx9 hx10 hx14 hfd0 hdk0 hdr0 hdrop hqueue ?_
  intro sR hRrun hRpc hRmem hRos hRane hRx0 hRreg
  refine step_cbz_true (pcLoop + 8) (pcLoop + 15) .x0 0x1c#64 hRrun hRpc (hRmem ▸ hf.fCbzEof) hRx0 ?_ hEofDst
  exact hcont _ (by simp [hRrun]) rfl (by simp [hRmem]) hRos hRane (fun r h0 h1 h2 h8 => hRreg r ⟨h0, h1, h2, h8⟩)

/-- Truncated read at `pcLoop` when `avail.length < rem` (`stdinQueue = []`): drains `avail` and
    reaches `pcAt (pcLoop + 15)` with `x11 = BitVec.ofNat 64 (got + avail.length)`. -/
theorem pipe_read_loop_trunc {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcLoop : Nat} {offDone offErr : BitVec 64}
    (n : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {dst : BitVec 64} {got rem : Nat}
      {avail : List (BitVec 8)} {d0 : AsmCore.FdEntry},
      s.dev.eintrBudget + avail.length ≤ n → avail.length < rem → dst.toNat + rem ≤ USER_VA_LIMIT →
      s.cpu.status = .Running → s.cpu.pc = pcAt pcLoop →
      (∀ m', MemFramePreserved s.cpu.mem m' → ReadLoopFetches m' pcLoop offDone offErr) →
      s.cpu.readReg64 .x9 = dst → s.cpu.readReg64 .x10 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 .x11 = BitVec.ofNat 64 got → s.cpu.readReg64 (.gpr 14#5) = -EINTR →
      s.cpu.mem.canWrite dst rem = true → s.cpu.os.fs.fds 0#64 = some d0 → d0.kind = .stdio → d0.accMode.canRead = true →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = avail → s.cpu.os.fs.stdinQueue = [] →
      (∀ s', s'.cpu.status = .Running → s'.cpu.pc = pcAt (pcLoop + 15) →
        s'.cpu.readReg64 .x11 = BitVec.ofNat 64 (got + avail.length) → MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ a, (∀ j < rem, a ≠ dst + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os.fs.stdinQueue = [] → s'.cpu.os.fs.stdioClosed = s.cpu.os.fs.stdioClosed →
        (∃ d0', s'.cpu.os.fs.fds 0#64 = some d0' ∧ d0'.kind = .stdio ∧ d0'.accMode.canRead = true) →
        (∀ fd : BitVec 64, fd ≠ 0#64 → s'.cpu.os.fs.fds fd = s.cpu.os.fs.fds fd) → s'.dev.ane = s.dev.ane →
        (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  intro s tr dst got rem avail d0 hmeas havLt hva hrun hpc hFetch hx9 hx10 hx11 hx14 hcw hfd0 hdk0 hdr0 hdrop hqueue hcont
  refine pipe_read_trunc_ind (pcStop := pcLoop + 15) (Post := fun st g => st.cpu.readReg64 .x11 = BitVec.ofNat 64 g)
    (RK := Keep15) (fun _ h => h.1.1) (by decide)
    (fun st tr dst g rem d0 hpos hva hrun hpc hI hx9 hx10 hx14 hfd0 hdk0 hdr0 hdrop hq hc =>
      pipe_read_loop_eof st.dev.eintrBudget (Nat.le_refl _) hpos hva hrun hpc (hI.1 st.cpu.mem (MemFramePreserved.refl _))
        hx9 hx10 hx14 hfd0 hdk0 hdr0 hdrop hq
        (fun s' hr hp hm ho ha hrg => hc s' hr hp (by rw [hrg 11#5 (by decide) (by decide) (by decide) (by decide), hI.2])
          hm ho ha (fun r h => hrg r h.1.1.1 h.1.1.2.1 h.1.1.2.2.1 h.1.1.2.2.2)))
    read15_step_avail
    (fun _ _ _ h hmem hreg => ⟨fun m' hf => h.1 m' (hmem ▸ hf), by rw [hreg 11#5 (by decide), h.2]⟩)
    n hmeas havLt hva hrun hpc ⟨hFetch, hx11⟩ hx9 hx10 hx14 hcw hfd0 hdk0 hdr0 hdrop hqueue ?_
  intro s' hrun' hpc' hx11' hf' hout' hq' hcl' hfd0' hfdn' hane' htr' hreg'
  exact hcont s' hrun' hpc' hx11' hf' hout' hq' hcl' hfd0' hfdn' hane' htr' (fun r h0 h1 h2 h8 h9 h10 h11 => hreg' r ⟨⟨⟨h0, h1, h2, h8⟩, h9, h10⟩, h11⟩)

-- ============================================================================
-- 2. 13-Instruction Payload `read_exact` Loop (No `x11` Counter)
-- ============================================================================

/-- Instruction fetches for the 13-instruction payload `read_exact` loop (`pcLoop .. pcLoop + 12`,
    used by `Server/IoLoops.read_payload_loop_*` at `pcLoop = 87`). -/
structure ReadNoGotLoopFetches (m : Arm64.Memory) (pcLoop : Nat) (offDone offErr : BitVec 64) : Prop where
  fCbzDone : baseCpuProgram.fetchMem m (pcAt pcLoop) = some (.cbz .W64 false .x10 offDone)
  fMovFd   : baseCpuProgram.fetchMem m (pcAt (pcLoop + 1)) = some (.moveWide .W64 .MOVZ .x0 0#16 0)
  fMovBuf  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 2)) = some (.logicalShift .W64 .ORR .x1 .xzr .x9 .LSL 0)
  fMovCnt  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 3)) = some (.logicalShift .W64 .ORR .x2 .xzr .x10 .LSL 0)
  fMovNr   : baseCpuProgram.fetchMem m (pcAt (pcLoop + 4)) = some (.moveWide .W64 .MOVZ .x8 63#16 0)
  fSvc     : baseCpuProgram.fetchMem m (pcAt (pcLoop + 5)) = some (.system false 0#16)
  fCmpEin  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 6)) = some (.addSubShift .W64 .SUBS .xzr .x0 (.gpr 14#5) .LSL 0)
  fBeqEin  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 7)) = some (.bCond .EQ 0xffffffffffffffe4#64)
  fCmpZero : baseCpuProgram.fetchMem m (pcAt (pcLoop + 8)) = some (.addSubImm .W64 .SUBS .xzr .x0 0#12 false)
  fBleErr  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 9)) = some (.bCond .LE offErr)
  fAddPtr  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 10)) = some (.addSubShift .W64 .ADD .x9 .x9 .x0 .LSL 0)
  fSubRem  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 11)) = some (.addSubShift .W64 .SUB .x10 .x10 .x0 .LSL 0)
  fBack    : baseCpuProgram.fetchMem m (pcAt (pcLoop + 12)) = some (.b 0xffffffffffffffd0#64)

private theorem read13_step_avail {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcLoop : Nat} {offDone offErr : BitVec 64} :
    ReadStepSpec target done pcLoop
      (fun st _ => ∀ m', MemFramePreserved st.cpu.mem m' → ReadNoGotLoopFetches m' pcLoop offDone offErr)
      Keep13 := by
  intro s tr dst _ rem avail d0 hremPos hva hAvailNe hrun hpc hFetch hx9 hx10 hx14 hcw hfd0 hdk0 hdr0 hdrop hRetry hStep
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hf0 := hFetch s.cpu.mem (MemFramePreserved.refl _)
  have hBackDst : pcAt (pcLoop + 12) + 0xffffffffffffffd0#64 = pcAt pcLoop := pcAt_sub_const pcLoop 12 0xffffffffffffffd0#64 (by decide)
  refine pipe_read_avail_prefix hremPos hva hAvailNe hrun hpc hf0.fCbzDone hf0.fMovFd hf0.fMovBuf hf0.fMovCnt hf0.fMovNr hf0.fSvc
    (fun m' hf => (hFetch m' hf).fCmpEin) (fun m' hf => (hFetch m' hf).fBeqEin) hx9 hx10 hx14 hcw hfd0 hdk0 hdr0 hdrop hRetry ?_
  intro k sR hk1 hkle hkleAv hR_run hR_pc hR_mem hfStep hR_os hR_dev hR_x0 hR_reg
  have hfR := hFetch sR.cpu.mem hfStep
  refine step_cmpImm (pcLoop + 8) .x0 0#12 false hR_run hR_pc hfR.fCmpZero ?_
  refine step_bCond_false (pcLoop + 9) .LE offErr (by simp [hR_run]) rfl (by simp only [setPC_mem, setPState_mem]; exact hfR.fBleErr)
    (by simp only [hR_x0]; dsimp only [CpuState.setPC, CpuState.setPState]
        exact condHolds_le_zero_of_pos (v := BitVec.ofNat 64 k)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)) ?_
  refine step_addRegLsl (pcLoop + 10) .x9 .x9 .x0 0 (dst + BitVec.ofNat 64 k) (by simp [hR_run]) rfl (by simp only [setPC_mem, setPState_mem]; exact hfR.fAddPtr)
    (by simp only [setPC_readReg64, setPState_readReg64, hR_x0, hR_reg 9#5 (by decide), hx9]; simp) ?_
  refine step_subReg (pcLoop + 11) .x10 .x10 .x0 (BitVec.ofNat 64 (rem - k)) (by simp [hR_run]) rfl (by simp only [setPC_mem, setPState_mem, writeReg64_mem]; exact hfR.fSubRem)
    (by simp only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr, hR_x0, hR_reg 10#5 (by decide), hx10]; simp [bv64_sub_ofNat hkle (by omega)]) ?_
  refine step_b (pcLoop + 12) pcLoop 0xffffffffffffffd0#64 (by simp [hR_run]) rfl (by simp only [setPC_mem, setPState_mem, writeReg64_mem]; exact hfR.fBack) ?_ hBackDst
  apply with_state; intro sNext hsNext
  have hNmem : sNext.cpu.mem = s.cpu.mem.writeBytes dst (avail.take k) := by rw [hsNext]; simpa using hR_mem
  have hNf : MemFramePreserved s.cpu.mem sNext.cpu.mem := by rw [hsNext]; simpa using hfStep
  refine hStep k sNext hk1 hkle hkleAv (by rw [hsNext]; simp [hR_run]) (by rw [hsNext]; rfl) (fun m' hf => hFetch m' (hNf.trans hf))
    hNmem (by rw [hsNext]; simp only [setPC_os, writeReg64_os, setPState_os]; exact hR_os) (by rw [hsNext, hR_dev])
    (by rw [hsNext]; simp [readReg64_writeReg64_gpr]) (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
    (fun r ⟨hrSys, h9, h10⟩ => by
      rw [hsNext]; by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9, beq_false_of_ne h10, hR_reg r hrSys]) hNf

/-- Full read of `rem` bytes in the 13-instruction payload loop (`pcLoop → pcDone`). -/
theorem pipe_read_nogot_loop_full {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcLoop pcDone : Nat} {offDone offErr : BitVec 64}
    (hDoneDst : pcAt pcLoop + offDone = pcAt pcDone)
    (n : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {dst : BitVec 64} {rem : Nat} {chunk rest : List (BitVec 8)} {d0 : AsmCore.FdEntry},
      s.dev.eintrBudget + rem ≤ n → dst.toNat + rem ≤ USER_VA_LIMIT → chunk.length = rem →
      s.cpu.status = .Running → s.cpu.pc = pcAt pcLoop →
      (∀ m', MemFramePreserved s.cpu.mem m' → ReadNoGotLoopFetches m' pcLoop offDone offErr) →
      s.cpu.readReg64 .x9 = dst → s.cpu.readReg64 .x10 = BitVec.ofNat 64 rem → s.cpu.readReg64 (.gpr 14#5) = -EINTR →
      s.cpu.mem.canWrite dst rem = true → s.cpu.os.fs.fds 0#64 = some d0 → d0.kind = .stdio → d0.accMode.canRead = true →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = chunk ++ rest →
      (∀ s', s'.cpu.status = .Running → s'.cpu.pc = pcAt pcDone → MemFramePreserved s.cpu.mem s'.cpu.mem →
        s'.cpu.mem.readBytes dst rem = chunk → (∀ a, (∀ j < rem, a ≠ dst + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os.fs.stdin.drop s'.cpu.os.fs.stdinPos = rest → s'.cpu.os.fs.stdinQueue = s.cpu.os.fs.stdinQueue →
        s'.cpu.os.fs.stdioClosed = s.cpu.os.fs.stdioClosed →
        (∃ d0', s'.cpu.os.fs.fds 0#64 = some d0' ∧ d0'.kind = .stdio ∧ d0'.accMode.canRead = true) →
        (∀ fd : BitVec 64, fd ≠ 0#64 → s'.cpu.os.fs.fds fd = s.cpu.os.fs.fds fd) → s'.dev.ane = s.dev.ane →
        (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 → r ≠ 10#5 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  intro s tr dst rem chunk rest d0 hmeas hva hclen hrun hpc hFetch hx9 hx10 hx14 hcw hfd0 hdk0 hdr0 hdrop hcont
  refine pipe_read_full_ind (got := 0) (RK := Keep13) (fun _ h => h.1) (by decide) hDoneDst read13_step_avail
    (fun _ _ _ h hmem _ m' hf => h m' (hmem ▸ hf)) (fun st _ h => (h st.cpu.mem (MemFramePreserved.refl _)).fCbzDone)
    n hmeas hva hclen hrun hpc hFetch hx9 hx10 hx14 hcw hfd0 hdk0 hdr0 hdrop ?_
  intro s' hrun' hpc' hf' hrb' hout' hdrop' hq' hcl' hfd0' hfdn' hane' htr' hreg'
  exact hcont s' hrun' hpc' hf' hrb' hout' hdrop' hq' hcl' hfd0' hfdn' hane' htr' (fun r h0 h1 h2 h8 h9 h10 => hreg' r ⟨⟨h0, h1, h2, h8⟩, h9, h10⟩)

/-- Truncated read in the 13-instruction payload loop (`pcLoop → pcErr` via `b.le offErr`). -/
theorem pipe_read_nogot_loop_trunc {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcLoop pcErr : Nat} {offDone offErr : BitVec 64}
    (hErrDst : pcAt (pcLoop + 9) + offErr = pcAt pcErr)
    (n : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {dst : BitVec 64} {rem : Nat} {avail : List (BitVec 8)} {d0 : AsmCore.FdEntry},
      s.dev.eintrBudget + avail.length ≤ n → avail.length < rem → dst.toNat + rem ≤ USER_VA_LIMIT →
      s.cpu.status = .Running → s.cpu.pc = pcAt pcLoop →
      (∀ m', MemFramePreserved s.cpu.mem m' → ReadNoGotLoopFetches m' pcLoop offDone offErr) →
      s.cpu.readReg64 .x9 = dst → s.cpu.readReg64 .x10 = BitVec.ofNat 64 rem → s.cpu.readReg64 (.gpr 14#5) = -EINTR →
      s.cpu.mem.canWrite dst rem = true → s.cpu.os.fs.fds 0#64 = some d0 → d0.kind = .stdio → d0.accMode.canRead = true →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = avail → s.cpu.os.fs.stdinQueue = [] →
      (∀ s', s'.cpu.status = .Running → s'.cpu.pc = pcAt pcErr → MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ a, (∀ j < rem, a ≠ dst + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os.fs.stdinQueue = [] → s'.cpu.os.fs.stdioClosed = s.cpu.os.fs.stdioClosed →
        (∃ d0', s'.cpu.os.fs.fds 0#64 = some d0' ∧ d0'.kind = .stdio ∧ d0'.accMode.canRead = true) →
        (∀ fd : BitVec 64, fd ≠ 0#64 → s'.cpu.os.fs.fds fd = s.cpu.os.fs.fds fd) → s'.dev.ane = s.dev.ane →
        (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 → r ≠ 10#5 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  intro s tr dst rem avail d0 hmeas havLt hva hrun hpc hFetch hx9 hx10 hx14 hcw hfd0 hdk0 hdr0 hdrop hqueue hcont
  refine pipe_read_trunc_ind (got := 0) (pcStop := pcErr) (Post := fun _ _ => True) (RK := Keep13) (fun _ h => h.1) (by decide)
    (fun st tr dst _ rem d0 hpos hva hrun hpc hF hx9 hx10 hx14 hfd0 hdk0 hdr0 hdrop hq hc => by
      have hf := hF st.cpu.mem (MemFramePreserved.refl _)
      refine pipe_read_eof_gen st.dev.eintrBudget (Nat.le_refl _) hpos hva hrun hpc hf.fCbzDone hf.fMovFd hf.fMovBuf
        hf.fMovCnt hf.fMovNr hf.fSvc hf.fCmpEin hf.fBeqEin hx9 hx10 hx14 hfd0 hdk0 hdr0 hdrop hq ?_
      intro sR hRrun hRpc hRmem hRos hRane hRx0 hRreg
      refine step_cmpImm (pcLoop + 8) .x0 0#12 false hRrun hRpc (hRmem ▸ hf.fCmpZero) ?_
      refine step_bCond_true (pcLoop + 9) pcErr .LE offErr (by simp [hRrun]) rfl (hRmem ▸ hf.fBleErr)
        (by simp only [hRx0]; dsimp only [CpuState.setPC, CpuState.setPState]; exact condHolds_le_zero_of_zero) ?_ hErrDst
      exact hc _ (by simp [hRrun]) rfl trivial (by simp [hRmem]) hRos hRane (fun r h => hRreg r h.1))
    read13_step_avail (fun _ _ _ h hmem _ m' hf => h m' (hmem ▸ hf))
    n hmeas havLt hva hrun hpc hFetch hx9 hx10 hx14 hcw hfd0 hdk0 hdr0 hdrop hqueue ?_
  intro s' hrun' hpc' _ hf' hout' hq' hcl' hfd0' hfdn' hane' htr' hreg'
  exact hcont s' hrun' hpc' hf' hout' hq' hcl' hfd0' hfdn' hane' htr' (fun r h0 h1 h2 h8 h9 h10 => hreg' r ⟨⟨h0, h1, h2, h8⟩, h9, h10⟩)

-- ============================================================================
-- 3. 13-Instruction `write_exact` Loop
-- ============================================================================

/-- Instruction fetches for the 13-instruction `write_exact` loop (`pcLoop .. pcLoop + 12`)
    shared by `Server/IoLoops` (`pcLoop = 243`) and `Llm/LeafLoopsIo` (`pcLoop = 572`). -/
structure WriteLoopFetches (m : Arm64.Memory) (pcLoop : Nat) (offDone offErr : BitVec 64) : Prop where
  fCbzDone : baseCpuProgram.fetchMem m (pcAt pcLoop) = some (.cbz .W64 false .x10 offDone)
  fMovFd   : baseCpuProgram.fetchMem m (pcAt (pcLoop + 1)) = some (.moveWide .W64 .MOVZ .x0 1#16 0)
  fMovBuf  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 2)) = some (.logicalShift .W64 .ORR .x1 .xzr .x9 .LSL 0)
  fMovCnt  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 3)) = some (.logicalShift .W64 .ORR .x2 .xzr .x10 .LSL 0)
  fMovNr   : baseCpuProgram.fetchMem m (pcAt (pcLoop + 4)) = some (.moveWide .W64 .MOVZ .x8 64#16 0)
  fSvc     : baseCpuProgram.fetchMem m (pcAt (pcLoop + 5)) = some (.system false 0#16)
  fCmpEin  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 6)) = some (.addSubShift .W64 .SUBS .xzr .x0 (.gpr 14#5) .LSL 0)
  fBeqEin  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 7)) = some (.bCond .EQ 0xffffffffffffffe4#64)
  fCmpZero : baseCpuProgram.fetchMem m (pcAt (pcLoop + 8)) = some (.addSubImm .W64 .SUBS .xzr .x0 0#12 false)
  fBleErr  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 9)) = some (.bCond .LE offErr)
  fAddPtr  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 10)) = some (.addSubShift .W64 .ADD .x9 .x9 .x0 .LSL 0)
  fSubRem  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 11)) = some (.addSubShift .W64 .SUB .x10 .x10 .x0 .LSL 0)
  fBack    : baseCpuProgram.fetchMem m (pcAt (pcLoop + 12)) = some (.b 0xffffffffffffffd0#64)

/-- Complete `rem`-byte write from `src` to `stdout` (`pcLoop → pcDone`) under arbitrary partial
    pipe writes and finite demonic `-EINTR`. -/
theorem pipe_write_loop_full {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcLoop pcDone : Nat} {offDone offErr : BitVec 64}
    (hDoneDst : pcAt pcLoop + offDone = pcAt pcDone)
    (n : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {src : BitVec 64} {rem : Nat} {d1 : AsmCore.FdEntry},
      s.dev.eintrBudget + rem ≤ n → src.toNat + rem ≤ USER_VA_LIMIT →
      s.cpu.status = .Running → s.cpu.pc = pcAt pcLoop → WriteLoopFetches s.cpu.mem pcLoop offDone offErr →
      s.cpu.readReg64 .x9 = src → s.cpu.readReg64 .x10 = BitVec.ofNat 64 rem → s.cpu.readReg64 (.gpr 14#5) = -EINTR →
      s.cpu.mem.canRead src rem = true → s.cpu.os.fs.fds 1#64 = some d1 → d1.kind = .stdio →
      d1.accMode.canWrite = true → s.cpu.os.fs.isStdioClosed 1#64 = false →
      (∀ s', s'.cpu.status = .Running → s'.cpu.pc = pcAt pcDone →
        s'.cpu.mem = s.cpu.mem → s'.cpu.os.fs = s.cpu.os.fs → s'.dev.ane = s.dev.ane →
        (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = s.cpu.mem.readBytes src rem ∧ stderrBytesOfTrace ev = []) →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 → r ≠ 10#5 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  have hBackDst : pcAt (pcLoop + 12) + 0xffffffffffffffd0#64 = pcAt pcLoop := pcAt_sub_const pcLoop 12 0xffffffffffffffd0#64 (by decide)
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro s tr src rem d1 hmeas hva hrun hpc hf hx9 hx10 hx14 hcr hfd1 hdk1 hdw1 hopen hcont
    cases rem with
    | zero =>
      refine step_cbz_true pcLoop pcDone .x10 offDone hrun hpc hf.fCbzDone (by simpa using hx10) ?_ hDoneDst
      exact hcont _ (by simp [hrun]) rfl rfl rfl rfl ⟨[], by simp, rfl, rfl⟩ (fun _ _ _ _ _ _ _ => rfl)
    | succ rem' =>
      have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
      refine pipe_io_prologue 1#64 SYS_WRITE (Nat.succ_pos _) (by omega) hrun hpc hf.fCbzDone hf.fMovFd hf.fMovBuf hf.fMovCnt hf.fMovNr (by decide) (by decide) hx9 hx10 ?_
      intro sPre hPre_run hPre_pc hPre_mem hPre_os hPre_dev hPre_x0 hPre_x1 hPre_x2 hPre_x8 hPre_reg
      have hcrMin : sPre.cpu.mem.canRead (sPre.cpu.readReg64 .x1) (min (sPre.cpu.readReg64 .x2).toNat MAX_RW_COUNT) = true := by
        rw [hPre_mem, hPre_x1, hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hle : min (rem' + 1) MAX_RW_COUNT ≤ rem' + 1 := Nat.min_le_left _ _
        exact (canRead_split_add (a := min (rem' + 1) MAX_RW_COUNT) (b := rem' + 1 - min (rem' + 1) MAX_RW_COUNT) (by simpa [Nat.add_sub_cancel' hle] using hcr)).1
      refine step_write_pipe (idx := pcLoop + 5) (desc := d1) hPre_run hPre_pc (by rw [hPre_pc, hPre_mem]; exact hf.fSvc) hPre_x8 hPre_x0
        (by rw [hPre_os]; exact hfd1) hdk1 hdw1 (by rw [hPre_os]; exact hopen)
        (by rw [hPre_x1, hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hva)
        (by rw [hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact Nat.lt_min.mpr ⟨Nat.succ_pos _, by decide⟩) hcrMin ?_ ?_
      · intro hbud sve' _
        refine pipe_eintr_retry hPre_run hPre_mem hPre_os hPre_dev hPre_reg hx14 hf.fCmpEin hf.fBeqEin ?_
        intro sL hdev hLrun hLpc hLmem hLos hLreg
        refine ih (sL.dev.eintrBudget + (rem' + 1)) (by rw [hdev]; rw [hPre_dev] at hbud; simp [VaneDeviceState.consumeEintr]; omega)
          (Nat.le_refl _) hva hLrun hLpc (hLmem ▸ hf) (by rw [hLreg 9#5 (by decide), hx9])
          (by rw [hLreg 10#5 (by decide), hx10]) (by rw [hLreg 14#5 (by decide), hx14]) (hLmem ▸ hcr) (hLos ▸ hfd1) hdk1 hdw1 (hLos ▸ hopen) ?_
        intro s' hrun' hpc' hmem' hfs' hane' ⟨ev, htr', ho', he'⟩ hreg'
        exact hcont s' hrun' hpc' (hmem'.trans hLmem) (hfs'.trans (by rw [hLos])) (hane'.trans (by rw [hdev]; rfl))
          ⟨ev, by rw [htr', hLos], by rw [ho', hLmem], he'⟩ (fun r h0 h1 h2 h8 h9 h10 => (hreg' r h0 h1 h2 h8 h9 h10).trans (hLreg r ⟨h0, h1, h2, h8⟩))
      · intro k hk1 hk2 sve' _
        have hkle : k ≤ rem' + 1 := by rw [hPre_x2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hk2; exact Nat.le_trans hk2 (Nat.min_le_left _ _)
        apply with_state; intro sW hsW
        have hW_run : sW.cpu.status = .Running := by rw [hsW]; simp [hPre_run]
        have hW_mem : sW.cpu.mem = s.cpu.mem := by rw [hsW]; simp [hPre_mem]
        have hW_reg : RegEq KeepSys s sW := fun r hr => by
          rw [hsW]; by_cases h31 : r = 31#5; · subst h31; rfl
          · simp [syscallRetState_readReg64, beq_false_of_ne h31, beq_false_of_ne hr.1, hPre_reg r hr]
        have hW_x0 : sW.cpu.readReg64 .x0 = BitVec.ofNat 64 k := by rw [hsW]; simp [syscallRetState_readReg64]
        refine step_cmpReg (pcLoop + 6) .x0 (.gpr 14#5) hW_run (by rw [hsW]; rfl) (hW_mem ▸ hf.fCmpEin) ?_
        refine step_bCond_false (pcLoop + 7) .EQ 0xffffffffffffffe4#64 (by simp [hW_run]) rfl (hW_mem ▸ hf.fBeqEin)
          (by simp only [CpuState.setPC, CpuState.setPState, hW_x0, hW_reg 14#5 (by decide), hx14, (condHolds_after_cmp64 _ _).1, bv64_ofNat_ne_neg_eintr (k := k) (by omega)]) ?_
        refine step_cmpImm (pcLoop + 8) .x0 0#12 false (by simp [hW_run]) rfl (hW_mem ▸ hf.fCmpZero) ?_
        refine step_bCond_false (pcLoop + 9) .LE offErr (by simp [hW_run]) rfl (by simp only [setPC_mem, setPState_mem, hW_mem]; exact hf.fBleErr)
          (by simp only [setPC_readReg64, setPState_readReg64, hW_x0]; dsimp only [CpuState.setPC, CpuState.setPState]
              exact condHolds_le_zero_of_pos (v := BitVec.ofNat 64 k) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega) (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)) ?_
        refine step_addRegLsl (pcLoop + 10) .x9 .x9 .x0 0 (src + BitVec.ofNat 64 k) (by simp [hW_run]) rfl (by simp only [setPC_mem, setPState_mem, hW_mem]; exact hf.fAddPtr)
          (by simp only [setPC_readReg64, setPState_readReg64, hW_x0, hW_reg 9#5 (by decide), hx9]; simp) ?_
        refine step_subReg (pcLoop + 11) .x10 .x10 .x0 (BitVec.ofNat 64 (rem' + 1 - k)) (by simp [hW_run]) rfl (by simp only [setPC_mem, setPState_mem, writeReg64_mem, hW_mem]; exact hf.fSubRem)
          (by simp only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr, hW_x0, hW_reg 10#5 (by decide), hx10]; simp [bv64_sub_ofNat hkle (by omega)]) ?_
        refine step_b (pcLoop + 12) pcLoop 0xffffffffffffffd0#64 (by simp [hW_run]) rfl (by simp only [setPC_mem, setPState_mem, writeReg64_mem, hW_mem]; exact hf.fBack) ?_ hBackDst
        apply with_state; intro sNext hsNext
        have hNext_mem : sNext.cpu.mem = s.cpu.mem := by rw [hsNext]; simpa using hW_mem
        have hNext_os : sNext.cpu.os = s.cpu.os.appendTrace (TraceEvent.ofBytes .stdout (s.cpu.mem.readBytes src k)) := by
          rw [hsNext, hsW]; simp only [setPC_os, writeReg64_os, setPState_os, syscallRetState_os]; rw [hPre_os, hPre_mem, hPre_x1]
        have hNext_va : (src + BitVec.ofNat 64 k).toNat + (rem' + 1 - k) ≤ USER_VA_LIMIT := by
          rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        have hcrRest : s.cpu.mem.canRead (src + BitVec.ofNat 64 k) (rem' + 1 - k) = true :=
          (canRead_split_add (a := k) (b := rem' + 1 - k) (by simpa [Nat.add_sub_cancel' hkle] using hcr)).2
        have hOutErr := traceBytes_ofStdoutBytes_core (s.cpu.mem.readBytes src k)
        refine ih (sNext.dev.eintrBudget + (rem' + 1 - k)) (by rw [hsNext, hsW, hPre_dev]; omega) (Nat.le_refl _) hNext_va
          (by rw [hsNext]; simp [hW_run]) (by rw [hsNext]; rfl) (hNext_mem ▸ hf) (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
          (by rw [hsNext]; simp [readReg64_writeReg64_gpr]) (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hW_reg 14#5 (by decide), hx14])
          (hNext_mem ▸ hcrRest) (by rw [hNext_os]; exact hfd1) hdk1 hdw1 (by rw [hNext_os]; exact hopen) ?_
        intro s' hrun' hpc' hmem' hfs' hane' ⟨ev, htr', ho', he'⟩ hreg'
        refine hcont s' hrun' hpc' (hmem'.trans hNext_mem) (hfs'.trans (by rw [hNext_os]; rfl)) (hane'.trans (by rw [hsNext, hsW, hPre_dev]))
          ⟨TraceEvent.ofBytes .stdout (s.cpu.mem.readBytes src k) ++ ev, by rw [htr', hNext_os]; simp [LinuxOsState.appendTrace, List.append_assoc],
            by rw [stdoutBytesOfTrace_append_core, hOutErr.1, ho', hNext_mem, ← readBytes_append_split_core, Nat.add_sub_cancel' hkle],
            by rw [stderrBytesOfTrace_append_core, hOutErr.2, he']; rfl⟩ ?_
        intro r h0 h1 h2 h8 h9 h10; rw [hreg' r h0 h1 h2 h8 h9 h10, hsNext]
        by_cases h31 : r = 31#5; · subst h31; rfl
        · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9, beq_false_of_ne h10, hW_reg r ⟨h0, h1, h2, h8⟩]

end Vane.Proofs.Elf.Core.IoComb
