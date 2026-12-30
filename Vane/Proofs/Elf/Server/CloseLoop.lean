module

public import Vane.Proofs.Elf.Server.Loader

import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.Server.Syscalls
import all Vane.Proofs.Elf.Server.Inv

public section

/-!
# `VaneServer` Cleanup Close Loop (`Vane.Proofs.Elf.ServerCloseLoop`)

Proves the shutdown ANE descriptor close loop (`close_loop`, `pcAt 267 → 275`):
closes all `loaded` open ANE descriptors `4 .. 4 + loaded - 1`, preserving `x22` (exit code),
`mem`, `stdoutBytes`, `stderrBytes`, `dmabufs`, `fences`, and `shm`, and appending exactly
`loaded` `.aneClose` trace events.
-/

namespace Vane.Proofs.Elf.ServerCloseLoop

open Arm64
open Vane.Elf
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerDecode
open Vane.Proofs.Elf.ServerLayout
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerSyscalls
open Vane.Proofs.Elf.ServerInv

/-- Closes `rem` remaining open ANE fds starting at slot index `j` (`j + rem = loaded ≤ numSlots`),
    preserving `x22` (exit code), `mem`, `stdoutBytes`, `stderrBytes`, `dmabufs`, `fences`, `shm`,
    and appending `rem` `.aneClose` trace events. -/
theorem srv_close_fds_loop_run {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop}
    {loaded : Nat} (hloaded : loaded ≤ P.L.numSlots)
    (rem : Nat) {j : Nat} (hsum : j + rem = loaded)
    {s : VaneState} {tr : List VaneEffect} {exitCode : BitVec 64}
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 267)
    (hmem : ServerMemOk P ctx s.cpu.mem)
    (hx9 : s.cpu.readReg64 Reg.x9 = BitVec.ofNat 64 j)
    (hx20 : s.cpu.readReg64 Reg.x20 = srvBssAddr P.L P.L.slotFdsBssOff)
    (hx21 : s.cpu.readReg64 Reg.x21 = BitVec.ofNat 64 loaded)
    (hx22 : s.cpu.readReg64 Reg.x22 = exitCode)
    (hslotFds : ∀ k, j ≤ k → k < loaded →
      s.cpu.mem.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * k)) = BitVec.ofNat 64 (4 + k))
    (haneOpen : ∀ k, j ≤ k → k < loaded → isAneFd s.cpu.os (BitVec.ofNat 64 (4 + k)) = true)
    (hcont : ∀ s' tr',
      s'.cpu.status = .Running →
      s'.cpu.pc = pcAt 275 →
      ServerMemOk P ctx s'.cpu.mem →
      s'.cpu.readReg64 Reg.x22 = exitCode →
      s'.cpu.os.trace = s.cpu.os.trace →
      s'.dev.ane.dmabufs = s.dev.ane.dmabufs →
      s'.dev.ane.fences = s.dev.ane.fences →
      s'.dev.ane.shm = s.dev.ane.shm →
      (∀ fd, (∃ k, j ≤ k ∧ k < loaded ∧ fd = BitVec.ofNat 64 (4 + k)) → s'.dev.ane.slots fd = none) →
      (∀ fd, (∀ k, j ≤ k → k < loaded → fd ≠ BitVec.ofNat 64 (4 + k)) → s'.dev.ane.slots fd = s.dev.ane.slots fd) →
      (∃ extra, tr' = tr ++ extra ∧ extra.length = rem ∧ ∀ e ∈ extra, ∃ fd, e = .ane (.aneClose fd)) →
      VaneServerStepReachesTrace target done s' tr') :
    VaneServerStepReachesTrace target done s tr := by
  have hB := srvBss_bounds P; have hSlotsLe := P.L.numSlots_le; unfold MAX_SERVER_PROGRAM_SLOTS at hSlotsLe
  induction rem generalizing j s tr with
  | zero =>
    have hjeq : j = loaded := by omega
    subst hjeq
    refine ss_cmpReg 267 .x9 .x21 hrun hpc hmem ?_
    refine ss_bCond_true 268 275 .CS 0x1c#64 hrun rfl hmem
      (by simp only [CpuState.setPC, CpuState.setPState, hx9, hx21]; exact conditionHolds_cs_true_self j) ?_
    exact hcont _ tr hrun rfl hmem hx22 rfl rfl rfl rfl (fun _ ⟨_, hk1, hk2, _⟩ => by omega) (fun _ _ => rfl)
      ⟨[], by simp, rfl, fun _ h => by cases h⟩
  | succ rem' ih =>
    have hjlt : j < loaded := by omega
    refine ss_cmpReg 267 .x9 .x21 hrun hpc hmem ?_
    refine ss_bCond_false 268 .CS 0x1c#64 hrun rfl hmem
      (by simp only [CpuState.setPC, CpuState.setPState, hx9, hx21]; exact conditionHolds_cs_false hjlt (by omega)) ?_
    refine ss_addRegLsl 269 .x10 .x20 .x9 3 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) hrun rfl hmem
      (by
        simp only [setPC_readReg64, setPState_readReg64, hx20, hx9]
        have hsh : BitVec.ofNat 64 j <<< (3 % 64) = BitVec.ofNat 64 (8 * j) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.shiftLeft_eq]
          rw [show 2 ^ (3 % 64) = 8 by decide, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [hsh, srvBssAddr_add]) ?_
    refine ss_ldr64 270 .x0 .x10 0#64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) (BitVec.ofNat 64 (4 + j))
      hrun rfl hmem (by simp [readReg64_writeReg64_gpr]) (hmem.canRead_bss (by omega)) (hslotFds j (Nat.le_refl _) hjlt) ?_
    refine ss_movz 271 .x8 57#16 0 SYS_CLOSE hrun rfl hmem ?_
    apply srv_with_state; intro sPre hsPre
    have hPre_run : sPre.cpu.status = .Running := by rw [hsPre]; exact hrun
    have hPre_pc : sPre.cpu.pc = pcAt 272 := by rw [hsPre]; rfl
    have hPre_mem : sPre.cpu.mem = s.cpu.mem := by rw [hsPre]; rfl
    have hPre_os : sPre.cpu.os = s.cpu.os := by rw [hsPre]; rfl
    have hPre_dev : sPre.dev = s.dev := by rw [hsPre]
    have hPre_x0 : sPre.cpu.readReg64 Reg.x0 = BitVec.ofNat 64 (4 + j) := by
      rw [hsPre]; simp [readReg64_writeReg64_gpr]
    have hFdNonneg : ((BitVec.ofNat 64 (4 + j)).truncate 32).slt 0#32 = false := bv64_fd_trunc_nonneg (by omega)
    have hFdZE : ((BitVec.ofNat 64 (4 + j)).truncate 32).zeroExtend 64 = BitVec.ofNat 64 (4 + j) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 4 + j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 4 + j < 2 ^ 32 by omega)]
    refine step_srv_close_ane (idx := 272) (fd := BitVec.ofNat 64 (4 + j)) hPre_run hPre_pc
      (hPre_pc ▸ fetch_serverStart_eq (hPre_mem ▸ hmem) (idx := 272) (by decide) rfl)
      (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
      (by rw [hPre_x0]; exact hFdNonneg)
      (by rw [hPre_x0]; exact hFdZE)
      (hPre_os ▸ haneOpen j (Nat.le_refl _) hjlt) ?_
    intro sve' _
    apply srv_with_state; intro sC hsC
    have hC_run : sC.cpu.status = .Running := by rw [hsC]; simp [hPre_run]
    have hC_mem : sC.cpu.mem = s.cpu.mem := by rw [hsC]; exact hPre_mem
    have hC_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 8#5 → r ≠ 10#5 →
        sC.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h8 h10 => by
      rw [hsC, hsPre]; by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
          beq_false_of_ne h0, beq_false_of_ne h8, beq_false_of_ne h10]
    refine ss_addImm 273 .x9 .x9 1#12 false (BitVec.ofNat 64 (j + 1)) hC_run (by rw [hsC]; rfl) (hC_mem ▸ hmem)
      (by rw [hC_reg 9#5 (by decide) (by decide) (by decide), hx9]; apply BitVec.eq_of_toNat_eq; simp) ?_
    refine ss_b 274 267 0xffffffffffffffe4#64 hC_run rfl (hC_mem ▸ hmem) ?_
    apply srv_with_state; intro sNext hsNext
    have hNext_mem : sNext.cpu.mem = s.cpu.mem := by rw [hsNext]; exact hC_mem
    have hNext_os : sNext.cpu.os = s.cpu.os.setFs (s.cpu.os.fs.setFd (BitVec.ofNat 64 (4 + j)) none) := by
      rw [hsNext, hsC]; simp [hPre_os]
    have hNext_dev : sNext.dev = s.dev.setAne (s.dev.ane.setSlot (BitVec.ofNat 64 (4 + j)) none) := by
      rw [hsNext, hsC, hPre_dev]
    refine ih (j := j + 1) (by omega) (by rw [hsNext]; exact hC_run) (by rw [hsNext]; rfl) (hNext_mem ▸ hmem)
      (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
      (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hC_reg 20#5 (by decide) (by decide) (by decide), hx20])
      (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hC_reg 21#5 (by decide) (by decide) (by decide), hx21])
      (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hC_reg 22#5 (by decide) (by decide) (by decide), hx22])
      (fun k hk1 hk2 => by rw [hNext_mem]; exact hslotFds k (by omega) hk2)
      (fun k hk1 hk2 => by
        rw [hNext_os]; unfold isAneFd; simp only [setFs_fs, FsState.setFd]
        have hne : BitVec.ofNat 64 (4 + k) ≠ BitVec.ofNat 64 (4 + j) :=
          bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        exact haneOpen k (by omega) hk2) ?_
    intro s' tr' hrun' hpc' hmem' hx22' htr' hdm' hfn' hsh' hSlClosed' hSlPres' hEx'
    rcases hEx' with ⟨extra, rfl, hExLen, hExAll⟩
    refine hcont s' ((tr ++ [.ane (.aneClose (BitVec.ofNat 64 (4 + j)))]) ++ extra) hrun' hpc' hmem' hx22'
      (by rw [htr', hNext_os]; rfl)
      (by rw [hdm', hNext_dev]; rfl) (by rw [hfn', hNext_dev]; rfl) (by rw [hsh', hNext_dev]; rfl)
      (fun fd ⟨k, hk1, hk2, hfd⟩ => by
        by_cases hkj : k = j
        · subst hkj
          rw [hSlPres' fd (fun k' hk'1 hk'2 => by
            rw [hfd]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)), hNext_dev]
          simp [VaneDeviceState.setAne, AneDeviceState.setSlot, hfd]
        · exact hSlClosed' fd ⟨k, by omega, hk2, hfd⟩)
      (fun fd hnot => by
        rw [hSlPres' fd (fun k hk1 hk2 => hnot k (by omega) hk2), hNext_dev]
        have hne : fd ≠ BitVec.ofNat 64 (4 + j) := hnot j (Nat.le_refl _) hjlt
        simp [VaneDeviceState.setAne, AneDeviceState.setSlot, hne])
      ⟨.ane (.aneClose (BitVec.ofNat 64 (4 + j))) :: extra, by simp [List.append_assoc], by simp [hExLen], fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | hIn
    · exact ⟨_, rfl⟩
    · exact hExAll e hIn

end Vane.Proofs.Elf.ServerCloseLoop
