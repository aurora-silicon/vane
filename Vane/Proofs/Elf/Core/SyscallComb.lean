module

public import AsmCore.Process.Semantics
public import Vane.Proofs.Elf.Core.Plan
public import Vane.Proofs.Elf.Core.StepRules
import Vane.Proofs.Elf.Core.StepComb

public section

/-!
# Shared ELF Syscall & Shutdown Combinators (`Vane.Proofs.Elf.Core.SyscallComb`)

Server-agnostic syscall stepping, memory-frame, and shutdown cleanup combinators shared
across `Server/*`, `Llm/*`, and `Core/IoComb`:
1. Signed comparison, `wrapSvcState`, & `mapBytesWithPerm` helpers
   (`condHolds_lt_of_lt_2_63`, `condHolds_le_zero_of_pos`, `condHolds_le_zero_of_zero`,
   `wrapSvcState_eq_ret`, `mapBytesWithPerm_cells_of_frozen`).
2. Core single-syscall symbolic step rules (`step_munmap_shm` unified over `weights = none`
   and disjoint `weights = some wt`, `step_close_ane`, `step_exit_group`,
   `step_read_pipe_avail`, `step_read_pipe_eof`, `step_write_pipe`).
3. Generic shutdown cleanup loops: `close_fds_loop_run` and `cleanup_mapped_run`.
-/

namespace Vane.Proofs.Elf.Core.SyscallComb

open AsmCore
open AsmCore.Process
open Arm64
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Core.StepComb

-- ============================================================================
-- 1. Signed Flag, Address, Trace-Count, & `wrapSvcState` Helpers
-- ============================================================================

private theorem condHolds_cmp_zero_signed (x : BitVec 64) :
    let ps := (AddWithCarry64 x (~~~0#64) true).2
    ConditionHolds .LT ps = x.msb ∧
    ConditionHolds .LE ps = (x == 0#64 || x.msb) := by
  have hres : (AddWithCarry64 x (~~~0#64) true).1 = x := by
    rw [addWithCarry64_res_sub]; simp
  have hresEq : (1#65 + ((~~~0#64).zeroExtend 65 + x.zeroExtend 65)).truncate 64 = x := by
    simpa [AddWithCarry64] using hres
  have hssum : 1#65 + ((~~~0#64).signExtend 65 + x.signExtend 65) = x.signExtend 65 := by
    have h1 : (~~~0#64 : BitVec 64).signExtend 65 = -1#65 := by decide
    rw [h1, ← BitVec.add_assoc]; simp
  have hmsb : (x.signExtend 65).msb = x.msb := by
    simp [BitVec.msb_eq_decide, BitVec.signExtend, BitVec.toInt_eq_toNat_cond]
    have hx := x.isLt
    by_cases h : 2 * x.toNat < 2 ^ 64 <;> simp [h] <;> omega
  dsimp only [AddWithCarry64, ConditionHolds]
  simp only [↓reduceIte, hresEq, hssum, hmsb, bne_self_eq_false, Bool.bne_false]
  refine ⟨trivial, ?_⟩
  cases h1 : (x == 0#64) <;> cases h2 : x.msb <;> rfl

theorem condHolds_lt_of_lt_2_63 {v : BitVec 64} (h : v.toNat < 2 ^ 63) :
    ConditionHolds .LT (AddWithCarry64 v (~~~0#64) true).2 = false := by
  rw [(condHolds_cmp_zero_signed v).1, BitVec.msb_eq_decide]
  simp only [decide_eq_false_iff_not]; omega

theorem condHolds_le_zero_of_pos {v : BitVec 64} (hPos : 0 < v.toNat) (hHi : v.toNat < 2 ^ 63) :
    ConditionHolds .LE (AddWithCarry64 v (~~~0#64) true).2 = false := by
  rw [(condHolds_cmp_zero_signed v).2]
  have hMsb : v.msb = false := by
    have := condHolds_lt_of_lt_2_63 hHi
    rwa [(condHolds_cmp_zero_signed v).1] at this
  have hNe : (v == 0#64) = false := beq_false_of_ne fun heq => by rw [heq] at hPos; simp at hPos
  simp [hMsb, hNe]

theorem condHolds_le_zero_of_zero :
    ConditionHolds .LE (AddWithCarry64 0#64 (~~~0#64) true).2 = true := by
  rw [(condHolds_cmp_zero_signed 0#64).2]; simp

private theorem untaggedAddr_of_lt_user_va {addr : BitVec 64} (h : addr.toNat < USER_VA_LIMIT) :
    Arm64.untaggedAddr addr = addr := by
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  unfold Arm64.untaggedAddr
  have h55 : addr.getLsbD 55 = false := by
    rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
    exact Nat.testBit_lt_two_pow (by omega)
  simp only [h55, Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_and]
  by_cases h56 : i < 56
  · have hm : (72057594037927935#64 : BitVec 64).getLsbD i = true := by
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
      have hmask : (72057594037927935#64 : BitVec 64).toNat = 2 ^ 56 - 1 := by decide
      rw [hmask, Nat.testBit_two_pow_sub_one]; exact decide_eq_true h56
    simp [hm]
  · have ha : addr.getLsbD i = false := by
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat]
      have hpow : 2 ^ 48 ≤ 2 ^ i := Nat.pow_le_pow_right (by omega) (by omega)
      exact Nat.testBit_lt_two_pow (by omega)
    simp [ha]

theorem wrapSvcState_eq_ret {cpu : Arm64.State} {m : Arm64.Memory} {os : AsmCore.LinuxOsState}
    {ret : BitVec 64} (hfr : ∀ a, cpu.mem.Frozen a → m.cells a = cpu.mem.cells a) :
    wrapSvcState cpu (applySyscallResult cpu (AsmCore.SyscallResult.retVal m os ret)) =
      applySyscallResult cpu (AsmCore.SyscallResult.retVal m os ret) := by
  have hm := wrapSvcState_mem_eq cpu (applySyscallResult cpu (AsmCore.SyscallResult.retVal m os ret)) hfr
  cases cpu
  simp only [wrapSvcState, applySyscallResult, AsmCore.SyscallResult.retVal] at hm ⊢
  congr 1

theorem mapBytesWithPerm_cells_of_frozen (m : Arm64.Memory) (base : BitVec 64) (size : Nat)
    (p : Perm) (bs : List (BitVec 8)) (a : BitVec 64) (hfr : m.Frozen a) :
    (mapBytesWithPerm m base size p bs).cells a = m.cells a := by
  unfold mapBytesWithPerm; dsimp only []
  have hm : (m.perm a).mapped = true := by
    unfold Mem.Frozen at hfr; cases hp : m.perm a with | none => simp [hp] at hfr | some _ => simp
  simp [hm]

private theorem applySyscall_eq_syscallRetState_core {cpu : Arm64.State} {idx : Nat} (hpc : cpu.pc = pcAt idx)
    (m : Arm64.Memory) (os : AsmCore.LinuxOsState) (ret : BitVec 64) (sve' : SveState) :
    ({ applySyscallResult cpu (AsmCore.SyscallResult.retVal m os ret) with sve := sve' } : Arm64.State) =
      syscallRetState cpu m os ret sve' (pcAt (idx + 1)) := by
  cases cpu; dsimp only at hpc
  simp only [AsmCore.SyscallResult.retVal, syscallRetState, hpc, pcAt_add4, ↓reduceIte]

private theorem closeOnly_counts {extra : List VaneEffect}
    (hall : ∀ e ∈ extra, ∃ fd, e = .ane (.aneClose fd)) :
    aneOpenCount extra = 0 ∧ aneLoadCount extra = 0 ∧ accelExecCount extra = 0 ∧
    aneCloseCount extra = extra.length := by
  induction extra with
  | nil => exact ⟨rfl, rfl, rfl, rfl⟩
  | cons e rest ih =>
    rcases hall e List.mem_cons_self with ⟨fd, rfl⟩
    rcases ih (fun x hx => hall x (List.mem_cons_of_mem _ hx)) with ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, h3, by simp [aneCloseCount, h4]; omega⟩

private theorem aneOpenCount_append_core (a b : List VaneEffect) :
    aneOpenCount (a ++ b) = aneOpenCount a + aneOpenCount b := by
  induction a with
  | nil => simp [aneOpenCount]
  | cons e rest ih =>
    cases e with
    | ane ae => cases ae <;> simp [aneOpenCount, ih] <;> omega

private theorem aneCloseCount_append_core (a b : List VaneEffect) :
    aneCloseCount (a ++ b) = aneCloseCount a + aneCloseCount b := by
  induction a with
  | nil => simp [aneCloseCount]
  | cons e rest ih =>
    cases e with
    | ane ae => cases ae <;> simp [aneCloseCount, ih] <;> omega

theorem pcAt_add_const (idx k : Nat) :
    pcAt idx + BitVec.ofNat 64 (4 * k) = pcAt (idx + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h4 : BitVec.ofNat 64 (4 * (k + 1)) = BitVec.ofNat 64 (4 * k) + 4#64 := by
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat]; congr 1
    rw [h4, ← BitVec.add_assoc, ih, pcAt_add4, Nat.add_assoc]

theorem pcAt_sub_const (idx k : Nat) (off : BitVec 64)
    (hoff : BitVec.ofNat 64 (4 * k) + off = 0#64) :
    pcAt (idx + k) + off = pcAt idx := by
  rw [← pcAt_add_const, BitVec.add_assoc, hoff, BitVec.add_zero]

-- ============================================================================
-- 2. Core Single-Syscall Symbolic Step Rules (`vaneServerMachine target`)
-- ============================================================================

/-- Unified full `munmap(shmBase, shmSize)` on mapped `SHM_SLOT`, supporting both
    `s.dev.ane.weights = none` (Server) and `s.dev.ane.weights = some wt` disjoint from `shmBase` (LLM). -/
theorem step_munmap_shm {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {idx : Nat}
    {shm : ShmSlotState} {shmBase : BitVec 64} {shmSize : Nat}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_MUNMAP)
    (haddr : s.cpu.readReg64 Reg.x0 = shmBase)
    (hlen : s.cpu.readReg64 Reg.x1 = BitVec.ofNat 64 shmSize)
    (hsizePos : 0 < shmSize)
    (hsizeMod : shmSize % ANE_PAGE_SIZE_16K = 0)
    (hAligned : shmBase.toNat % ANE_PAGE_SIZE_16K = 0)
    (hVa : shmBase.toNat + shmSize ≤ USER_VA_LIMIT)
    (hShmPerm : ∀ o < shmSize, s.cpu.mem.perm (shmBase + BitVec.ofNat 64 o) = some Perm.rw)
    (hCanRd : s.cpu.mem.canRead shmBase shmSize = true)
    (hWtDisj : match s.dev.ane.weights with
      | none => True
      | some wt => match wt.mappedBase with
        | none => True
        | some wBase => rangesOverlap shmBase.toNat shmSize wBase.toNat wt.mappedLen = false)
    (hshm : s.dev.ane.shm = some shm)
    (hmBase : shm.mappedBase = some shmBase)
    (hmLen : shm.mappedLen = shmSize)
    (hbytesLen : shm.bytes.length = shmSize)
    (hnext : ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      let synced := s.cpu.mem.readBytes shmBase shmSize
      let mem' := unmapRangeNonFrozen s.cpu.mem shmBase shmSize
      let shm' := { shm with bytes := synced, mappedBase := none, mappedLen := 0 }
      let dev' := s.dev.setAne (s.dev.ane.setShm (some shm'))
      (∀ a, s.cpu.mem.Frozen a → mem'.cells a = s.cpu.mem.cells a) →
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu mem' s.cpu.os 0#64 sve' (pcAt (idx + 1)), dev'⟩ tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hBaseLt : shmBase.toNat < USER_VA_LIMIT := by omega
  have hUntag : Arm64.untaggedAddr shmBase = shmBase := untaggedAddr_of_lt_user_va hBaseLt
  have hLenToNat : (BitVec.ofNat 64 shmSize).toNat = shmSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hAlign : alignUp16K shmSize = shmSize := by
    unfold alignUp16K; have hP : ANE_PAGE_SIZE_16K = 0x4000 := rfl; rw [hP] at hsizeMod ⊢; omega
  have hNonFr : s.cpu.mem.allPerm (fun p => !p.frozen) shmBase shmSize = true := by
    have haux : ∀ k o, o + k ≤ shmSize → s.cpu.mem.allPerm (fun p => !p.frozen) (shmBase + BitVec.ofNat 64 o) k = true := by
      intro k
      induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro o h; unfold Mem.allPerm; simp only [Bool.and_eq_true]
        refine ⟨by rw [hShmPerm o (by omega)]; rfl, ?_⟩
        rw [BitVec.add_assoc, show BitVec.ofNat 64 o + 1#64 = BitVec.ofNat 64 (o + 1) by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]]
        exact ih (o + 1) (by omega)
    simpa using haux shmSize 0 (by omega)
  have hOv : rangesOverlap shmBase.toNat shmSize shmBase.toNat shmSize = true := by
    unfold rangesOverlap; simp; omega
  have hOver : overwriteDmabufPrefix shm.bytes (s.cpu.mem.readBytes shmBase shmSize) = s.cpu.mem.readBytes shmBase shmSize := by
    unfold overwriteDmabufPrefix
    rw [readBytes_len, List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hFr : ∀ a, s.cpu.mem.Frozen a → (unmapRangeNonFrozen s.cpu.mem shmBase shmSize).cells a = s.cpu.mem.cells a := by
    intro a hfr; unfold unmapRangeNonFrozen; dsimp only []
    unfold Mem.Frozen at hfr; simp [hfr]
  let synced := s.cpu.mem.readBytes shmBase shmSize
  let mem' := unmapRangeNonFrozen s.cpu.mem shmBase shmSize
  let shm' := { shm with bytes := synced, mappedBase := none, mappedLen := 0 }
  let dev' := s.dev.setAne (s.dev.ane.setShm (some shm'))
  let cpu' := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal mem' s.cpu.os 0#64)
  have hrel_iff : ∀ sRaw effs, vaneServerSvcRel target s sRaw effs ↔
      sRaw = { cpu := cpu', dev := dev' } ∧ effs = [] := by
    intro sRaw effs
    unfold vaneServerSvcRel execMunmapShared
    simp only [hnr, show (SYS_MUNMAP == SYS_OPENAT) = false by decide,
      show (SYS_MUNMAP == SYS_IOCTL) = false by decide,
      show (SYS_MUNMAP == SYS_CLOSE) = false by decide,
      show (SYS_MUNMAP == SYS_READ) = false by decide,
      show (SYS_MUNMAP == SYS_WRITE) = false by decide,
      show (SYS_MUNMAP == SYS_MMAP) = false by decide,
      beq_self_eq_true, haddr, hlen, hUntag, hLenToNat, hAlign,
      hAligned, show (shmSize == 0) = false by simp; omega,
      hVa, hshm, hmBase, hmLen, hOv, hNonFr, hCanRd, hOver,
      bne_self_eq_false, Bool.or_false, Bool.not_true, Bool.false_eq_true, decide_true, ↓reduceIte,
      synced, mem', shm', dev', cpu']
    cases hwt : s.dev.ane.weights with
    | none => simp
    | some wt =>
      rw [hwt] at hWtDisj
      cases hwb : wt.mappedBase with
      | none => simp [hwb]
      | some wb => simp only [hwb] at hWtDisj; simp [hwb, hWtDisj]
  apply reaches_svc hrun hfetch ⟨_, _, (hrel_iff _ _).mpr ⟨rfl, rfl⟩⟩
  intro sRaw sve' effs hrel hvl
  rcases (hrel_iff sRaw effs).mp hrel with ⟨rfl, rfl⟩
  rw [wrapSvcState_eq_ret hFr, applySyscall_eq_syscallRetState_core hpc, List.append_nil]
  exact hnext sve' hvl hFr

/-- `close(fd)` on an open ANE descriptor (`SYS_CLOSE = 57`). -/
theorem step_close_ane {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {idx : Nat} {fd : BitVec 64}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_CLOSE)
    (hfd_nonneg : ((s.cpu.readReg64 Reg.x0).truncate 32).slt 0#32 = false)
    (hfd_eq : ((s.cpu.readReg64 Reg.x0).truncate 32).zeroExtend 64 = fd)
    (hisAne : isAneFd s.cpu.os fd = true)
    (hnext : ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      let fs' := s.cpu.os.fs.setFd fd none
      let dev' := s.dev.setAne (s.dev.ane.setSlot fd none)
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu s.cpu.mem (s.cpu.os.setFs fs') 0#64 sve' (pcAt (idx + 1)), dev'⟩
        (tr ++ [.ane (.aneClose fd)])) :
    VaneServerStepReachesTrace target done s tr := by
  let fs' := s.cpu.os.fs.setFd fd none
  let dev' := s.dev.setAne (s.dev.ane.setSlot fd none)
  let cpu' := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem (s.cpu.os.setFs fs') 0#64)
  have hrel_iff : ∀ sRaw effs, vaneServerSvcRel target s sRaw effs ↔
      sRaw = { cpu := cpu', dev := dev' } ∧ effs = [.ane (.aneClose fd)] := by
    intro sRaw effs
    unfold vaneServerSvcRel execCloseAne
    simp [hnr, show (SYS_CLOSE == SYS_OPENAT) = false by decide,
      show (SYS_CLOSE == SYS_IOCTL) = false by decide, hfd_nonneg, hfd_eq, hisAne, fs', dev', cpu']
  apply reaches_svc hrun hfetch ⟨_, _, (hrel_iff _ _).mpr ⟨rfl, rfl⟩⟩
  intro sRaw sve' effs hrel hvl
  rcases (hrel_iff sRaw effs).mp hrel with ⟨rfl, rfl⟩
  rw [wrapSvcState_eq_ret (fun _ _ => rfl), applySyscall_eq_syscallRetState_core hpc]
  exact hnext sve' hvl

/-- `exit_group(code)` (`SYS_EXIT_GROUP = 94`) terminating in `.Exited (code &&& 0xff#64)`. -/
theorem step_exit_group {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    (hrun : s.cpu.status = .Running)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_EXIT_GROUP)
    (hdone : ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      done { cpu := { s.cpu with status := .Exited (s.cpu.readReg64 Reg.x0 &&& 0xff#64), sve := sve' }
             dev := s.dev } tr) :
    VaneServerStepReachesTrace target done s tr := by
  let cpu' := { s.cpu with status := .Exited (s.cpu.readReg64 Reg.x0 &&& 0xff#64) }
  have hrel_iff : ∀ sRaw effs, vaneServerSvcRel target s sRaw effs ↔
      sRaw = { cpu := cpu', dev := s.dev } ∧ effs = [] := by
    intro sRaw effs
    unfold vaneServerSvcRel Arm64.execExit AsmCore.execExit
    simp [hnr, show (SYS_EXIT_GROUP == SYS_OPENAT) = false by decide,
      show (SYS_EXIT_GROUP == SYS_IOCTL) = false by decide,
      show (SYS_EXIT_GROUP == SYS_CLOSE) = false by decide,
      show (SYS_EXIT_GROUP == SYS_READ) = false by decide,
      show (SYS_EXIT_GROUP == SYS_WRITE) = false by decide,
      show (SYS_EXIT_GROUP == SYS_MMAP) = false by decide,
      show (SYS_EXIT_GROUP == SYS_MUNMAP) = false by decide,
      show (SYS_EXIT_GROUP == SYS_PPOLL) = false by decide,
      applySyscallResult, AsmCore.SyscallResult.halt, cpu']
  apply reaches_svc hrun hfetch ⟨_, _, (hrel_iff _ _).mpr ⟨rfl, rfl⟩⟩
  intro sRaw sve' effs hrel hvl
  rcases (hrel_iff sRaw effs).mp hrel with ⟨rfl, rfl⟩
  have hm := wrapSvcState_mem_eq s.cpu cpu' (fun _ _ => rfl)
  have hwrap : wrapSvcState s.cpu cpu' = cpu' := by
    cases s with | mk cpu dev => simp only [wrapSvcState, cpu'] at hm ⊢; congr 1
  rw [hwrap, List.append_nil]
  exact reaches_refl (hdone sve' hvl)

/-- Relational pipe `read(0, buf, count)` with non-empty buffered `stdin`. -/
theorem step_read_pipe_avail {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {idx : Nat} {desc : AsmCore.FdEntry}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_READ)
    (hfd : s.cpu.readReg64 Reg.x0 = 0#64)
    (hfds : s.cpu.os.fs.fds 0#64 = some desc)
    (hkind : desc.kind = .stdio) (hcanRd : desc.accMode.canRead = true)
    (hva : (s.cpu.readReg64 Reg.x1).toNat + (s.cpu.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT)
    (hpos : 0 < min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT)
    (hneEmpty : (s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos).isEmpty = false)
    (hwr : ∀ k, 1 ≤ k → k ≤ min (min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT)
      (s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos).length →
      s.cpu.mem.canWrite (s.cpu.readReg64 Reg.x1) k = true)
    (hEintr : 0 < s.dev.eintrBudget → ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu s.cpu.mem s.cpu.os (-EINTR) sve' (pcAt (idx + 1)), s.dev.consumeEintr⟩ tr)
    (hRead : ∀ k, 1 ≤ k → k ≤ min (min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT)
      (s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos).length →
      ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      let chunk := (s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos).take k
      let mem1 := s.cpu.mem.writeBytes (s.cpu.readReg64 Reg.x1) chunk
      let newPos := s.cpu.os.fs.stdinPos + k
      let fs1 := { s.cpu.os.fs with stdinPos := newPos }
      let os1 := (s.cpu.os.setFs (fs1.setFd 0#64 (some { desc with offset := newPos }))).appendTrace
        (TraceEvent.ofStdinBytes chunk)
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu mem1 os1 (BitVec.ofNat 64 k) sve' (pcAt (idx + 1)), s.dev⟩ tr) :
    VaneServerStepReachesTrace target done s tr := by
  let avail := s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos
  let count' := min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT
  have havailPos : 0 < avail.length := by
    cases ha : avail with | nil => simp [avail, ha] at hneEmpty | cons _ _ => simp
  have hrel_iff : ∀ sRaw effs, vaneServerSvcRel target s sRaw effs ↔
      effs = [] ∧
      ((0 < s.dev.eintrBudget ∧
        sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os (-EINTR)),
                 dev := s.dev.consumeEintr }) ∨
       (∃ k, 1 ≤ k ∧ k ≤ min count' avail.length ∧
        let chunk := avail.take k
        let mem1 := s.cpu.mem.writeBytes (s.cpu.readReg64 Reg.x1) chunk
        let newPos := s.cpu.os.fs.stdinPos + k
        let fs1 := { s.cpu.os.fs with stdinPos := newPos }
        let os1 := (s.cpu.os.setFs (fs1.setFd 0#64 (some { desc with offset := newPos }))).appendTrace
          (TraceEvent.ofStdinBytes chunk)
        sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal mem1 os1 (BitVec.ofNat 64 k)),
                 dev := s.dev })) := by
    intro sRaw effs
    unfold vaneServerSvcRel evalPipeReadRel
    simp only [hnr, show (SYS_READ == SYS_OPENAT) = false by decide,
      show (SYS_READ == SYS_IOCTL) = false by decide,
      show (SYS_READ == SYS_CLOSE) = false by decide,
      beq_self_eq_true, hfd, show ((0#64 : BitVec 64).truncate 32 == 0#32) = true by decide,
      hfds, hkind, hcanRd, hva, show (FdKind.stdio == FdKind.stdio) = true from rfl,
      show (min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT == 0) = false by simp; omega,
      hneEmpty, Bool.not_false, Bool.true_and, Bool.false_eq_true, decide_true, ↓reduceIte]
    constructor
    · rintro ⟨hbr, rfl⟩
      refine ⟨rfl, ?_⟩
      rcases hbr with he | ⟨k, hk1, hk2, hbody⟩
      · exact Or.inl he
      · have hcw := hwr k hk1 hk2
        simp only [hcw, ↓reduceIte] at hbody
        exact Or.inr ⟨k, hk1, hk2, hbody⟩
    · rintro ⟨rfl, hbr⟩
      refine ⟨?_, rfl⟩
      rcases hbr with he | ⟨k, hk1, hk2, hbody⟩
      · exact Or.inl he
      · exact Or.inr ⟨k, hk1, hk2, by simp only [hwr k hk1 hk2, ↓reduceIte]; exact hbody⟩
  apply reaches_svc hrun hfetch
  · refine ⟨_, [], (hrel_iff _ _).mpr ⟨rfl, Or.inr ⟨1, by omega, by omega, rfl⟩⟩⟩
  · intro sRaw sve' effs hrel hvl
    rcases (hrel_iff sRaw effs).mp hrel with ⟨rfl, hbr⟩
    rcases hbr with ⟨hbud, rfl⟩ | ⟨k, hk1, hk2, rfl⟩
    · rw [wrapSvcState_eq_ret (fun _ _ => rfl), applySyscall_eq_syscallRetState_core hpc, List.append_nil]
      exact hEintr hbud sve' hvl
    · have hchunkLen : (avail.take k).length = k := List.length_take_of_le (by omega)
      have hcw := hwr k hk1 hk2
      rw [wrapSvcState_eq_ret (fun a hfr => writeBytes_cells_of_frozen s.cpu.mem _ (by rw [hchunkLen]; exact hcw) hfr),
        applySyscall_eq_syscallRetState_core hpc, List.append_nil]
      exact hRead k hk1 hk2 sve' hvl

/-- Relational pipe `read(0, buf, count)` at clean EOF (`avail` empty and `stdinQueue = []`). -/
theorem step_read_pipe_eof {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {idx : Nat} {desc : AsmCore.FdEntry}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_READ)
    (hfd : s.cpu.readReg64 Reg.x0 = 0#64)
    (hfds : s.cpu.os.fs.fds 0#64 = some desc)
    (hkind : desc.kind = .stdio) (hcanRd : desc.accMode.canRead = true)
    (hva : (s.cpu.readReg64 Reg.x1).toNat + (s.cpu.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT)
    (hpos : 0 < min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT)
    (hempty : (s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos).isEmpty = true)
    (hqueue : s.cpu.os.fs.stdinQueue = [])
    (hEintr : 0 < s.dev.eintrBudget → ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu s.cpu.mem s.cpu.os (-EINTR) sve' (pcAt (idx + 1)), s.dev.consumeEintr⟩ tr)
    (hEof : ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu s.cpu.mem s.cpu.os 0#64 sve' (pcAt (idx + 1)), s.dev⟩ tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hrel_iff : ∀ sRaw effs, vaneServerSvcRel target s sRaw effs ↔
      effs = [] ∧
      ((0 < s.dev.eintrBudget ∧
        sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os (-EINTR)),
                 dev := s.dev.consumeEintr }) ∨
       sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os 0#64),
                dev := s.dev }) := by
    intro sRaw effs
    unfold vaneServerSvcRel evalPipeReadRel
    simp only [hnr, show (SYS_READ == SYS_OPENAT) = false by decide,
      show (SYS_READ == SYS_IOCTL) = false by decide,
      show (SYS_READ == SYS_CLOSE) = false by decide,
      beq_self_eq_true, hfd, show ((0#64 : BitVec 64).truncate 32 == 0#32) = true by decide,
      hfds, hkind, hcanRd, hva, show (FdKind.stdio == FdKind.stdio) = true from rfl,
      show (min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT == 0) = false by simp; omega,
      hempty, hqueue, nextNonEmptyChunk, Mem.canWrite, Mem.allPerm,
      Bool.not_true, Bool.true_and, Bool.false_eq_true, decide_true, ↓reduceIte]
    exact ⟨fun ⟨h, rfl⟩ => ⟨rfl, h⟩, fun ⟨rfl, h⟩ => ⟨h, rfl⟩⟩
  apply reaches_svc hrun hfetch ⟨_, [], (hrel_iff _ _).mpr ⟨rfl, Or.inr rfl⟩⟩
  intro sRaw sve' effs hrel hvl
  rcases (hrel_iff sRaw effs).mp hrel with ⟨rfl, ⟨hbud, rfl⟩ | rfl⟩
  · rw [wrapSvcState_eq_ret (fun _ _ => rfl), applySyscall_eq_syscallRetState_core hpc, List.append_nil]
    exact hEintr hbud sve' hvl
  · rw [wrapSvcState_eq_ret (fun _ _ => rfl), applySyscall_eq_syscallRetState_core hpc, List.append_nil]
    exact hEof sve' hvl

/-- Relational pipe `write(1, buf, count)`. -/
theorem step_write_pipe {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {idx : Nat} {desc : AsmCore.FdEntry}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_WRITE)
    (hfd : s.cpu.readReg64 Reg.x0 = 1#64)
    (hfds : s.cpu.os.fs.fds 1#64 = some desc)
    (hkind : desc.kind = .stdio) (hcanWr : desc.accMode.canWrite = true)
    (hopen : s.cpu.os.fs.isStdioClosed 1#64 = false)
    (hva : (s.cpu.readReg64 Reg.x1).toNat + (s.cpu.readReg64 Reg.x2).toNat ≤ USER_VA_LIMIT)
    (hpos : 0 < min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT)
    (hrd : s.cpu.mem.canRead (s.cpu.readReg64 Reg.x1) (min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT) = true)
    (hEintr : 0 < s.dev.eintrBudget → ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu s.cpu.mem s.cpu.os (-EINTR) sve' (pcAt (idx + 1)), s.dev.consumeEintr⟩ tr)
    (hWrite : ∀ k, 1 ≤ k → k ≤ min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT →
      ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      let events := TraceEvent.ofBytes .stdout (s.cpu.mem.readBytes (s.cpu.readReg64 Reg.x1) k)
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu s.cpu.mem (s.cpu.os.appendTrace events) (BitVec.ofNat 64 k) sve' (pcAt (idx + 1)), s.dev⟩ tr) :
    VaneServerStepReachesTrace target done s tr := by
  let count' := min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT
  have hrel_iff : ∀ sRaw effs, vaneServerSvcRel target s sRaw effs ↔
      effs = [] ∧
      ((0 < s.dev.eintrBudget ∧
        sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os (-EINTR)),
                 dev := s.dev.consumeEintr }) ∨
       (∃ k, 1 ≤ k ∧ k ≤ count' ∧
        let events := TraceEvent.ofBytes .stdout (s.cpu.mem.readBytes (s.cpu.readReg64 Reg.x1) k)
        sRaw = { cpu := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem (s.cpu.os.appendTrace events) (BitVec.ofNat 64 k)),
                 dev := s.dev })) := by
    intro sRaw effs
    unfold vaneServerSvcRel evalPipeWriteRel
    simp only [hnr, show (SYS_WRITE == SYS_OPENAT) = false by decide,
      show (SYS_WRITE == SYS_IOCTL) = false by decide,
      show (SYS_WRITE == SYS_CLOSE) = false by decide,
      show (SYS_WRITE == SYS_READ) = false by decide,
      beq_self_eq_true, hfd, show ((1#64 : BitVec 64).truncate 32 == 1#32) = true by decide,
      hfds, hkind, hcanWr, hopen, hva, hrd, show (FdKind.stdio == FdKind.stdio) = true from rfl,
      show (min (s.cpu.readReg64 Reg.x2).toNat MAX_RW_COUNT == 0) = false by simp; omega,
      Bool.not_false, Bool.true_and, Bool.false_eq_true, decide_true, ↓reduceIte]
    exact ⟨fun ⟨h, rfl⟩ => ⟨rfl, h⟩, fun ⟨rfl, h⟩ => ⟨h, rfl⟩⟩
  apply reaches_svc hrun hfetch ⟨_, [], (hrel_iff _ _).mpr ⟨rfl, Or.inr ⟨1, by omega, by omega, rfl⟩⟩⟩
  intro sRaw sve' effs hrel hvl
  rcases (hrel_iff sRaw effs).mp hrel with ⟨rfl, ⟨hbud, rfl⟩ | ⟨k, hk1, hk2, rfl⟩⟩
  · rw [wrapSvcState_eq_ret (fun _ _ => rfl), applySyscall_eq_syscallRetState_core hpc, List.append_nil]
    exact hEintr hbud sve' hvl
  · rw [wrapSvcState_eq_ret (fun _ _ => rfl), applySyscall_eq_syscallRetState_core hpc, List.append_nil]
    exact hWrite k hk1 hk2 sve' hvl

-- ============================================================================
-- 3. Generic Shutdown Close-FDs Loop & Mapped Cleanup
-- ============================================================================

/-- Instruction fetches for the standard 8-instruction ANE descriptor close loop
    (`pcLoop .. pcLoop + 7`) shared by `Server/CloseLoop` and `Llm/StartupShutdownSyscalls`. -/
structure CloseLoopFetches (m : Arm64.Memory) (pcLoop : Nat) : Prop where
  fCmp  : baseCpuProgram.fetchMem m (pcAt pcLoop) = some (.addSubShift .W64 .SUBS .xzr .x9 (.gpr 21#5) .LSL 0)
  fBcs  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 1)) = some (.bCond .CS 0x1c#64)
  fAdd  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 2)) = some (.addSubShift .W64 .ADD .x10 (.gpr 20#5) .x9 .LSL 3)
  fLdr  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 3)) = some (.ldr .W64 .X64 false .x0 (.Offset .x10 0#64))
  fMovz : baseCpuProgram.fetchMem m (pcAt (pcLoop + 4)) = some (.moveWide .W64 .MOVZ .x8 57#16 0)
  fSvc  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 5)) = some (.system false 0#16)
  fInc  : baseCpuProgram.fetchMem m (pcAt (pcLoop + 6)) = some (.addSubImm .W64 .ADD .x9 .x9 1#12 false)
  fBack : baseCpuProgram.fetchMem m (pcAt (pcLoop + 7)) = some (.b 0xffffffffffffffe4#64)

/-- Generic ANE descriptor close loop (`pcLoop → pcLoop + 8`): closes all `rem` remaining open
    ANE fds `fdBase + j .. fdBase + loaded - 1`, preserving `mem`, `exitReg`, `os.trace`,
    `dmabufs`, `fences`, and `shm`, and appending `rem` `.aneClose` trace events. -/
theorem close_fds_loop_run {target : TaskStream.Target}
    {done : VaneState → List VaneEffect → Prop}
    {pcLoop fdBase loaded : Nat} {exitReg : BitVec 5}
    {slotFdsBase exitCode : BitVec 64}
    (hExitNe : exitReg ≠ 0#5 ∧ exitReg ≠ 8#5 ∧ exitReg ≠ 9#5 ∧ exitReg ≠ 10#5 ∧ exitReg ≠ 31#5)
    (hBound : fdBase + loaded < 2 ^ 31 ∧ 8 * loaded < 2 ^ 64)
    (rem : Nat) {j : Nat} (hsum : j + rem = loaded)
    {s : VaneState} {tr : List VaneEffect}
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt pcLoop)
    (hf : CloseLoopFetches s.cpu.mem pcLoop)
    (hx9 : s.cpu.readReg64 Reg.x9 = BitVec.ofNat 64 j)
    (hx20 : s.cpu.readReg64 (.gpr 20#5) = slotFdsBase)
    (hx21 : s.cpu.readReg64 (.gpr 21#5) = BitVec.ofNat 64 loaded)
    (hExit : s.cpu.readReg64 (.gpr exitReg) = exitCode)
    (hSlotRd : ∀ k, j ≤ k → k < loaded → s.cpu.mem.canRead (slotFdsBase + BitVec.ofNat 64 (8 * k)) 8 = true)
    (hSlotVal : ∀ k, j ≤ k → k < loaded →
      s.cpu.mem.read64 (slotFdsBase + BitVec.ofNat 64 (8 * k)) = BitVec.ofNat 64 (fdBase + k))
    (haneOpen : ∀ k, j ≤ k → k < loaded → isAneFd s.cpu.os (BitVec.ofNat 64 (fdBase + k)) = true)
    (hcont : ∀ s' tr',
      s'.cpu.status = .Running →
      s'.cpu.pc = pcAt (pcLoop + 8) →
      s'.cpu.mem = s.cpu.mem →
      s'.cpu.readReg64 (.gpr exitReg) = exitCode →
      s'.cpu.os.trace = s.cpu.os.trace →
      s'.dev.ane.dmabufs = s.dev.ane.dmabufs →
      s'.dev.ane.fences = s.dev.ane.fences →
      s'.dev.ane.shm = s.dev.ane.shm →
      (∀ fd, (∃ k, j ≤ k ∧ k < loaded ∧ fd = BitVec.ofNat 64 (fdBase + k)) → s'.dev.ane.slots fd = none) →
      (∀ fd, (∀ k, j ≤ k → k < loaded → fd ≠ BitVec.ofNat 64 (fdBase + k)) → s'.dev.ane.slots fd = s.dev.ane.slots fd) →
      (∃ extra, tr' = tr ++ extra ∧ extra.length = rem ∧ ∀ e ∈ extra, ∃ fd, e = .ane (.aneClose fd)) →
      VaneServerStepReachesTrace target done s' tr') :
    VaneServerStepReachesTrace target done s tr := by
  have hBcsDst : pcAt (pcLoop + 1) + 0x1c#64 = pcAt (pcLoop + 8) := by
    have := pcAt_add_const (pcLoop + 1) 7; simpa [Nat.add_assoc] using this
  have hBackDst : pcAt (pcLoop + 7) + 0xffffffffffffffe4#64 = pcAt pcLoop :=
    pcAt_sub_const pcLoop 7 0xffffffffffffffe4#64 (by decide)
  induction rem generalizing j s tr with
  | zero =>
    have hjeq : j = loaded := by omega
    subst hjeq
    refine step_cmpReg pcLoop .x9 (.gpr 21#5) hrun hpc hf.fCmp ?_
    refine step_bCond_true (pcLoop + 1) (pcLoop + 8) .CS 0x1c#64 hrun rfl hf.fBcs
      (by simp only [CpuState.setPC, CpuState.setPState, hx9, hx21]; exact conditionHolds_cs_true_self j)
      ?_ hBcsDst
    exact hcont _ tr hrun rfl rfl hExit rfl rfl rfl rfl (fun _ ⟨_, hk1, hk2, _⟩ => by omega) (fun _ _ => rfl)
      ⟨[], by simp, rfl, fun _ h => by cases h⟩
  | succ rem' ih =>
    have hjlt : j < loaded := by omega
    refine step_cmpReg pcLoop .x9 (.gpr 21#5) hrun hpc hf.fCmp ?_
    refine step_bCond_false (pcLoop + 1) .CS 0x1c#64 hrun rfl hf.fBcs
      (by simp only [CpuState.setPC, CpuState.setPState, hx9, hx21]; exact conditionHolds_cs_false hjlt (by omega)) ?_
    refine step_addRegLsl (pcLoop + 2) .x10 (.gpr 20#5) .x9 3 (slotFdsBase + BitVec.ofNat 64 (8 * j))
      hrun rfl hf.fAdd
      (by
        simp only [setPC_readReg64, setPState_readReg64, hx20, hx9]
        have hsh : BitVec.ofNat 64 j <<< (3 % 64) = BitVec.ofNat 64 (8 * j) := by
          apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (show j < 2 ^ 64 by omega), Nat.shiftLeft_eq]
          rw [show 2 ^ (3 % 64) = 8 by decide, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [hsh]) ?_
    refine step_ldr64 (pcLoop + 3) .x0 .x10 0#64 (slotFdsBase + BitVec.ofNat 64 (8 * j)) (BitVec.ofNat 64 (fdBase + j))
      hrun rfl hf.fLdr (by simp [readReg64_writeReg64_gpr])
      (hSlotRd j (Nat.le_refl _) hjlt) (hSlotVal j (Nat.le_refl _) hjlt) ?_ rfl
    refine step_movz (pcLoop + 4) .x8 57#16 0 SYS_CLOSE hrun rfl hf.fMovz ?_ (by decide)
    apply with_state; intro sPre hsPre
    have hPre_run : sPre.cpu.status = .Running := by rw [hsPre]; exact hrun
    have hPre_pc : sPre.cpu.pc = pcAt (pcLoop + 5) := by rw [hsPre]; rfl
    have hPre_mem : sPre.cpu.mem = s.cpu.mem := by rw [hsPre]; rfl
    have hPre_os : sPre.cpu.os = s.cpu.os := by rw [hsPre]; rfl
    have hPre_dev : sPre.dev = s.dev := by rw [hsPre]
    have hPre_x0 : sPre.cpu.readReg64 Reg.x0 = BitVec.ofNat 64 (fdBase + j) := by
      rw [hsPre]; simp [readReg64_writeReg64_gpr]
    have hFdNonneg : ((BitVec.ofNat 64 (fdBase + j)).truncate 32).slt 0#32 = false := bv64_fd_trunc_nonneg (by omega)
    have hFdZE : ((BitVec.ofNat 64 (fdBase + j)).truncate 32).zeroExtend 64 = BitVec.ofNat 64 (fdBase + j) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show fdBase + j < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show fdBase + j < 2 ^ 32 by omega)]
    refine step_close_ane (idx := pcLoop + 5) (fd := BitVec.ofNat 64 (fdBase + j)) hPre_run hPre_pc
      (by rw [hPre_pc, hPre_mem]; exact hf.fSvc)
      (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
      (by rw [hPre_x0]; exact hFdNonneg)
      (by rw [hPre_x0]; exact hFdZE)
      (hPre_os ▸ haneOpen j (Nat.le_refl _) hjlt) ?_
    intro sve' _
    apply with_state; intro sC hsC
    have hC_run : sC.cpu.status = .Running := by rw [hsC]; simp [hPre_run]
    have hC_mem : sC.cpu.mem = s.cpu.mem := by rw [hsC]; exact hPre_mem
    have hC_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 8#5 → r ≠ 10#5 →
        sC.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h8 h10 => by
      rw [hsC, hsPre]; by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
          beq_false_of_ne h0, beq_false_of_ne h8, beq_false_of_ne h10]
    refine step_addImm (pcLoop + 6) .x9 .x9 1#12 false (BitVec.ofNat 64 (j + 1)) hC_run (by rw [hsC]; rfl)
      (by rw [hC_mem]; exact hf.fInc)
      (by rw [hC_reg 9#5 (by decide) (by decide) (by decide), hx9]; apply BitVec.eq_of_toNat_eq; simp) ?_
    refine step_b (pcLoop + 7) pcLoop 0xffffffffffffffe4#64 hC_run rfl
      (by simpa [hC_mem] using hf.fBack) ?_ hBackDst
    apply with_state; intro sNext hsNext
    have hNext_mem : sNext.cpu.mem = s.cpu.mem := by rw [hsNext]; exact hC_mem
    have hNext_os : sNext.cpu.os = s.cpu.os.setFs (s.cpu.os.fs.setFd (BitVec.ofNat 64 (fdBase + j)) none) := by
      rw [hsNext, hsC]; simp [hPre_os]
    have hNext_dev : sNext.dev = s.dev.setAne (s.dev.ane.setSlot (BitVec.ofNat 64 (fdBase + j)) none) := by
      rw [hsNext, hsC, hPre_dev]
    refine ih (j := j + 1) (by omega) (by rw [hsNext]; exact hC_run) (by rw [hsNext]; rfl)
      (hNext_mem ▸ hf)
      (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
      (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hC_reg 20#5 (by decide) (by decide) (by decide), hx20])
      (by rw [hsNext]; simp [readReg64_writeReg64_gpr, hC_reg 21#5 (by decide) (by decide) (by decide), hx21])
      (by rw [hsNext]; simp [readReg64_writeReg64_gpr, beq_false_of_ne hExitNe.2.2.2.2,
            beq_false_of_ne hExitNe.2.2.1, hC_reg exitReg hExitNe.1 hExitNe.2.1 hExitNe.2.2.2.1, hExit])
      (fun k hk1 hk2 => by rw [hNext_mem]; exact hSlotRd k (by omega) hk2)
      (fun k hk1 hk2 => by rw [hNext_mem]; exact hSlotVal k (by omega) hk2)
      (fun k hk1 hk2 => by
        rw [hNext_os]; unfold isAneFd; simp only [LinuxOsState.setFs, FsState.setFd]
        have hne : BitVec.ofNat 64 (fdBase + k) ≠ BitVec.ofNat 64 (fdBase + j) :=
          bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)
        simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        exact haneOpen k (by omega) hk2) ?_
    intro s' tr' hrun' hpc' hmem' hExit' htr' hdm' hfn' hsh' hSlClosed' hSlPres' hEx'
    rcases hEx' with ⟨extra, rfl, hExLen, hExAll⟩
    refine hcont s' ((tr ++ [.ane (.aneClose (BitVec.ofNat 64 (fdBase + j)))]) ++ extra) hrun' hpc'
      (hmem'.trans hNext_mem) hExit' (by rw [htr', hNext_os]; rfl)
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
        have hne : fd ≠ BitVec.ofNat 64 (fdBase + j) := hnot j (Nat.le_refl _) hjlt
        simp [VaneDeviceState.setAne, AneDeviceState.setSlot, hne])
      ⟨.ane (.aneClose (BitVec.ofNat 64 (fdBase + j))) :: extra, by simp [List.append_assoc], by simp [hExLen], fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | hIn
    · exact ⟨_, rfl⟩
    · exact hExAll e hIn

/-- Instruction fetches for the non-loop instructions of the mapped shutdown sequence
    (`pcClean .. pcClean + 5` and `pcClean + 14 .. pcClean + 16`). -/
structure CleanupFetches (m : Arm64.Memory) (pcClean : Nat) (cfgOff : BitVec 64) (exitReg : BitVec 5) : Prop where
  fCbz     : baseCpuProgram.fetchMem m (pcAt pcClean) = some (.cbz .W64 false (.gpr 28#5) 0x14#64)
  fMovShm  : baseCpuProgram.fetchMem m (pcAt (pcClean + 1)) = some (.logicalShift .W64 .ORR .x0 .xzr (.gpr 28#5) .LSL 0)
  fLdrSz   : baseCpuProgram.fetchMem m (pcAt (pcClean + 2)) = some (.ldr .W64 .X64 false .x1 (.Offset (.gpr 19#5) cfgOff))
  fMovMun  : baseCpuProgram.fetchMem m (pcAt (pcClean + 3)) = some (.moveWide .W64 .MOVZ .x8 215#16 0)
  fMovX9   : baseCpuProgram.fetchMem m (pcAt (pcClean + 5)) = some (.moveWide .W64 .MOVZ .x9 0#16 0)
  fMovExit : baseCpuProgram.fetchMem m (pcAt (pcClean + 14)) = some (.logicalShift .W64 .ORR .x0 .xzr (.gpr exitReg) .LSL 0)
  fMovSysE : baseCpuProgram.fetchMem m (pcAt (pcClean + 15)) = some (.moveWide .W64 .MOVZ .x8 94#16 0)
  fSvcExit : baseCpuProgram.fetchMem m (pcAt (pcClean + 16)) = some (.system false 0#16)

/-- Shared mapped shutdown sequence (`pcClean → do_exit`): runs `cbz → munmap → movz x9 0 → close_loop → exit_group`,
    proving zero stdout/stderr deltas, zero load/exec deltas, balanced open/close counts, and `allAneFdsClosed`. -/
theorem cleanup_mapped_run {target : TaskStream.Target} {MemOk : Arm64.Memory → Prop}
    {pcClean fdBase numSlots shmSize : Nat} {exitReg : BitVec 5}
    {cfgBase cfgOff shmBase exitCode : BitVec 64}
    {s : VaneState} {tr : List VaneEffect}
    {osBefore : AsmCore.LinuxOsState} {trBefore : List VaneEffect}
    (hExitNe : exitReg ≠ 0#5 ∧ exitReg ≠ 1#5 ∧ exitReg ≠ 8#5 ∧ exitReg ≠ 9#5 ∧ exitReg ≠ 31#5)
    (hCodeMask : (exitCode &&& 0xff#64) = exitCode)
    (hBaseNe0 : shmBase ≠ 0#64)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt pcClean)
    (hmem0 : MemOk s.cpu.mem)
    (hFetch : ∀ m, MemOk m → CleanupFetches m pcClean cfgOff exitReg)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = cfgBase)
    (hx28 : s.cpu.readReg64 (.gpr 28#5) = shmBase)
    (hExit : s.cpu.readReg64 (.gpr exitReg) = exitCode)
    (hCfgRd : s.cpu.mem.canRead (cfgBase + cfgOff) 8 = true)
    (hCfgVal : s.cpu.mem.read64 (cfgBase + cfgOff) = BitVec.ofNat 64 shmSize)
    (hDmNone : ∀ fd, s.dev.ane.dmabufs fd = none)
    (hFnNone : ∀ fd, s.dev.ane.fences fd = none)
    (hOpenCnt : aneOpenCount tr = numSlots)
    (hCloseCnt : aneCloseCount tr = 0)
    (hSlotsOut : ∀ fd, (∀ j < numSlots, fd ≠ BitVec.ofNat 64 (fdBase + j)) → s.dev.ane.slots fd = none)
    (hTrEq : tr = trBefore)
    (hOsDelta : ∃ ev, s.cpu.os.trace = osBefore.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = [])
    (hMunmap : ∀ {done : VaneState → List VaneEffect → Prop} (sPreU : VaneState),
      sPreU.cpu.status = .Running → sPreU.cpu.pc = pcAt (pcClean + 4) →
      sPreU.cpu.mem = s.cpu.mem → sPreU.cpu.os = s.cpu.os → sPreU.dev = s.dev →
      sPreU.cpu.readReg64 Reg.x0 = shmBase →
      sPreU.cpu.readReg64 Reg.x1 = BitVec.ofNat 64 shmSize →
      sPreU.cpu.readReg64 Reg.x8 = SYS_MUNMAP →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 8#5 → sPreU.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      (∀ sU,
        sU.cpu.status = .Running → sU.cpu.pc = pcAt (pcClean + 5) →
        MemOk sU.cpu.mem → sU.cpu.mem = unmapRangeNonFrozen s.cpu.mem shmBase shmSize →
        sU.cpu.os = s.cpu.os →
        sU.dev.ane.slots = s.dev.ane.slots → sU.dev.ane.dmabufs = s.dev.ane.dmabufs → sU.dev.ane.fences = s.dev.ane.fences →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 8#5 → sU.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done sU tr) →
      VaneServerStepReachesTrace target done sPreU tr)
    (hCloseLoop : ∀ {done : VaneState → List VaneEffect → Prop} (sPreC : VaneState),
      sPreC.cpu.status = .Running → sPreC.cpu.pc = pcAt (pcClean + 6) →
      MemOk sPreC.cpu.mem → sPreC.cpu.mem = unmapRangeNonFrozen s.cpu.mem shmBase shmSize →
      sPreC.cpu.os = s.cpu.os →
      sPreC.dev.ane.slots = s.dev.ane.slots → sPreC.dev.ane.dmabufs = s.dev.ane.dmabufs → sPreC.dev.ane.fences = s.dev.ane.fences →
      sPreC.cpu.readReg64 Reg.x9 = 0#64 →
      sPreC.cpu.readReg64 (.gpr exitReg) = exitCode →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 8#5 → r ≠ 9#5 → sPreC.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      (∀ sC trC,
        sC.cpu.status = .Running → sC.cpu.pc = pcAt (pcClean + 14) →
        MemOk sC.cpu.mem → sC.cpu.readReg64 (.gpr exitReg) = exitCode →
        sC.cpu.os.trace = sPreC.cpu.os.trace →
        sC.dev.ane.dmabufs = sPreC.dev.ane.dmabufs → sC.dev.ane.fences = sPreC.dev.ane.fences →
        (∀ fd, (∃ k, 0 ≤ k ∧ k < numSlots ∧ fd = BitVec.ofNat 64 (fdBase + k)) → sC.dev.ane.slots fd = none) →
        (∀ fd, (∀ k, 0 ≤ k → k < numSlots → fd ≠ BitVec.ofNat 64 (fdBase + k)) → sC.dev.ane.slots fd = sPreC.dev.ane.slots fd) →
        (∃ extra, trC = tr ++ extra ∧ extra.length = numSlots ∧ ∀ e ∈ extra, ∃ fd, e = .ane (.aneClose fd)) →
        VaneServerStepReachesTrace target done sC trC) →
      VaneServerStepReachesTrace target done sPreC tr) :
    VaneServerStepReachesTrace target
      (fun sf trf =>
        ∃ out, ProcessTerminatedOutcome (vaneServerMachine target) sf out ∧
          out.exitCode = exitCode ∧
          out.signal = none ∧
          stdoutDelta osBefore sf.cpu.os = [] ∧
          stderrDelta osBefore sf.cpu.os = [] ∧
          aneLoadCount (trf.drop trBefore.length) = 0 ∧
          accelExecCount (trf.drop trBefore.length) = 0 ∧
          aneOpenCount trf = aneCloseCount trf ∧
          allAneFdsClosed sf.dev.ane)
      s tr := by
  have hf0 := hFetch s.cpu.mem hmem0
  refine step_cbz_false pcClean (.gpr 28#5) 0x14#64 hrun hpc hf0.fCbz (by rw [hx28]; exact hBaseNe0) ?_
  refine step_movReg (pcClean + 1) .x0 (.gpr 28#5) shmBase (by simp [hrun]) rfl hf0.fMovShm (by simp [hx28]) ?_
  refine step_ldr64 (pcClean + 2) .x1 (.gpr 19#5) cfgOff (cfgBase + cfgOff) (BitVec.ofNat 64 shmSize)
    (by simp [hrun]) rfl hf0.fLdrSz (by simp [readReg64_writeReg64_gpr, hx19]) hCfgRd hCfgVal ?_ rfl
  refine step_movz (pcClean + 3) .x8 215#16 0 SYS_MUNMAP (by simp [hrun]) rfl hf0.fMovMun ?_ (by decide)
  apply with_state; intro sPreU hsPreU
  refine hMunmap sPreU (by rw [hsPreU]; exact hrun) (by rw [hsPreU]; rfl)
    (by rw [hsPreU]; rfl) (by rw [hsPreU]; rfl) (by rw [hsPreU])
    (by rw [hsPreU]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreU]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreU]; simp [readReg64_writeReg64_gpr])
    (fun r h0 h1 h8 => by
      rw [hsPreU]; by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h8]) ?_
  intro sU hU_run hU_pc hU_memOk hU_memEq hU_os hU_slots hU_dm hU_fn hU_reg
  have hfU := hFetch sU.cpu.mem hU_memOk
  refine step_movz (pcClean + 5) .x9 0#16 0 0#64 hU_run hU_pc hfU.fMovX9 ?_ (by decide)
  apply with_state; intro sPreC hsPreC
  refine hCloseLoop sPreC (by rw [hsPreC]; exact hU_run) (by rw [hsPreC]; rfl)
    (by rw [hsPreC]; exact hU_memOk) (by rw [hsPreC]; exact hU_memEq)
    (by rw [hsPreC]; exact hU_os) (by rw [hsPreC]; exact hU_slots)
    (by rw [hsPreC]; exact hU_dm) (by rw [hsPreC]; exact hU_fn)
    (by rw [hsPreC]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreC]; simp [readReg64_writeReg64_gpr, beq_false_of_ne hExitNe.2.2.2.2,
          beq_false_of_ne hExitNe.2.2.2.1, hU_reg exitReg hExitNe.1 hExitNe.2.1 hExitNe.2.2.1, hExit])
    (fun r h0 h1 h8 h9 => by
      rw [hsPreC]; by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9, hU_reg r h0 h1 h8]) ?_
  intro sC trC hC_run hC_pc hC_memOk hC_exit hC_tr hC_dm hC_fn hC_closed hC_pres hExC
  rcases hExC with ⟨extra, rfl, hExLen, hExAll⟩
  rcases closeOnly_counts hExAll with ⟨hExOpen, hExLoad, hExExec, hExClose⟩
  have hfC := hFetch sC.cpu.mem hC_memOk
  refine step_movReg (pcClean + 14) .x0 (.gpr exitReg) exitCode hC_run hC_pc hfC.fMovExit hC_exit ?_
  refine step_movz (pcClean + 15) .x8 94#16 0 SYS_EXIT_GROUP (by simp [hC_run]) rfl hfC.fMovSysE ?_ (by decide)
  apply with_state; intro sPreE hsPreE
  refine step_exit_group (by rw [hsPreE]; exact hC_run)
    (by rw [hsPreE]; exact hfC.fSvcExit)
    (by rw [hsPreE]; simp [readReg64_writeReg64_gpr]) ?_
  intro sveE _
  rcases hOsDelta with ⟨ev, hEvTr, hEvOut, hEvErr⟩
  have hFinalTr : sPreE.cpu.os.trace = osBefore.trace ++ ev := by
    rw [hsPreE]; change sC.cpu.os.trace = _; rw [hC_tr, hsPreC]; change sU.cpu.os.trace = _; rw [hU_os, hEvTr]
  have hExitCodeEq : (sPreE.cpu.readReg64 Reg.x0 &&& 0xff#64) = exitCode := by
    rw [hsPreE]; simp [readReg64_writeReg64_gpr, hCodeMask]
  have hOutDelta : stdoutDelta osBefore sPreE.cpu.os = [] := by
    unfold stdoutDelta; rw [hFinalTr, List.drop_left]; exact hEvOut
  have hErrDelta : stderrDelta osBefore sPreE.cpu.os = [] := by
    unfold stderrDelta; rw [hFinalTr, List.drop_left]; exact hEvErr
  have hAllClosed : allAneFdsClosed sPreE.dev.ane := by
    intro fd
    have hSlotNone : sPreE.dev.ane.slots fd = none := by
      rw [hsPreE]; change sC.dev.ane.slots fd = none
      by_cases hIn : ∃ k, 0 ≤ k ∧ k < numSlots ∧ fd = BitVec.ofNat 64 (fdBase + k)
      · exact hC_closed fd hIn
      · rw [hC_pres fd (fun k hk1 hk2 heq => hIn ⟨k, hk1, hk2, heq⟩), hsPreC, hU_slots]
        exact hSlotsOut fd (fun j hj heq => hIn ⟨j, Nat.zero_le _, hj, heq⟩)
    have hDmNone' : sPreE.dev.ane.dmabufs fd = none := by
      rw [hsPreE]; change sC.dev.ane.dmabufs fd = none
      rw [hC_dm, hsPreC, hU_dm]; exact hDmNone fd
    have hFnNone' : sPreE.dev.ane.fences fd = none := by
      rw [hsPreE]; change sC.dev.ane.fences fd = none
      rw [hC_fn, hsPreC, hU_fn]; exact hFnNone fd
    exact ⟨hSlotNone, hDmNone', hFnNone'⟩
  refine ⟨ProcessOutcome.ofOsState exitCode sPreE.cpu.os,
    Or.inl ⟨exitCode, by unfold vaneServerMachine; simp [hExitCodeEq], rfl⟩,
    rfl, rfl, hOutDelta, hErrDelta,
    by rw [hTrEq, List.drop_left]; exact hExLoad,
    by rw [hTrEq, List.drop_left]; exact hExExec,
    by rw [aneOpenCount_append_core, aneCloseCount_append_core, hOpenCnt, hCloseCnt, hExOpen, hExClose, hExLen]; omega,
    hAllClosed⟩

end Vane.Proofs.Elf.Core.SyscallComb
