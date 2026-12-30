module

public import Vane.Proofs.Elf.Server.Loader
import all Vane.Proofs.Elf.Server.Layout
import Vane.Proofs.Elf.Core.StepRules

public section

/-!
# Persistent `VaneServer` Invariant & Host-Mutation Closures (`Vane.Proofs.Elf.ServerInv`)

Proves:
1. `ServerExecInv`: persistent whole-server invariant after `loaded` programs are opened and loaded
   on fds `4 .. 4 + loaded - 1` and `SHM_SLOT` (`fd 3`) is mapped at `shmBase`.
2. Inter-request host-mutation closures (`ServerExecInv.hostAppendStdin`,
   `ServerExecInv.hostSetEintrBudget`, `ServerExecInv.hostWriteShmRegion`) and `SHM_SLOT` readout
   lemmas (`readShmRegion_mapped`, `readShmSlice_mapped`, `shmUnchanged_of_readBytes`).
3. Trace-delta helpers (`stdoutBytesOfTrace_append`, `stderrBytesOfTrace_append`,
   `traceBytes_ofStdinBytes`, `traceBytes_ofStdoutBytes`, `stdoutStderrDelta_of_append`).
-/

namespace Vane.Proofs.Elf.ServerInv

open AsmCore
open AsmCore.Process
open Arm64
open Vane.Hwx
open Vane.Verify
open Vane.Sections
open Vane.UnifiedChain
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerLayout
open Vane.Proofs.Elf.ServerLoader

-- ============================================================================
-- 1. Small Simplification Helpers & `ServerExecInv`
-- ============================================================================

@[simp] theorem setPC_pstate {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (p : BitVec 64) :
    (s.setPC p).pstate = s.pstate := rfl
@[simp] theorem setPState_pstate {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (ps : PState) :
    (s.setPState ps).pstate = ps := rfl
@[simp] theorem setFs_fs (os : AsmCore.LinuxOsState) (fs : AsmCore.FsState) :
    (os.setFs fs).fs = fs := rfl
@[simp] theorem setFs_trace (os : AsmCore.LinuxOsState) (fs : AsmCore.FsState) :
    (os.setFs fs).trace = os.trace := rfl
@[simp] theorem appendTrace_fs (os : AsmCore.LinuxOsState) (ev : List AsmCore.TraceEvent) :
    (os.appendTrace ev).fs = os.fs := rfl
@[simp] theorem appendTrace_trace (os : AsmCore.LinuxOsState) (ev : List AsmCore.TraceEvent) :
    (os.appendTrace ev).trace = os.trace ++ ev := rfl

/-- Persistent whole-server execution invariant after `loaded` programs are loaded on ANE fds
    `4, 5, ..., 4 + loaded - 1` and `SHM_SLOT` (`fd 3`) is mapped at `shmBase`. -/
structure ServerExecInv {chain buf srv} (P : CompiledServerPlan chain buf srv)
    (ctx : ServerLoadedCtx P) (s : VaneState) (loaded : Nat) (shmBase : BitVec 64) : Prop where
  running : s.cpu.status = .Running
  memOk : ServerMemOk P ctx s.cpu.mem
  shmMapped : ShmMappedOk P s.cpu.mem shmBase P.L.shmLayout.totalSize
  shmState : ∃ shm, s.dev.ane.shm = some shm ∧
    shm.fd = 3#64 ∧
    shm.totalSize = P.L.shmLayout.totalSize ∧
    shm.numSlots = P.L.shmLayout.numSlots ∧
    shm.slotStride = P.L.shmLayout.slotStride ∧
    shm.mappedBase = some shmBase ∧
    shm.mappedLen = P.L.shmLayout.totalSize ∧
    shm.bytes.length = P.L.shmLayout.totalSize
  loadedLe : loaded ≤ P.L.numSlots
  x19_eq : s.cpu.readReg64 Reg.x19 = BitVec.ofNat 64 CFG_VADDR
  x20_eq : s.cpu.readReg64 Reg.x20 = srvBssAddr P.L P.L.slotFdsBssOff
  x21_eq : s.cpu.readReg64 Reg.x21 = BitVec.ofNat 64 loaded
  x23_eq : s.cpu.readReg64 Reg.x23 = srvBssAddr P.L P.L.loadArgsBssOff
  x24_eq : s.cpu.readReg64 Reg.x24 = BitVec.ofNat 64 P.L.numSlots
  x25_eq : s.cpu.readReg64 Reg.x25 = BitVec.ofNat 64 P.L.numSlots
  x28_eq : s.cpu.readReg64 Reg.x28 = shmBase
  stdioClosed0 : s.cpu.os.fs.stdioClosed = 0#3
  stdinQueueNil : s.cpu.os.fs.stdinQueue = []
  fd0 : ∃ d0, s.cpu.os.fs.fds 0#64 = some d0 ∧ d0.kind = .stdio ∧ d0.accMode.canRead = true
  fd1 : ∃ d1, s.cpu.os.fs.fds 1#64 = some d1 ∧ d1.kind = .stdio ∧ d1.accMode.canWrite = true
  fd3 : ∃ d3, s.cpu.os.fs.fds 3#64 = some d3 ∧ d3.kind = .custom SHM_SLOT_TAG
  aneOpen : ∀ j < loaded, isAneFd s.cpu.os (BitVec.ofNat 64 (4 + j)) = true
  fdsFree : ∀ n, 4 + loaded ≤ n → n < AsmCore.FsState.maxOpenFds →
    s.cpu.os.fs.fds (BitVec.ofNat 64 n) = none
  slotFdsMem : ∀ j < loaded,
    s.cpu.mem.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) = BitVec.ofNat 64 (4 + j)
  aneSlots : ∀ j (hj : j < loaded),
    let vh := chain.stageHwx[j]'(P.L.numSlots_eq ▸ Nat.lt_of_lt_of_le hj loadedLe)
    ∃ prog : AneLoadedProg,
      s.dev.ane.slots (BitVec.ofNat 64 (4 + j)) = some (some prog) ∧
      prog.hwx = vh.hwx ∧ prog.info = vh.info ∧ prog.sections = vh.sections ∧
      verifyHwxTasksWithFootprints prog.hwx prog.info true = .ok (prog.summary, prog.fps)
  dmabufsNone : s.dev.ane.dmabufs = (fun _ => none)
  fencesNone : s.dev.ane.fences = (fun _ => none)
  weightsNone : s.dev.ane.weights = none
  deviceFaultNone : s.dev.ane.deviceFault = none
  loadsTotalEq : s.dev.ane.loadsTotal = loaded

/-- Preserve `ServerExecInv` whenever memory, filesystem, `dev.ane`, and callee-saved registers
    `x19, x20, x21, x23, x24, x25, x28` are unchanged. -/
theorem serverExecInv_of_unchanged {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {s s' : VaneState} {loaded : Nat} {shmBase : BitVec 64}
    (hinv : ServerExecInv P ctx s loaded shmBase)
    (hrun' : s'.cpu.status = .Running)
    (hmem' : s'.cpu.mem = s.cpu.mem)
    (hfs' : s'.cpu.os.fs = s.cpu.os.fs)
    (hane' : s'.dev.ane = s.dev.ane)
    (hregs : ∀ r : BitVec 5,
      r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨ r = 28#5 →
      s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) :
    ServerExecInv P ctx s' loaded shmBase := {
  running := hrun'
  memOk := by rw [hmem']; exact hinv.memOk
  shmMapped := by rw [hmem']; exact hinv.shmMapped
  shmState := by rw [hane']; exact hinv.shmState
  loadedLe := hinv.loadedLe
  x19_eq := by rw [hregs 19#5 (by simp), hinv.x19_eq]
  x20_eq := by rw [hregs 20#5 (by simp), hinv.x20_eq]
  x21_eq := by rw [hregs 21#5 (by simp), hinv.x21_eq]
  x23_eq := by rw [hregs 23#5 (by simp), hinv.x23_eq]
  x24_eq := by rw [hregs 24#5 (by simp), hinv.x24_eq]
  x25_eq := by rw [hregs 25#5 (by simp), hinv.x25_eq]
  x28_eq := by rw [hregs 28#5 (by simp), hinv.x28_eq]
  stdioClosed0 := by rw [hfs']; exact hinv.stdioClosed0
  stdinQueueNil := by rw [hfs']; exact hinv.stdinQueueNil
  fd0 := by rw [hfs']; exact hinv.fd0
  fd1 := by rw [hfs']; exact hinv.fd1
  fd3 := by rw [hfs']; exact hinv.fd3
  aneOpen := fun j hj => by unfold isAneFd; rw [hfs']; exact hinv.aneOpen j hj
  fdsFree := fun n h1 h2 => by rw [hfs']; exact hinv.fdsFree n h1 h2
  slotFdsMem := fun j hj => by rw [hmem']; exact hinv.slotFdsMem j hj
  aneSlots := by rw [hane']; exact hinv.aneSlots
  dmabufsNone := by rw [hane']; exact hinv.dmabufsNone
  fencesNone := by rw [hane']; exact hinv.fencesNone
  weightsNone := by rw [hane']; exact hinv.weightsNone
  deviceFaultNone := by rw [hane']; exact hinv.deviceFaultNone
  loadsTotalEq := by rw [hane']; exact hinv.loadsTotalEq
}

/-- `unreadStdin` equals `stdin.drop stdinPos` whenever `stdinQueue = []`. -/
theorem unreadStdin_eq_drop {fs : AsmCore.FsState} (hq : fs.stdinQueue = []) :
    fs.unreadStdin = fs.stdin.drop fs.stdinPos := by
  unfold AsmCore.FsState.unreadStdin AsmCore.FsState.allStdin
  rw [hq]; simp

/-- Reading a mapped `SHM_SLOT` region under `ServerExecInv` returns the live CPU memory bytes. -/
theorem readShmRegion_mapped {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {s : VaneState} {loaded : Nat} {shmBase : BitVec 64}
    (hinv : ServerExecInv P ctx s loaded shmBase) {off len : Nat}
    (hfit : off + len ≤ P.L.shmLayout.totalSize) :
    readShmRegion s off len = some (s.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 off) len) := by
  rcases hinv.shmState with ⟨shm, hshm, _, htot, _, _, hmBase, hmLen, _⟩
  unfold readShmRegion
  have hnotgt : ¬ (off + len > shm.totalSize) := by omega
  have hle : off + len ≤ shm.mappedLen := by omega
  have hrd : s.cpu.mem.canRead (shmBase + BitVec.ofNat 64 off) len = true :=
    hinv.shmMapped.canRead_shm hfit
  simp [hshm, hnotgt, hmBase, hle, hrd]

/-- Reading a ping-pong slot slice under `ServerExecInv` returns the live CPU memory bytes. -/
theorem readShmSlice_mapped {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {s : VaneState} {loaded : Nat} {shmBase : BitVec 64}
    (hinv : ServerExecInv P ctx s loaded shmBase) {shmSlotIdx off len : Nat}
    (hslot : shmSlotIdx < P.L.shmLayout.numSlots)
    (hfit : off + len ≤ P.L.shmLayout.slotStride) :
    readShmSlice s P.L.shmLayout shmSlotIdx off len =
      some (s.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (shmSlotIdx * P.L.shmLayout.slotStride + off)) len) := by
  unfold readShmSlice
  have hwf := P.L.shmLayout_wf
  have htotLe : P.L.shmLayout.numSlots * P.L.shmLayout.slotStride ≤ P.L.shmLayout.totalSize := hwf.2.2.2.2.2.2.1
  have hmul : shmSlotIdx * P.L.shmLayout.slotStride + off + len ≤ P.L.shmLayout.totalSize := by
    have h1 : (shmSlotIdx + 1) * P.L.shmLayout.slotStride ≤ P.L.shmLayout.numSlots * P.L.shmLayout.slotStride :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega
  simp only [hslot, ↓reduceIte]
  exact readShmRegion_mapped hinv hmul

/-- Two states satisfying `ServerExecInv` with identical live SHM bytes satisfy `shmUnchanged`. -/
theorem shmUnchanged_of_readBytes {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {s0 s1 : VaneState} {loaded0 loaded1 : Nat} {shmBase : BitVec 64}
    (hinv0 : ServerExecInv P ctx s0 loaded0 shmBase)
    (hinv1 : ServerExecInv P ctx s1 loaded1 shmBase)
    (heq : ∀ off < P.L.shmLayout.totalSize,
      s1.cpu.mem.read8 (shmBase + BitVec.ofNat 64 off) = s0.cpu.mem.read8 (shmBase + BitVec.ofNat 64 off)) :
    shmUnchanged s0 s1 := by
  rcases hinv0.shmState with ⟨shm0, hshm0, _, htot0, _, _, _, _, _⟩
  unfold shmUnchanged
  rw [hshm0]; dsimp only []
  rw [htot0, readShmRegion_mapped hinv0 (by omega), readShmRegion_mapped hinv1 (by omega)]
  congr 1
  apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
  intro k hk1 _
  have hk : k < P.L.shmLayout.totalSize := by rw [readBytes_len] at hk1; exact hk1
  rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk]
  simpa using heq k hk

/-- `hostAppendStdin` preserves `ServerExecInv`. -/
theorem ServerExecInv.hostAppendStdin {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {s : VaneState} {loaded : Nat} {shmBase : BitVec 64}
    (hinv : ServerExecInv P ctx s loaded shmBase) (extra : List (BitVec 8)) :
    ServerExecInv P ctx (Vane.Spec.hostAppendStdin s extra) loaded shmBase := by
  have hEmpty : s.cpu.os.fs.stdinQueue.isEmpty = true := by rw [hinv.stdinQueueNil]; rfl
  refine {
    running := hinv.running, memOk := hinv.memOk, shmMapped := hinv.shmMapped
    shmState := hinv.shmState, loadedLe := hinv.loadedLe
    x19_eq := hinv.x19_eq, x20_eq := hinv.x20_eq, x21_eq := hinv.x21_eq
    x23_eq := hinv.x23_eq, x24_eq := hinv.x24_eq, x25_eq := hinv.x25_eq, x28_eq := hinv.x28_eq
    stdioClosed0 := by simp [Vane.Spec.hostAppendStdin, hEmpty, hinv.stdioClosed0]
    stdinQueueNil := by simp [Vane.Spec.hostAppendStdin, hinv.stdinQueueNil]
    fd0 := by simp [Vane.Spec.hostAppendStdin, hEmpty]; exact hinv.fd0
    fd1 := by simp [Vane.Spec.hostAppendStdin, hEmpty]; exact hinv.fd1
    fd3 := by simp [Vane.Spec.hostAppendStdin, hEmpty]; exact hinv.fd3
    aneOpen := fun j hj => by simpa [Vane.Spec.hostAppendStdin, isAneFd, hEmpty] using hinv.aneOpen j hj
    fdsFree := fun n h1 h2 => by simpa [Vane.Spec.hostAppendStdin, hEmpty] using hinv.fdsFree n h1 h2
    slotFdsMem := hinv.slotFdsMem, aneSlots := hinv.aneSlots
    dmabufsNone := hinv.dmabufsNone, fencesNone := hinv.fencesNone
    weightsNone := hinv.weightsNone, deviceFaultNone := hinv.deviceFaultNone
    loadsTotalEq := hinv.loadsTotalEq
  }

/-- `hostSetEintrBudget` preserves `ServerExecInv`. -/
theorem ServerExecInv.hostSetEintrBudget {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {s : VaneState} {loaded : Nat} {shmBase : BitVec 64}
    (hinv : ServerExecInv P ctx s loaded shmBase) (budget : Nat) :
    ServerExecInv P ctx (Vane.Spec.hostSetEintrBudget s budget) loaded shmBase :=
  { hinv with }

/-- Any write into `[shmBase + off, shmBase + off + bs.length)` leaves every `.bss` byte untouched. -/
theorem writeBytes_shm_bss_unchanged {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {m : Arm64.Memory} {shmBase : BitVec 64}
    (hshm : ShmMappedOk P m shmBase P.L.shmLayout.totalSize)
    {off : Nat} {bs : List (BitVec 8)} (hfit : off + bs.length ≤ P.L.shmLayout.totalSize)
    {bssOff : Nat} (hbss : bssOff < P.L.seg1MemSz) :
    (m.writeBytes (shmBase + BitVec.ofNat 64 off) bs).read8 (srvBssAddr P.L bssOff) =
      m.read8 (srvBssAddr P.L bssOff) := by
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hVa := hshm.vaLimit
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hDisj := hshm.disjBss
  apply writeBytes_read8_disjoint
  intro k hk heq
  have hL : (srvBssAddr P.L bssOff).toNat = P.L.seg1Vaddr + bssOff := by
    unfold srvBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hR : (shmBase + BitVec.ofNat 64 off + BitVec.ofNat 64 k).toNat = shmBase.toNat + off + k := by
    rw [BitVec.add_assoc, bv64_add_ofNat, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have := congrArg BitVec.toNat heq; rw [hL, hR] at this
  rcases hDisj with h1 | h2 <;> omega

/-- Any write into `[srvBssAddr P.L bssOff, + bs.length)` leaves every `SHM_SLOT` byte untouched. -/
theorem writeBytes_bss_shm_unchanged {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {m : Arm64.Memory} {shmBase : BitVec 64}
    (hshm : ShmMappedOk P m shmBase P.L.shmLayout.totalSize)
    {bssOff : Nat} {bs : List (BitVec 8)} (hfit : bssOff + bs.length ≤ P.L.seg1MemSz)
    {shmOff : Nat} (hshmOff : shmOff < P.L.shmLayout.totalSize) :
    (m.writeBytes (srvBssAddr P.L bssOff) bs).read8 (shmBase + BitVec.ofNat 64 shmOff) =
      m.read8 (shmBase + BitVec.ofNat 64 shmOff) := by
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hVa := hshm.vaLimit
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hDisj := hshm.disjBss
  apply writeBytes_read8_disjoint
  intro k hk heq
  have hL : (shmBase + BitVec.ofNat 64 shmOff).toNat = shmBase.toNat + shmOff := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hR : (srvBssAddr P.L bssOff + BitVec.ofNat 64 k).toNat = P.L.seg1Vaddr + bssOff + k := by
    rw [srvBssAddr_add]; unfold srvBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have := congrArg BitVec.toNat heq; rw [hL, hR] at this
  rcases hDisj with h1 | h2 <;> omega

/-- `hostWriteShmRegion` preserves `ServerExecInv`, `pc`, `os`, `eintrBudget`, and all `.bss` bytes. -/
theorem ServerExecInv.hostWriteShmRegion {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {s s' : VaneState} {loaded : Nat} {shmBase : BitVec 64}
    (hinv : ServerExecInv P ctx s loaded shmBase)
    {off : Nat} {data : List (BitVec 8)}
    (hwr : Vane.Spec.hostWriteShmRegion s off data = some s') :
    ServerExecInv P ctx s' loaded shmBase ∧
    s'.cpu.pc = s.cpu.pc ∧ s'.cpu.os = s.cpu.os ∧ s'.dev.eintrBudget = s.dev.eintrBudget ∧
    (∀ bssOff < P.L.seg1MemSz, s'.cpu.mem.read8 (srvBssAddr P.L bssOff) = s.cpu.mem.read8 (srvBssAddr P.L bssOff)) := by
  rcases hinv.shmState with ⟨shm, hshm, hfd, htot, hns, hstr, hmBase, hmLen, hblen⟩
  unfold Vane.Spec.hostWriteShmRegion at hwr
  rw [hshm] at hwr
  by_cases hgt : off + data.length > shm.totalSize
  · simp [hgt] at hwr
  have hfit : off + data.length ≤ P.L.shmLayout.totalSize := by omega
  have hle : off + data.length ≤ shm.mappedLen := by omega
  have hcw : s.cpu.mem.canWrite (shmBase + BitVec.ofNat 64 off) data.length = true :=
    hinv.shmMapped.canWrite_shm hfit
  simp only [hgt, ↓reduceIte, hmBase, hle, hcw, decide_true, Bool.and_self, Option.some.injEq] at hwr
  subst hwr
  have hBssEq : ∀ bssOff < P.L.seg1MemSz,
      (s.cpu.mem.writeBytes (shmBase + BitVec.ofNat 64 off) data).read8 (srvBssAddr P.L bssOff) =
        s.cpu.mem.read8 (srvBssAddr P.L bssOff) :=
    fun bssOff hbss => writeBytes_shm_bss_unchanged hinv.shmMapped hfit hbss
  have hBssEq64 : ∀ j < loaded,
      (s.cpu.mem.writeBytes (shmBase + BitVec.ofNat 64 off) data).read64
        (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) = BitVec.ofNat 64 (4 + j) := by
    intro j hj
    have hB := srvBss_bounds P; have hjLe := hinv.loadedLe
    have h8 : ∀ k < 8,
        (s.cpu.mem.writeBytes (shmBase + BitVec.ofNat 64 off) data).read8
          (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j) + BitVec.ofNat 64 k) =
          s.cpu.mem.read8 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j) + BitVec.ofNat 64 k) := by
      intro k hk; rw [srvBssAddr_add]; exact hBssEq _ (by omega)
    have hr64 : (s.cpu.mem.writeBytes (shmBase + BitVec.ofNat 64 off) data).read64
        (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) =
        s.cpu.mem.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) := by
      unfold Mem.read64
      rw [h8 0 (by omega), h8 1 (by omega), h8 2 (by omega), h8 3 (by omega),
          h8 4 (by omega), h8 5 (by omega), h8 6 (by omega), h8 7 (by omega)]
    rw [hr64]; exact hinv.slotFdsMem j hj
  have hovLen : (overwriteSlice shm.bytes off data).length = P.L.shmLayout.totalSize := by
    unfold overwriteSlice; simp [hblen]; omega
  refine ⟨{
    running := hinv.running
    memOk := hinv.memOk.writeBytes data hcw
    shmMapped := hinv.shmMapped.writeBytes data
    shmState := ⟨{ shm with bytes := overwriteSlice shm.bytes off data }, by simp [VaneDeviceState.setAne, AneDeviceState.setShm, hmBase],
      hfd, htot, hns, hstr, hmBase, hmLen, hovLen⟩
    loadedLe := hinv.loadedLe
    x19_eq := hinv.x19_eq, x20_eq := hinv.x20_eq, x21_eq := hinv.x21_eq
    x23_eq := hinv.x23_eq, x24_eq := hinv.x24_eq, x25_eq := hinv.x25_eq, x28_eq := hinv.x28_eq
    stdioClosed0 := hinv.stdioClosed0, stdinQueueNil := hinv.stdinQueueNil
    fd0 := hinv.fd0, fd1 := hinv.fd1, fd3 := hinv.fd3
    aneOpen := hinv.aneOpen, fdsFree := hinv.fdsFree
    slotFdsMem := hBssEq64, aneSlots := hinv.aneSlots
    dmabufsNone := hinv.dmabufsNone, fencesNone := hinv.fencesNone
    weightsNone := hinv.weightsNone, deviceFaultNone := hinv.deviceFaultNone
    loadsTotalEq := hinv.loadsTotalEq
  }, rfl, rfl, rfl, hBssEq⟩

-- ============================================================================
-- 2. Shared Pipe I/O Memory & OS Preservation Helpers
-- ============================================================================

private theorem writeBytes_read8_at (m : Arm64.Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (hva : bs.length < 2 ^ 64) (k : Nat) (hk : k < bs.length) :
    (m.writeBytes base bs).read8 (base + BitVec.ofNat 64 k) = bs[k]'hk := by
  induction bs generalizing m base k with
  | nil => simp at hk
  | cons b rest ih =>
    simp only [Mem.writeBytes]
    cases k with
    | zero =>
      simp only [BitVec.add_zero, List.getElem_cons_zero]
      rw [writeBytes_read8_disjoint]
      · exact write8_read8_self m base b
      · intro j hj heq
        have hlt : j + 1 < 2 ^ 64 := by simp at hva; omega
        have hsub : base + 1#64 + BitVec.ofNat 64 j - base = BitVec.ofNat 64 (j + 1) := by
          rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat,
            BitVec.add_comm base, BitVec.add_sub_cancel]; congr 1; omega
        have h0 := congrArg (· - base) heq
        rw [BitVec.sub_self, hsub] at h0
        have := congrArg BitVec.toNat h0
        simp [Nat.mod_eq_of_lt hlt] at this
    | succ k' =>
      have hadd : base + BitVec.ofNat 64 (k' + 1) = base + 1#64 + BitVec.ofNat 64 k' := by
        rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
        congr 1; exact congrArg (BitVec.ofNat 64) (Nat.add_comm k' 1)
      rw [hadd]
      exact ih (m.write8 base b) (base + 1#64) (by simp at hva; omega) k' (by simp at hk; exact hk)

theorem writeBytes_readBytes_eq (m : Arm64.Memory) (base : BitVec 64) (bs : List (BitVec 8))
    (hva : bs.length < 2 ^ 64) :
    (m.writeBytes base bs).readBytes base bs.length = bs := by
  apply List.ext_getElem (readBytes_len _ _ _)
  intro k hk1 hk2
  rw [readBytes_getElem _ _ _ k hk2]
  exact writeBytes_read8_at m base bs hva k hk2

theorem readBytes_append_split (m : Arm64.Memory) (base : BitVec 64) (a b : Nat) :
    m.readBytes base (a + b) = m.readBytes base a ++ m.readBytes (base + BitVec.ofNat 64 a) b := by
  apply List.ext_getElem (by simp [readBytes_len])
  intro k hk1 _
  have hk : k < a + b := by rw [readBytes_len] at hk1; exact hk1
  rw [readBytes_getElem _ _ _ k hk]
  by_cases hlt : k < a
  · rw [List.getElem_append_left (by rw [readBytes_len]; exact hlt), readBytes_getElem _ _ _ k hlt]
  · have hlenA : (m.readBytes base a).length = a := readBytes_len m base a
    have hge : (m.readBytes base a).length ≤ k := by omega
    rw [List.getElem_append_right hge]
    simp only [hlenA]
    rw [readBytes_getElem _ _ _ (k - a) (by omega), BitVec.add_assoc, bv64_add_ofNat,
      show a + (k - a) = k by omega]

theorem serverExecInv_after_reqBuf_write {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {s s' : VaneState} {loaded : Nat} {shmBase : BitVec 64}
    (hinv : ServerExecInv P ctx s loaded shmBase)
    {off : Nat} {chunk : List (BitVec 8)} {desc : AsmCore.FdEntry} {newPos : Nat}
    (hfit : off + chunk.length ≤ 64)
    (hrun' : s'.cpu.status = .Running)
    (hmem' : s'.cpu.mem = s.cpu.mem.writeBytes (srvBssAddr P.L (P.L.reqBufBssOff + off)) chunk)
    (hos' : s'.cpu.os = (s.cpu.os.setFs ({ s.cpu.os.fs with stdinPos := newPos }.setFd 0#64 (some { desc with offset := newPos }))).appendTrace (TraceEvent.ofStdinBytes chunk))
    (hdev' : s'.dev = s.dev)
    (hdk : desc.kind = .stdio) (hcr : desc.accMode.canRead = true)
    (hregs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨ r = 28#5 →
      s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) :
    ServerExecInv P ctx s' loaded shmBase := by
  have hB := srvBss_bounds P
  have hcw : s.cpu.mem.canWrite (srvBssAddr P.L (P.L.reqBufBssOff + off)) chunk.length = true :=
    hinv.memOk.canWrite_bss (by omega)
  have hSlotDisj : ∀ j < loaded, ∀ k < 8,
      (s.cpu.mem.writeBytes (srvBssAddr P.L (P.L.reqBufBssOff + off)) chunk).read8
        (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j) + BitVec.ofNat 64 k) =
        s.cpu.mem.read8 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j) + BitVec.ofNat 64 k) := by
    intro j hj k hk
    have hjLe := hinv.loadedLe; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
    apply writeBytes_read8_disjoint
    intro idx hidx heq
    rw [srvBssAddr_add, srvBssAddr_add] at heq
    have := congrArg BitVec.toNat heq; unfold srvBssAddr at this
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
    omega
  refine {
    running := hrun'
    memOk := by rw [hmem']; exact hinv.memOk.writeBytes chunk hcw
    shmMapped := by rw [hmem']; exact hinv.shmMapped.writeBytes chunk
    shmState := by rw [hdev']; exact hinv.shmState
    loadedLe := hinv.loadedLe
    x19_eq := by rw [hregs 19#5 (by simp), hinv.x19_eq]
    x20_eq := by rw [hregs 20#5 (by simp), hinv.x20_eq]
    x21_eq := by rw [hregs 21#5 (by simp), hinv.x21_eq]
    x23_eq := by rw [hregs 23#5 (by simp), hinv.x23_eq]
    x24_eq := by rw [hregs 24#5 (by simp), hinv.x24_eq]
    x25_eq := by rw [hregs 25#5 (by simp), hinv.x25_eq]
    x28_eq := by rw [hregs 28#5 (by simp), hinv.x28_eq]
    stdioClosed0 := by rw [hos']; simp [FsState.setFd, hinv.stdioClosed0]
    stdinQueueNil := by rw [hos']; simp [FsState.setFd, hinv.stdinQueueNil]
    fd0 := by rw [hos']; exact ⟨{ desc with offset := newPos }, by simp [setFd_fds_eq], hdk, hcr⟩
    fd1 := by rw [hos']; rcases hinv.fd1 with ⟨d1, hd1, h1, h2⟩; exact ⟨d1, by simp [setFd_fds_eq, hd1], h1, h2⟩
    fd3 := by rw [hos']; rcases hinv.fd3 with ⟨d3, hd3, h3⟩; exact ⟨d3, by simp [setFd_fds_eq, hd3], h3⟩
    aneOpen := fun j hj => by
      have hjLe := hinv.loadedLe; have hSlotsLe := P.L.numSlots_le
      have hSlotsVal : MAX_SERVER_PROGRAM_SLOTS = 1020 := rfl
      have hne : BitVec.ofNat 64 (4 + j) ≠ 0#64 :=
        bss_addr_ne_of_disjoint (a := 4 + j) (b := 0) (by omega) (by omega) (by decide)
      rw [hos']; unfold isAneFd
      simp only [appendTrace_fs, setFs_fs, setFd_fds_eq, beq_false_of_ne hne]
      exact hinv.aneOpen j hj
    fdsFree := fun n h1 h2 => by
      have hMax : AsmCore.FsState.maxOpenFds = 1024 := rfl
      have hne : BitVec.ofNat 64 n ≠ 0#64 :=
        bss_addr_ne_of_disjoint (a := n) (b := 0) (by omega) (by omega) (by decide)
      rw [hos']; simp only [appendTrace_fs, setFs_fs, setFd_fds_eq, beq_false_of_ne hne]
      exact hinv.fdsFree n h1 h2
    slotFdsMem := fun j hj => by
      rw [hmem']; unfold Mem.read64
      rw [hSlotDisj j hj 0 (by omega), hSlotDisj j hj 1 (by omega), hSlotDisj j hj 2 (by omega),
          hSlotDisj j hj 3 (by omega), hSlotDisj j hj 4 (by omega), hSlotDisj j hj 5 (by omega),
          hSlotDisj j hj 6 (by omega), hSlotDisj j hj 7 (by omega)]
      exact hinv.slotFdsMem j hj
    aneSlots := by rw [hdev']; exact hinv.aneSlots
    dmabufsNone := by rw [hdev']; exact hinv.dmabufsNone
    fencesNone := by rw [hdev']; exact hinv.fencesNone
    weightsNone := by rw [hdev']; exact hinv.weightsNone
    deviceFaultNone := by rw [hdev']; exact hinv.deviceFaultNone
    loadsTotalEq := by rw [hdev']; exact hinv.loadsTotalEq
  }

/-- `stdoutBytesOfTrace` distributes over list append. -/
theorem stdoutBytesOfTrace_append (a b : List AsmCore.TraceEvent) :
    stdoutBytesOfTrace (a ++ b) = stdoutBytesOfTrace a ++ stdoutBytesOfTrace b :=
  List.filterMap_append

/-- `stderrBytesOfTrace` distributes over list append. -/
theorem stderrBytesOfTrace_append (a b : List AsmCore.TraceEvent) :
    stderrBytesOfTrace (a ++ b) = stderrBytesOfTrace a ++ stderrBytesOfTrace b :=
  List.filterMap_append

/-- Stdin trace events emit zero `stdout` and `stderr` bytes. -/
theorem traceBytes_ofStdinBytes (bs : List (BitVec 8)) :
    stdoutBytesOfTrace (TraceEvent.ofStdinBytes bs) = [] ∧
    stderrBytesOfTrace (TraceEvent.ofStdinBytes bs) = [] := by
  constructor
  · induction bs with | nil => rfl | cons _ _ _ => simp [TraceEvent.ofStdinBytes, stdoutBytesOfTrace]
  · induction bs with | nil => rfl | cons _ _ _ => simp [TraceEvent.ofStdinBytes, stderrBytesOfTrace]

/-- Stdout trace events emit exact `bs` on `stdout` and zero bytes on `stderr`. -/
theorem traceBytes_ofStdoutBytes (bs : List (BitVec 8)) :
    stdoutBytesOfTrace (TraceEvent.ofBytes .stdout bs) = bs ∧
    stderrBytesOfTrace (TraceEvent.ofBytes .stdout bs) = [] := by
  constructor
  · induction bs with | nil => rfl | cons _ _ ih => simpa [TraceEvent.ofBytes, stdoutBytesOfTrace] using ih
  · induction bs with | nil => rfl | cons _ _ _ => simp [TraceEvent.ofBytes, stderrBytesOfTrace]

/-- Exact `stdoutDelta` / `stderrDelta` when `after.trace = before.trace ++ ev`. -/
theorem stdoutStderrDelta_of_append {before after : AsmCore.LinuxOsState} {ev : List AsmCore.TraceEvent}
    (h : after.trace = before.trace ++ ev) :
    stdoutDelta before after = stdoutBytesOfTrace ev ∧
    stderrDelta before after = stderrBytesOfTrace ev := by
  unfold stdoutDelta stderrDelta
  rw [h, List.drop_left]
  exact ⟨rfl, rfl⟩

end Vane.Proofs.Elf.ServerInv
