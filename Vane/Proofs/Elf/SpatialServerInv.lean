module

public import Vane.Proofs.Elf.SpatialServerLoader
public import Vane.Proofs.Elf.StepRules
import all Vane.Proofs.Elf.SpatialServerLayout
import all Vane.Elf.ServerEmit
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.ServerInv

public section

/-!
# Spatial-Tile `VaneServer` Invariant & Host-Mutation Closures (`Vane.Proofs.Elf.SpatialServerInv`)

Defines:
1. `SpatialExecInv`: persistent whole-server execution invariant after `loaded` programs are
   loaded on ANE fds `4 .. 4 + loaded - 1` and `SHM_SLOT` (`fd 3`) is mapped at `shmBase`.
2. `SpatialServerInv`: persistent request-loop invariant at `req_loop` (`pcAt 56`), plus
   host-environment closure lemmas (Clause 0a/0b/0c).
3. `step_sp_munmap_shm`: `munmap(shmBase, shmSize)` preserving `SpatialMemOk` (all other
   syscalls reuse `Vane.Proofs.Elf.ServerSyscalls` directly).
-/

namespace Vane.Proofs.Elf.SpatialServerInv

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
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.SpatialServerLayout
open Vane.Proofs.Elf.SpatialServerLoader

-- ============================================================================
-- 1. `SpatialExecInv` & Preservation Lemmas
-- ============================================================================

/-- Persistent spatial-tile server execution invariant after `loaded` programs are loaded on ANE
    fds `4 .. 4 + loaded - 1` and `SHM_SLOT` (`fd 3`) is mapped at `shmBase`. -/
structure SpatialExecInv {chain vt buf srv} (P : SpatialServerPlan chain vt buf srv)
    (ctx : SpatialLoadedCtx P) (s : VaneState) (loaded : Nat) (shmBase : BitVec 64) : Prop where
  running : s.cpu.status = .Running
  memOk : SpatialMemOk P ctx s.cpu.mem
  shmMapped : SpatialShmMappedOk P s.cpu.mem shmBase P.L.shmLayout.totalSize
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
  x20_eq : s.cpu.readReg64 Reg.x20 = spBssAddr P.L P.L.slotFdsBssOff
  x21_eq : s.cpu.readReg64 Reg.x21 = BitVec.ofNat 64 loaded
  x23_eq : s.cpu.readReg64 Reg.x23 = spBssAddr P.L P.L.loadArgsBssOff
  x24_eq : s.cpu.readReg64 Reg.x24 = BitVec.ofNat 64 P.L.numSlots
  x25_eq : s.cpu.readReg64 Reg.x25 = BitVec.ofNat 64 P.L.tileSteps.length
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
    s.cpu.mem.read64 (spBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) = BitVec.ofNat 64 (4 + j)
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

theorem spatialExecInv_of_unchanged {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {s s' : VaneState} {loaded : Nat} {shmBase : BitVec 64}
    (hinv : SpatialExecInv P ctx s loaded shmBase)
    (hrun' : s'.cpu.status = .Running)
    (hmem' : s'.cpu.mem = s.cpu.mem)
    (hfs' : s'.cpu.os.fs = s.cpu.os.fs)
    (hane' : s'.dev.ane = s.dev.ane)
    (hregs : ∀ r : BitVec 5,
      r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨ r = 28#5 →
      s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) :
    SpatialExecInv P ctx s' loaded shmBase := {
  running := hrun'
  memOk := hmem' ▸ hinv.memOk
  shmMapped := hmem' ▸ hinv.shmMapped
  shmState := hane' ▸ hinv.shmState
  loadedLe := hinv.loadedLe
  x19_eq := by rw [hregs 19#5 (by simp), hinv.x19_eq]
  x20_eq := by rw [hregs 20#5 (by simp), hinv.x20_eq]
  x21_eq := by rw [hregs 21#5 (by simp), hinv.x21_eq]
  x23_eq := by rw [hregs 23#5 (by simp), hinv.x23_eq]
  x24_eq := by rw [hregs 24#5 (by simp), hinv.x24_eq]
  x25_eq := by rw [hregs 25#5 (by simp), hinv.x25_eq]
  x28_eq := by rw [hregs 28#5 (by simp), hinv.x28_eq]
  stdioClosed0 := hfs' ▸ hinv.stdioClosed0
  stdinQueueNil := hfs' ▸ hinv.stdinQueueNil
  fd0 := hfs' ▸ hinv.fd0
  fd1 := hfs' ▸ hinv.fd1
  fd3 := hfs' ▸ hinv.fd3
  aneOpen := fun j hj => by unfold isAneFd; rw [hfs']; exact hinv.aneOpen j hj
  fdsFree := fun n h1 h2 => by rw [hfs']; exact hinv.fdsFree n h1 h2
  slotFdsMem := fun j hj => by rw [hmem']; exact hinv.slotFdsMem j hj
  aneSlots := hane' ▸ hinv.aneSlots
  dmabufsNone := hane' ▸ hinv.dmabufsNone
  fencesNone := hane' ▸ hinv.fencesNone
  weightsNone := hane' ▸ hinv.weightsNone
  deviceFaultNone := hane' ▸ hinv.deviceFaultNone
  loadsTotalEq := hane' ▸ hinv.loadsTotalEq
}

theorem spatialExecInv_of_mem_change {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {s s' : VaneState} {loaded : Nat} {shmBase : BitVec 64}
    (hInv : SpatialExecInv P ctx s loaded shmBase)
    (hrun : s'.cpu.status = .Running)
    (hmem : SpatialMemOk P ctx s'.cpu.mem)
    (hshm : SpatialShmMappedOk P s'.cpu.mem shmBase P.L.shmLayout.totalSize)
    (hfds : ∀ k < loaded, s'.cpu.mem.read64 (spBssAddr P.L (P.L.slotFdsBssOff + 8 * k)) = BitVec.ofNat 64 (4 + k))
    (hos : s'.cpu.os = s.cpu.os) (hdev : s'.dev = s.dev)
    (hreg : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨ r = 28#5 →
      s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) :
    SpatialExecInv P ctx s' loaded shmBase := {
  running := hrun, memOk := hmem, shmMapped := hshm, slotFdsMem := hfds
  shmState := hdev ▸ hInv.shmState, loadedLe := hInv.loadedLe
  x19_eq := (hreg 19#5 (by simp)).trans hInv.x19_eq
  x20_eq := (hreg 20#5 (by simp)).trans hInv.x20_eq
  x21_eq := (hreg 21#5 (by simp)).trans hInv.x21_eq
  x23_eq := (hreg 23#5 (by simp)).trans hInv.x23_eq
  x24_eq := (hreg 24#5 (by simp)).trans hInv.x24_eq
  x25_eq := (hreg 25#5 (by simp)).trans hInv.x25_eq
  x28_eq := (hreg 28#5 (by simp)).trans hInv.x28_eq
  stdioClosed0 := hos ▸ hInv.stdioClosed0, stdinQueueNil := hos ▸ hInv.stdinQueueNil
  fd0 := hos ▸ hInv.fd0, fd1 := hos ▸ hInv.fd1, fd3 := hos ▸ hInv.fd3
  aneOpen := hos ▸ hInv.aneOpen, fdsFree := hos ▸ hInv.fdsFree
  aneSlots := hdev ▸ hInv.aneSlots, dmabufsNone := hdev ▸ hInv.dmabufsNone
  fencesNone := hdev ▸ hInv.fencesNone, weightsNone := hdev ▸ hInv.weightsNone
  deviceFaultNone := hdev ▸ hInv.deviceFaultNone, loadsTotalEq := hdev ▸ hInv.loadsTotalEq
}

-- ============================================================================
-- 2. SHM / BSS Disjointness, Readout, & Host-Mutation Closures
-- ============================================================================

theorem spShmLayout_fields {chain vt buf srv} (P : SpatialServerPlan chain vt buf srv) :
    P.L.shmLayout.numSlots = 2 ∧
    P.L.shmLayout.inOffset = 0 ∧
    P.L.shmLayout.inBytes = P.L.totalInputBytes ∧
    P.L.shmLayout.outBytes = P.L.totalOutputBytes := by
  rw [P.shmLayout_mk]; unfold mkSpatialShmSlotLayout SPATIAL_NUM_SHM_SLOTS; exact ⟨rfl, rfl, rfl, rfl⟩

theorem sp_shm_bss_addr_ne {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {m : Arm64.Memory} {shmBase : BitVec 64}
    (hshm : SpatialShmMappedOk P m shmBase P.L.shmLayout.totalSize)
    {shmOff bssOff : Nat} (hso : shmOff < P.L.shmLayout.totalSize) (hbo : bssOff < P.L.seg1MemSz) :
    shmBase + BitVec.ofNat 64 shmOff ≠ spBssAddr P.L bssOff := by
  have hLim := hshm.vaLimit; have hMax := P.L.userEnd_le
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  intro heq
  have ht := congrArg BitVec.toNat heq
  unfold spBssAddr at ht
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
  rcases hshm.disjBss with h1 | h2 <;> omega

theorem sp_readShmRegion_mapped {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {s : VaneState} {loaded : Nat} {shmBase : BitVec 64}
    (hinv : SpatialExecInv P ctx s loaded shmBase) {off len : Nat}
    (hfit : off + len ≤ P.L.shmLayout.totalSize) :
    readShmRegion s off len = some (s.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 off) len) := by
  rcases hinv.shmState with ⟨shm, hshm, _, htot, _, _, hmBase, hmLen, _⟩
  unfold readShmRegion
  have hnotgt : ¬ (off + len > shm.totalSize) := by omega
  have hle : off + len ≤ shm.mappedLen := by omega
  have hrd : s.cpu.mem.canRead (shmBase + BitVec.ofNat 64 off) len = true :=
    hinv.shmMapped.canRead_shm hfit
  simp [hshm, hnotgt, hmBase, hle, hrd]

theorem sp_readShmSlice_mapped {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {s : VaneState} {loaded : Nat} {shmBase : BitVec 64}
    (hinv : SpatialExecInv P ctx s loaded shmBase) {shmSlotIdx off len : Nat}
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
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  simp only [hslot, ↓reduceIte]
  exact sp_readShmRegion_mapped hinv hmul

theorem sp_shmUnchanged_of_readBytes {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {s0 s1 : VaneState} {loaded0 loaded1 : Nat} {shmBase : BitVec 64}
    (hinv0 : SpatialExecInv P ctx s0 loaded0 shmBase)
    (hinv1 : SpatialExecInv P ctx s1 loaded1 shmBase)
    (heq : ∀ off < P.L.shmLayout.totalSize,
      s1.cpu.mem.read8 (shmBase + BitVec.ofNat 64 off) = s0.cpu.mem.read8 (shmBase + BitVec.ofNat 64 off)) :
    shmUnchanged s0 s1 := by
  rcases hinv0.shmState with ⟨shm0, hshm0, _, htot0, _, _, _, _, _⟩
  unfold shmUnchanged
  rw [hshm0]; dsimp only []
  rw [htot0, sp_readShmRegion_mapped hinv0 (by omega), sp_readShmRegion_mapped hinv1 (by omega)]
  congr 1
  apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
  intro k hk1 _
  have hk : k < P.L.shmLayout.totalSize := by rw [readBytes_len] at hk1; exact hk1
  rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk]
  simpa using heq k hk

theorem sp_shmUnchanged_trans {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {s0 s1 s2 : VaneState} {l0 l1 : Nat} {shmBase : BitVec 64}
    (h0 : SpatialExecInv P ctx s0 l0 shmBase)
    (h1 : SpatialExecInv P ctx s1 l1 shmBase)
    (hu01 : shmUnchanged s0 s1) (hu12 : shmUnchanged s1 s2) :
    shmUnchanged s0 s2 := by
  rcases h0.shmState with ⟨shm0, hshm0, _, htot0, _, _, _, _, _⟩
  rcases h1.shmState with ⟨shm1, hshm1, _, htot1, _, _, _, _, _⟩
  unfold shmUnchanged at hu01 hu12 ⊢
  rw [hshm0] at hu01 ⊢; dsimp only [] at hu01 ⊢; rw [htot0] at hu01 ⊢
  rw [hshm1] at hu12; dsimp only [] at hu12; rw [htot1] at hu12
  exact hu12.trans hu01

theorem sp_readShmSlice_eq_of_shmUnchanged {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {s0 s1 : VaneState} {shmBase : BitVec 64}
    (h0 : SpatialExecInv P ctx s0 P.L.numSlots shmBase)
    (h1 : SpatialExecInv P ctx s1 P.L.numSlots shmBase)
    (hu : shmUnchanged s0 s1)
    {shmSlotIdx off len : Nat} (hslot : shmSlotIdx < P.L.shmLayout.numSlots)
    (hfit : off + len ≤ P.L.shmLayout.slotStride) :
    readShmSlice s1 P.L.shmLayout shmSlotIdx off len = readShmSlice s0 P.L.shmLayout shmSlotIdx off len := by
  rcases h0.shmState with ⟨shm0, hshm0, _, htot0, _, _, _, _, _⟩
  unfold shmUnchanged at hu
  rw [hshm0] at hu; dsimp only [] at hu
  rw [htot0, sp_readShmRegion_mapped h0 (by omega), sp_readShmRegion_mapped h1 (by omega),
      Option.some.injEq] at hu
  rw [sp_readShmSlice_mapped h0 hslot hfit, sp_readShmSlice_mapped h1 hslot hfit]
  congr 1
  have hwf := P.L.shmLayout_wf
  have htotLe := hwf.2.2.2.2.2.2.1
  have hmul : shmSlotIdx * P.L.shmLayout.slotStride + off + len ≤ P.L.shmLayout.totalSize := by
    have h1' : (shmSlotIdx + 1) * P.L.shmLayout.slotStride ≤ P.L.shmLayout.numSlots * P.L.shmLayout.slotStride :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1'; omega
  apply readBytes_eq_of_read8; intro k hk
  have hget := congrArg (fun l => l[shmSlotIdx * P.L.shmLayout.slotStride + off + k]?) hu
  rw [List.getElem?_eq_getElem (by rw [readBytes_len]; omega),
      List.getElem?_eq_getElem (by rw [readBytes_len]; omega), Option.some.injEq,
      readBytes_getElem _ _ _ _ (by omega), readBytes_getElem _ _ _ _ (by omega)] at hget
  simpa [bv64_add_add_ofNat] using hget

theorem sp_otherShmSlotsUnchanged_of_shmUnchanged {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {s0 s1 : VaneState} {shmBase : BitVec 64}
    (h0 : SpatialExecInv P ctx s0 P.L.numSlots shmBase)
    (h1 : SpatialExecInv P ctx s1 P.L.numSlots shmBase)
    (hu : shmUnchanged s0 s1) (activeSlot : Nat) :
    otherShmSlotsUnchanged s0 s1 P.L.shmLayout activeSlot :=
  fun j hj _ => sp_readShmSlice_eq_of_shmUnchanged h0 h1 hu hj (by omega)

theorem SpatialExecInv.hostAppendStdin {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {s : VaneState} {loaded : Nat} {shmBase : BitVec 64}
    (hinv : SpatialExecInv P ctx s loaded shmBase) (extra : List (BitVec 8)) :
    SpatialExecInv P ctx (Vane.Spec.hostAppendStdin s extra) loaded shmBase := by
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

theorem SpatialExecInv.hostSetEintrBudget {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {s : VaneState} {loaded : Nat} {shmBase : BitVec 64}
    (hinv : SpatialExecInv P ctx s loaded shmBase) (budget : Nat) :
    SpatialExecInv P ctx (Vane.Spec.hostSetEintrBudget s budget) loaded shmBase :=
  { hinv with }

theorem sp_writeBytes_shm_bss_unchanged {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {m : Arm64.Memory} {shmBase : BitVec 64}
    (hshm : SpatialShmMappedOk P m shmBase P.L.shmLayout.totalSize)
    {off : Nat} {bs : List (BitVec 8)} (hfit : off + bs.length ≤ P.L.shmLayout.totalSize)
    {bssOff : Nat} (hbss : bssOff < P.L.seg1MemSz) :
    (m.writeBytes (shmBase + BitVec.ofNat 64 off) bs).read8 (spBssAddr P.L bssOff) =
      m.read8 (spBssAddr P.L bssOff) := by
  apply writeBytes_read8_disjoint
  intro k hk heq
  rw [BitVec.add_assoc, bv64_add_ofNat] at heq
  exact sp_shm_bss_addr_ne hshm (by omega) hbss heq.symm

theorem sp_writeBytes_bss_shm_unchanged {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {m : Arm64.Memory} {shmBase : BitVec 64}
    (hshm : SpatialShmMappedOk P m shmBase P.L.shmLayout.totalSize)
    {bssOff : Nat} {bs : List (BitVec 8)} (hfit : bssOff + bs.length ≤ P.L.seg1MemSz)
    {shmOff : Nat} (hshmOff : shmOff < P.L.shmLayout.totalSize) :
    (m.writeBytes (spBssAddr P.L bssOff) bs).read8 (shmBase + BitVec.ofNat 64 shmOff) =
      m.read8 (shmBase + BitVec.ofNat 64 shmOff) := by
  apply writeBytes_read8_disjoint
  intro k hk heq
  rw [spBssAddr_add] at heq
  exact sp_shm_bss_addr_ne hshm hshmOff (by omega) heq

theorem SpatialExecInv.hostWriteShmRegion {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {s s' : VaneState} {loaded : Nat} {shmBase : BitVec 64}
    (hinv : SpatialExecInv P ctx s loaded shmBase)
    {off : Nat} {data : List (BitVec 8)}
    (hwr : Vane.Spec.hostWriteShmRegion s off data = some s') :
    SpatialExecInv P ctx s' loaded shmBase ∧
    s'.cpu.pc = s.cpu.pc ∧ s'.cpu.os = s.cpu.os ∧ s'.dev.eintrBudget = s.dev.eintrBudget ∧
    s'.dev.ane.slots = s.dev.ane.slots := by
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
  have hBssEq64 : ∀ j < loaded,
      (s.cpu.mem.writeBytes (shmBase + BitVec.ofNat 64 off) data).read64
        (spBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) = BitVec.ofNat 64 (4 + j) := by
    intro j hj
    have hB := spBss_bounds P; have hjLe := hinv.loadedLe
    rw [← hinv.slotFdsMem j hj]
    apply read64_eq_of_read8; intro k hk
    rw [spBssAddr_add]
    exact sp_writeBytes_shm_bss_unchanged hinv.shmMapped hfit (by omega)
  have hovLen : (overwriteSlice shm.bytes off data).length = P.L.shmLayout.totalSize := by
    unfold overwriteSlice; simp [hblen]; omega
  refine ⟨{
    running := hinv.running
    memOk := hinv.memOk.writeBytes data hcw
    shmMapped := hinv.shmMapped.writeBytes data
    shmState := ⟨{ shm with bytes := overwriteSlice shm.bytes off data },
      by simp [VaneDeviceState.setAne, AneDeviceState.setShm, hmBase],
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
  }, rfl, rfl, rfl, rfl⟩

theorem spatialExecInv_after_reqBuf_write {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {s s' : VaneState} {loaded : Nat} {shmBase : BitVec 64}
    (hinv : SpatialExecInv P ctx s loaded shmBase)
    {off : Nat} {chunk : List (BitVec 8)} {desc : AsmCore.FdEntry} {newPos : Nat}
    (hfit : off + chunk.length ≤ 64)
    (hrun' : s'.cpu.status = .Running)
    (hmem' : s'.cpu.mem = s.cpu.mem.writeBytes (spBssAddr P.L (P.L.reqBufBssOff + off)) chunk)
    (hos' : s'.cpu.os = (s.cpu.os.setFs ({ s.cpu.os.fs with stdinPos := newPos }.setFd 0#64 (some { desc with offset := newPos }))).appendTrace (TraceEvent.ofStdinBytes chunk))
    (hdev' : s'.dev = s.dev)
    (hdk : desc.kind = .stdio) (hcr : desc.accMode.canRead = true)
    (hregs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨ r = 28#5 →
      s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) :
    SpatialExecInv P ctx s' loaded shmBase := by
  have hB := spBss_bounds P; have hjLe := hinv.loadedLe
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hcw : s.cpu.mem.canWrite (spBssAddr P.L (P.L.reqBufBssOff + off)) chunk.length = true :=
    hinv.memOk.canWrite_bss (by omega)
  refine {
    running := hrun'
    memOk := hmem' ▸ hinv.memOk.writeBytes chunk hcw
    shmMapped := hmem' ▸ hinv.shmMapped.writeBytes chunk
    shmState := hdev' ▸ hinv.shmState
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
      have hSlotsLe := P.L.numSlots_le; have hSlotsVal : MAX_SERVER_PROGRAM_SLOTS = 1020 := rfl
      have hne : BitVec.ofNat 64 (4 + j) ≠ 0#64 :=
        bss_addr_ne_of_disjoint (a := 4 + j) (b := 0) (by omega) (by omega) (by decide)
      rw [hos']; unfold isAneFd
      simp only [appendTrace_fs, setFs_fs, setFd_fds_eq, beq_false_of_ne hne]
      exact hinv.aneOpen j hj
    fdsFree := fun n h1 h2 => by
      have hMaxF : AsmCore.FsState.maxOpenFds = 1024 := rfl
      have hne : BitVec.ofNat 64 n ≠ 0#64 :=
        bss_addr_ne_of_disjoint (a := n) (b := 0) (by omega) (by omega) (by decide)
      rw [hos']; simp only [appendTrace_fs, setFs_fs, setFd_fds_eq, beq_false_of_ne hne]
      exact hinv.fdsFree n h1 h2
    slotFdsMem := fun j hj => by
      rw [hmem', ← hinv.slotFdsMem j hj]
      apply read64_eq_of_read8; intro k hk
      apply writeBytes_read8_disjoint; intro idx hidx heq
      rw [spBssAddr_add, spBssAddr_add] at heq
      exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega) heq
    aneSlots := hdev' ▸ hinv.aneSlots
    dmabufsNone := hdev' ▸ hinv.dmabufsNone
    fencesNone := hdev' ▸ hinv.fencesNone
    weightsNone := hdev' ▸ hinv.weightsNone
    deviceFaultNone := hdev' ▸ hinv.deviceFaultNone
    loadsTotalEq := hdev' ▸ hinv.loadsTotalEq
  }

-- ============================================================================
-- 3. `step_sp_munmap_shm` & Persistent `SpatialServerInv` (Clause 0)
-- ============================================================================

private theorem wrapSvcState_eq_ret_sp {cpu : Arm64.State} {m : Arm64.Memory} {os : AsmCore.LinuxOsState}
    {ret : BitVec 64} (hfr : ∀ a, cpu.mem.Frozen a → m.cells a = cpu.mem.cells a) :
    wrapSvcState cpu (applySyscallResult cpu (AsmCore.SyscallResult.retVal m os ret)) =
      applySyscallResult cpu (AsmCore.SyscallResult.retVal m os ret) := by
  have hm := wrapSvcState_mem_eq cpu (applySyscallResult cpu (AsmCore.SyscallResult.retVal m os ret)) hfr
  cases cpu
  simp only [wrapSvcState, applySyscallResult, AsmCore.SyscallResult.retVal] at hm ⊢
  congr 1

/-- Exact full `munmap(shmBase, shmSize)` on mapped `SHM_SLOT`, syncing CPU bytes back into
    `shm.bytes` and preserving `SpatialMemOk`. -/
theorem step_sp_munmap_shm {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {idx : Nat}
    {shm : ShmSlotState} {shmBase : BitVec 64} {shmSize : Nat}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hmem : SpatialMemOk P ctx s.cpu.mem)
    (hshmOk : SpatialShmMappedOk P s.cpu.mem shmBase shmSize)
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_MUNMAP)
    (haddr : s.cpu.readReg64 Reg.x0 = shmBase)
    (hlen : s.cpu.readReg64 Reg.x1 = BitVec.ofNat 64 shmSize)
    (hsizePos : 0 < shmSize)
    (hsizeMod : shmSize % ANE_PAGE_SIZE_16K = 0)
    (hwt : s.dev.ane.weights = none)
    (hshm : s.dev.ane.shm = some shm)
    (hmBase : shm.mappedBase = some shmBase)
    (hmLen : shm.mappedLen = shmSize)
    (hbytesLen : shm.bytes.length = shmSize)
    (hnext : ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      let synced := s.cpu.mem.readBytes shmBase shmSize
      let mem' := unmapRangeNonFrozen s.cpu.mem shmBase shmSize
      let shm' := { shm with bytes := synced, mappedBase := none, mappedLen := 0 }
      let dev' := s.dev.setAne (s.dev.ane.setShm (some shm'))
      SpatialMemOk P ctx mem' →
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu mem' s.cpu.os 0#64 sve' (pcAt (idx + 1)), dev'⟩ tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hVa := hshmOk.vaLimit
  have hBaseLt : shmBase.toNat < USER_VA_LIMIT := by omega
  have hUntag : Arm64.untaggedAddr shmBase = shmBase := untaggedAddr_of_lt_user_va hBaseLt
  have hLenToNat : (BitVec.ofNat 64 shmSize).toNat = shmSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hAlign : alignUp16K shmSize = shmSize := by
    unfold alignUp16K; have hP : ANE_PAGE_SIZE_16K = 0x4000 := rfl; rw [hP] at hsizeMod ⊢; omega
  have hNonFr : s.cpu.mem.allPerm (fun p => !p.frozen) shmBase shmSize = true := by
    have haux : ∀ k o, o + k ≤ shmSize → s.cpu.mem.allPerm (fun p => !p.frozen) (shmBase + BitVec.ofNat 64 o) k = true := by
      intro k; induction k with
      | zero => intro _ _; rfl
      | succ k ih =>
        intro o h; unfold Mem.allPerm; simp only [Bool.and_eq_true]
        refine ⟨by rw [hshmOk.shmPerm o (by omega)]; rfl, ?_⟩
        rw [BitVec.add_assoc, show BitVec.ofNat 64 o + 1#64 = BitVec.ofNat 64 (o + 1) by
          rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]]
        exact ih (o + 1) (by omega)
    simpa using haux shmSize 0 (by omega)
  have hCanRd : s.cpu.mem.canRead shmBase shmSize = true := by
    simpa using hshmOk.canRead_shm (off := 0) (len := shmSize) (by omega)
  have hOv : rangesOverlap shmBase.toNat shmSize shmBase.toNat shmSize = true := by
    unfold rangesOverlap; simp; omega
  have hOver : overwriteDmabufPrefix shm.bytes (s.cpu.mem.readBytes shmBase shmSize) = s.cpu.mem.readBytes shmBase shmSize := by
    unfold overwriteDmabufPrefix; rw [readBytes_len, List.drop_eq_nil_of_le (by omega), List.append_nil]
  have hFr : ∀ a, s.cpu.mem.Frozen a → (unmapRangeNonFrozen s.cpu.mem shmBase shmSize).cells a = s.cpu.mem.cells a := by
    intro a hfr; unfold unmapRangeNonFrozen; dsimp only []; unfold Mem.Frozen at hfr; simp [hfr]
  have hMem' : SpatialMemOk P ctx (unmapRangeNonFrozen s.cpu.mem shmBase shmSize) := by
    have hBssOutside : ∀ off < P.L.seg1MemSz, ¬ ((spBssAddr P.L off - shmBase).toNat < shmSize) := by
      intro off hoff
      have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
      have hDisj := hshmOk.disjBss
      have hlt : P.L.seg1Vaddr + off < 2 ^ 64 := by omega
      unfold spBssAddr; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
      rcases hDisj with hL | hR <;> omega
    refine ⟨keepsFrozen_trans hmem.keepsFrozen (fun a hfr => ?_), fun off hoff => ?_, fun off hoff => ?_⟩
    · have hc := hFr a hfr
      exact ⟨by unfold Mem.read8; rw [hc], by unfold Mem.perm; rw [hc], by unfold Mem.vmMeta; rw [hc]⟩
    · unfold Mem.perm unmapRangeNonFrozen; dsimp only []
      simp only [hBssOutside off hoff, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hmem.bssPerm off hoff
    · unfold Mem.metaReadable unmapRangeNonFrozen; dsimp only []
      simp only [hBssOutside off hoff, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      exact hmem.bssMeta off hoff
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
      hshmOk.aligned16K, show (shmSize == 0) = false by simp; omega,
      hVa, hwt, hshm, hmBase, hmLen, hOv, hNonFr, hCanRd, hOver,
      bne_self_eq_false, Bool.or_false, Bool.not_true, Bool.false_eq_true, decide_true, ↓reduceIte,
      synced, mem', shm', dev', cpu']
    simp
  apply srv_reaches_svc hrun hfetch ⟨_, _, (hrel_iff _ _).mpr ⟨rfl, rfl⟩⟩
  intro sRaw sve' effs hrel hvl
  rcases (hrel_iff sRaw effs).mp hrel with ⟨rfl, rfl⟩
  rw [wrapSvcState_eq_ret_sp hFr, applySyscall_eq_syscallRetState hpc, List.append_nil]
  exact hnext sve' hvl hMem'

/-- Persistent whole-server invariant at `req_loop` (`pcAt 56`) for spatial-tile `VaneServer`. -/
def SpatialServerInv {chain vt buf srv} (P : SpatialServerPlan chain vt buf srv)
    (_ : Unit) (s : VaneState) (tr : List VaneEffect) : Prop :=
  ∃ (ctx : SpatialLoadedCtx P) (shmBase : BitVec 64),
    SpatialExecInv P ctx s P.L.numSlots shmBase ∧
    s.cpu.pc = pcAt 56 ∧
    aneOpenCount tr = P.L.numSlots ∧
    aneCloseCount tr = 0 ∧
    (∀ fd, (∀ j < P.L.numSlots, fd ≠ BitVec.ofNat 64 (4 + j)) → s.dev.ane.slots fd = none)

theorem spatialServerInv_hostAppendStdin {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {σ : Unit} {s : VaneState} {tr : List VaneEffect} (extra : List (BitVec 8))
    (h : SpatialServerInv P σ s tr) :
    SpatialServerInv P σ (hostAppendStdin s extra) tr := by
  rcases h with ⟨ctx, shmBase, hInv, hPc, hOpen, hClose, hOut⟩
  exact ⟨ctx, shmBase, hInv.hostAppendStdin extra, hPc, hOpen, hClose, hOut⟩

theorem spatialServerInv_hostSetEintrBudget {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {σ : Unit} {s : VaneState} {tr : List VaneEffect} (budget : Nat)
    (h : SpatialServerInv P σ s tr) :
    SpatialServerInv P σ (hostSetEintrBudget s budget) tr := by
  rcases h with ⟨ctx, shmBase, hInv, hPc, hOpen, hClose, hOut⟩
  exact ⟨ctx, shmBase, hInv.hostSetEintrBudget budget, hPc, hOpen, hClose, hOut⟩

theorem spatialServerInv_hostWriteShmRegion {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {σ : Unit} {s s' : VaneState} {tr : List VaneEffect} {off : Nat} {data : List (BitVec 8)}
    (h : SpatialServerInv P σ s tr) (hwr : hostWriteShmRegion s off data = some s') :
    SpatialServerInv P σ s' tr := by
  rcases h with ⟨ctx, shmBase, hInv, hPc, hOpen, hClose, hOut⟩
  obtain ⟨hInv', hPc', _, _, hSlotsEq⟩ := hInv.hostWriteShmRegion hwr
  exact ⟨ctx, shmBase, hInv', hPc'.trans hPc, hOpen, hClose, fun fd hf => by rw [hSlotsEq]; exact hOut fd hf⟩

end Vane.Proofs.Elf.SpatialServerInv
