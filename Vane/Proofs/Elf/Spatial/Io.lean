module

public import Vane.Proofs.Elf.Spatial.Inv
public import Vane.Proofs.Elf.Core.LeafMem
import Vane.Proofs.Elf.Core.IoComb
import all Vane.Proofs.Elf.Spatial.Decode

public section

/-!
# Spatial-Tile `VaneServer` Relational Pipe I/O Loops (`Vane.Proofs.Elf.SpatialServerIo`)

Proves the header relational pipe I/O loop of `spatialServerStartAsmItems` under arbitrary partial
`read` splits and finite demonic `-EINTR` budgets by delegating strong induction to
`Vane.Proofs.Elf.Core.IoComb`:
- `sp_read_hdr_loop_full` (`pcAt 61 → 78`)
- `sp_read_hdr_loop_eof` (`pcAt 61 → 235`)
- `sp_read_hdr_loop_trunc` (`pcAt 61 → 237`).
-/

namespace Vane.Proofs.Elf.SpatialServerIo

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
open Vane.Proofs.Elf.Core.LeafMem
open Vane.Proofs.Elf.Core.IoComb
open Vane.Proofs.Elf.SpatialServerDecode
open Vane.Proofs.Elf.SpatialServerLayout
open Vane.Proofs.Elf.SpatialServerLoader
open Vane.Proofs.Elf.SpatialServerInv

theorem spMemOk_of_frame {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m m' : Arm64.Memory}
    (hmem : SpatialMemOk P ctx m) (hf : MemFramePreserved m m') :
    SpatialMemOk P ctx m' :=
  hmem.of_perm_meta_frozen hf.1 hf.2.1 hf.2.2

private theorem spReadHdrFetches {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m : Arm64.Memory} (hmem : SpatialMemOk P ctx m) :
    ReadLoopFetches m 61 0x44#64 0x298#64 :=
  { fCbzDone := hmem.codeLoaded.fetch_eq (idx := 61) (by decide) rfl
    fMovFd   := hmem.codeLoaded.fetch_eq (idx := 62) (by decide) rfl
    fMovBuf  := hmem.codeLoaded.fetch_eq (idx := 63) (by decide) rfl
    fMovCnt  := hmem.codeLoaded.fetch_eq (idx := 64) (by decide) rfl
    fMovNr   := hmem.codeLoaded.fetch_eq (idx := 65) (by decide) rfl
    fSvc     := hmem.codeLoaded.fetch_eq (idx := 66) (by decide) rfl
    fCmpEin  := hmem.codeLoaded.fetch_eq (idx := 67) (by decide) rfl
    fBeqEin  := hmem.codeLoaded.fetch_eq (idx := 68) (by decide) rfl
    fCbzEof  := hmem.codeLoaded.fetch_eq (idx := 69) (by decide) rfl
    fCmpZero := hmem.codeLoaded.fetch_eq (idx := 70) (by decide) rfl
    fBltErr  := hmem.codeLoaded.fetch_eq (idx := 71) (by decide) rfl
    fAddPtr  := hmem.codeLoaded.fetch_eq (idx := 72) (by decide) rfl
    fAddGot  := hmem.codeLoaded.fetch_eq (idx := 73) (by decide) rfl
    fSubRem  := hmem.codeLoaded.fetch_eq (idx := 74) (by decide) rfl
    fBack    := hmem.codeLoaded.fetch_eq (idx := 75) (by decide) rfl }

theorem spExecInv_after_pipe_read {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {s s' : VaneState} {loaded : Nat} {shmBase : BitVec 64}
    {off rem : Nat} (hfit : off + rem ≤ 64)
    (hinv : SpatialExecInv P ctx s loaded shmBase)
    (hrun' : s'.cpu.status = .Running)
    (hf : MemFramePreserved s.cpu.mem s'.cpu.mem)
    (hout : ∀ a, (∀ j < rem, a ≠ spBssAddr P.L (P.L.reqBufBssOff + off) + BitVec.ofNat 64 j) →
      s'.cpu.mem.read8 a = s.cpu.mem.read8 a)
    (hq' : s'.cpu.os.fs.stdinQueue = [])
    (hcl' : s'.cpu.os.fs.stdioClosed = s.cpu.os.fs.stdioClosed)
    (hfd0' : ∃ d0', s'.cpu.os.fs.fds 0#64 = some d0' ∧ d0'.kind = .stdio ∧ d0'.accMode.canRead = true)
    (hfdn' : ∀ fd : BitVec 64, fd ≠ 0#64 → s'.cpu.os.fs.fds fd = s.cpu.os.fs.fds fd)
    (hane' : s'.dev.ane = s.dev.ane)
    (hregs : ∀ r : BitVec 5,
      r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨ r = 28#5 →
      s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) :
    SpatialExecInv P ctx s' loaded shmBase := by
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le
  have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hMaxFds : AsmCore.FsState.maxOpenFds = 1024 := rfl
  have hld := hinv.loadedLe
  have hSlotFds : ∀ j < loaded, s'.cpu.mem.read64 (spBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) = BitVec.ofNat 64 (4 + j) := by
    intro j hj; rw [← hinv.slotFdsMem j hj]
    apply read64_eq_of_read8; intro b hb
    rw [spBssAddr_add]
    exact hout _ fun k hk heq => by
      rw [spBssAddr_add] at heq; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega) heq
  exact {
    running := hrun'
    memOk := spMemOk_of_frame hinv.memOk hf
    shmMapped := hinv.shmMapped.of_perm_meta hf.2.1 hf.2.2
    shmState := by rw [hane']; exact hinv.shmState
    loadedLe := hinv.loadedLe
    x19_eq := by rw [hregs 19#5 (by simp), hinv.x19_eq]
    x20_eq := by rw [hregs 20#5 (by simp), hinv.x20_eq]
    x21_eq := by rw [hregs 21#5 (by simp), hinv.x21_eq]
    x23_eq := by rw [hregs 23#5 (by simp), hinv.x23_eq]
    x24_eq := by rw [hregs 24#5 (by simp), hinv.x24_eq]
    x25_eq := by rw [hregs 25#5 (by simp), hinv.x25_eq]
    x28_eq := by rw [hregs 28#5 (by simp), hinv.x28_eq]
    stdioClosed0 := by rw [hcl']; exact hinv.stdioClosed0
    stdinQueueNil := hq'
    fd0 := hfd0'
    fd1 := by rw [hfdn' 1#64 (by decide)]; exact hinv.fd1
    fd3 := by rw [hfdn' 3#64 (by decide)]; exact hinv.fd3
    aneOpen := fun j hj => by
      have hne : BitVec.ofNat 64 (4 + j) ≠ 0#64 :=
        bss_addr_ne_of_disjoint (a := 4 + j) (b := 0) (by omega) (by omega) (by decide)
      unfold isAneFd; rw [hfdn' _ hne]; exact hinv.aneOpen j hj
    fdsFree := fun n h1 h2 => by
      have hne : BitVec.ofNat 64 n ≠ 0#64 :=
        bss_addr_ne_of_disjoint (a := n) (b := 0) (by omega) (by omega) (by decide)
      rw [hfdn' _ hne]; exact hinv.fdsFree n h1 h2
    slotFdsMem := hSlotFds
    aneSlots := by rw [hane']; exact hinv.aneSlots
    dmabufsNone := by rw [hane']; exact hinv.dmabufsNone
    fencesNone := by rw [hane']; exact hinv.fencesNone
    weightsNone := by rw [hane']; exact hinv.weightsNone
    deviceFaultNone := by rw [hane']; exact hinv.deviceFaultNone
    loadsTotalEq := by rw [hane']; exact hinv.loadsTotalEq
  }

-- ============================================================================
-- 1. `read_hdr_loop` (`pcAt 61`): Complete 16B, Clean EOF, Truncated Header
-- ============================================================================

theorem sp_read_hdr_loop_full {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {loaded : Nat} {shmBase : BitVec 64}
    (n : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {got rem : Nat} {chunk rest : List (BitVec 8)},
      s.dev.eintrBudget + rem ≤ n →
      got + rem = 16 →
      chunk.length = rem →
      SpatialExecInv P ctx s loaded shmBase →
      s.cpu.pc = pcAt 61 →
      s.cpu.readReg64 Reg.x15 = spBssAddr P.L P.L.reqBufBssOff →
      s.cpu.readReg64 Reg.x9 = spBssAddr P.L (P.L.reqBufBssOff + got) →
      s.cpu.readReg64 Reg.x10 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 Reg.x11 = BitVec.ofNat 64 got →
      s.cpu.readReg64 Reg.x14 = -EINTR →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = chunk ++ rest →
      (∀ s',
        SpatialExecInv P ctx s' loaded shmBase →
        s'.cpu.pc = pcAt 78 →
        s'.cpu.readReg64 Reg.x15 = spBssAddr P.L P.L.reqBufBssOff →
        s'.cpu.mem.readBytes (spBssAddr P.L (P.L.reqBufBssOff + got)) rem = chunk →
        (∀ a, (∀ j < rem, a ≠ spBssAddr P.L (P.L.reqBufBssOff + got + j)) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os.fs.stdin.drop s'.cpu.os.fs.stdinPos = rest →
        s'.dev.ane = s.dev.ane →
        (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  intro s tr got rem chunk rest hmeas hsum hclen hinv hpc hx15 hx9 hx10 hx11 hx14 hdrop hcont
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le
  have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  rcases hinv.fd0 with ⟨d0, hfd0, hdk0, hdr0⟩
  have hva : (spBssAddr P.L (P.L.reqBufBssOff + got)).toNat + rem ≤ USER_VA_LIMIT := by
    unfold spBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  refine pipe_read_loop_full (pcLoop := 61) (pcDone := 78) (offDone := 0x44#64) (offErr := 0x298#64)
    (by decide) n hmeas hva hclen hinv.running hpc
    (fun m' hf => spReadHdrFetches (spMemOk_of_frame hinv.memOk hf))
    hx9 hx10 hx11 hx14 (hinv.memOk.canWrite_bss (by omega)) hfd0 hdk0 hdr0 hdrop ?_
  intro s' hrun' hpc' hf' hrb' hout' hdrop' hq' hcl' hfd0' hfdn' hane' htr' hreg'
  have hinv' := spExecInv_after_pipe_read (off := got) (rem := rem) (by omega) hinv hrun' hf' hout'
    (hq'.trans hinv.stdinQueueNil) hcl' hfd0' hfdn' hane'
    (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hreg' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact hcont s' hinv' hpc'
    (by rw [hreg' 15#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx15])
    hrb' (fun a ha => hout' a fun j hj heq => ha j hj (by rw [heq, spBssAddr_add])) hdrop' hane' htr'

theorem sp_read_hdr_loop_eof {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {loaded : Nat} {shmBase : BitVec 64}
    (budget : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect},
      s.dev.eintrBudget ≤ budget →
      SpatialExecInv P ctx s loaded shmBase →
      s.cpu.pc = pcAt 61 →
      s.cpu.readReg64 Reg.x9 = spBssAddr P.L P.L.reqBufBssOff →
      s.cpu.readReg64 Reg.x10 = 16#64 →
      s.cpu.readReg64 Reg.x11 = 0#64 →
      s.cpu.readReg64 Reg.x14 = -EINTR →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = [] →
      (∀ s',
        SpatialExecInv P ctx s' loaded shmBase →
        s'.cpu.pc = pcAt 235 →
        s'.cpu.mem = s.cpu.mem →
        s'.cpu.os = s.cpu.os →
        s'.dev.ane = s.dev.ane →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  intro s tr hbud hinv hpc hx9 hx10 hx11 hx14 hdrop hcont
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le
  have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  rcases hinv.fd0 with ⟨d0, hfd0, hdk0, hdr0⟩
  have hva : (spBssAddr P.L P.L.reqBufBssOff).toNat + 16 ≤ USER_VA_LIMIT := by
    unfold spBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  refine pipe_read_loop_eof (pcLoop := 61) (offDone := 0x44#64) (offErr := 0x298#64) budget
    (rem := 16) hbud (by omega) hva hinv.running hpc (spReadHdrFetches hinv.memOk)
    hx9 hx10 hx14 hfd0 hdk0 hdr0 hdrop hinv.stdinQueueNil ?_
  intro s' hrun' hpc' hmem' hos' hane' hreg'
  refine sp_cbz_true 76 235 .x11 0x27c#64 hrun' hpc' (hmem' ▸ hinv.memOk.codeLoaded)
    (by rw [hreg' 11#5 (by decide) (by decide) (by decide) (by decide), hx11]) ?_
  exact hcont _ (spatialExecInv_of_unchanged hinv (by simp [hrun']) (by simpa using hmem')
    (by simp [hos']) hane' (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hreg' _ (by decide) (by decide) (by decide) (by decide)))
    rfl (by simpa using hmem') (by simpa using hos') hane'

theorem sp_read_hdr_loop_trunc {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {loaded : Nat} {shmBase : BitVec 64}
    (n : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {got rem : Nat} {avail : List (BitVec 8)},
      s.dev.eintrBudget + avail.length ≤ n →
      got + rem = 16 →
      0 < got + avail.length →
      avail.length < rem →
      SpatialExecInv P ctx s loaded shmBase →
      s.cpu.pc = pcAt 61 →
      s.cpu.readReg64 Reg.x9 = spBssAddr P.L (P.L.reqBufBssOff + got) →
      s.cpu.readReg64 Reg.x10 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 Reg.x11 = BitVec.ofNat 64 got →
      s.cpu.readReg64 Reg.x14 = -EINTR →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = avail →
      (∀ s',
        SpatialExecInv P ctx s' loaded shmBase →
        s'.cpu.pc = pcAt 237 →
        (∀ off < P.L.shmLayout.totalSize, s'.cpu.mem.read8 (shmBase + BitVec.ofNat 64 off) = s.cpu.mem.read8 (shmBase + BitVec.ofNat 64 off)) →
        s'.dev.ane = s.dev.ane →
        (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  intro s tr got rem avail hmeas hsum hpos hlt hinv hpc hx9 hx10 hx11 hx14 hdrop hcont
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le
  have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  rcases hinv.fd0 with ⟨d0, hfd0, hdk0, hdr0⟩
  have hva : (spBssAddr P.L (P.L.reqBufBssOff + got)).toNat + rem ≤ USER_VA_LIMIT := by
    unfold spBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  refine pipe_read_loop_trunc (pcLoop := 61) (offDone := 0x44#64) (offErr := 0x298#64) n
    hmeas hlt hva hinv.running hpc
    (fun m' hf => spReadHdrFetches (spMemOk_of_frame hinv.memOk hf))
    hx9 hx10 hx11 hx14 (hinv.memOk.canWrite_bss (by omega)) hfd0 hdk0 hdr0 hdrop hinv.stdinQueueNil ?_
  intro s' hrun' hpc' hx11' hf' hout' hq' hcl' hfd0' hfdn' hane' htr' hreg'
  have hinv' := spExecInv_after_pipe_read (off := got) (rem := rem) (by omega) hinv hrun' hf' hout'
    hq' hcl' hfd0' hfdn' hane'
    (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hreg' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hx11Ne : s'.cpu.readReg64 .x11 ≠ 0#64 := by
    rw [hx11']; exact bss_addr_ne_of_disjoint (a := got + avail.length) (b := 0) (by omega) (by omega) (by decide)
  refine sp_cbz_false 76 .x11 0x27c#64 hrun' hpc' hinv'.memOk.codeLoaded hx11Ne ?_
  refine sp_b 77 237 0x280#64 (by simp [hrun']) rfl (by simpa using hinv'.memOk.codeLoaded) ?_
  exact hcont _ (spatialExecInv_of_unchanged hinv' (by simp [hrun']) rfl rfl rfl (fun _ _ => rfl))
    rfl (fun off hoff => hout' _ fun j hj => by
      rw [spBssAddr_add]; exact sp_shm_bss_addr_ne hinv.shmMapped hoff (by omega)) hane' htr'

end Vane.Proofs.Elf.SpatialServerIo
