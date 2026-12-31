module

public import Vane.Proofs.Elf.Server.Inv
import Vane.Proofs.Elf.Core.IoComb
import Vane.Proofs.Elf.ServerStepComb
import all Vane.Proofs.Elf.Server.Layout

public section

/-!
# Persistent `VaneServer` Relational Pipe I/O Loop Proofs (`Vane.Proofs.Elf.ServerIoLoops`)

Proves relational partial pipe I/O + finite demonic `-EINTR` loops by delegating the shared
`read_exact` / `write_exact` strong-induction machinery to `Vane.Proofs.Elf.Core.IoComb`:
- `read_hdr_loop_full` (16-byte header → `pcAt 81` (`hdr_read_done`))
- `read_hdr_loop_eof` (clean EOF with `got = 0` → `pcAt 256` (`shutdown_eof`))
- `read_hdr_loop_trunc` (truncated header → `pcAt 258` (`shutdown_trunc`))
- `read_payload_loop_full` (4-byte `shmSlotIdx` → `pcAt 100` (`payload_read_done`))
- `read_payload_loop_trunc` (truncated payload → `pcAt 258` (`shutdown_trunc`))
- `write_resp_loop_run` (20-byte response appended atomically to `stdout`, zero to `stderr` →
  `pcAt 59` (`req_loop`)).
-/

namespace Vane.Proofs.Elf.ServerIoLoops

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
open Vane.Proofs.Elf.Core.LeafMem
open Vane.Proofs.Elf.Core.IoComb
open Vane.Proofs.Elf.ServerLayout
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerInv

private theorem serverMemOk_of_frame {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m m' : Arm64.Memory}
    (hmem : ServerMemOk P ctx m) (hf : MemFramePreserved m m') :
    ServerMemOk P ctx m' :=
  ⟨keepsFrozen_trans hmem.keepsFrozen hf.1,
   fun off hoff => by rw [hf.2.1]; exact hmem.bssPerm off hoff,
   fun off hoff => hf.2.2 _ (hmem.bssMeta off hoff)⟩

private theorem srvReadHdrFetches {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m) :
    ReadLoopFetches m 64 0x44#64 0x2e0#64 :=
  { fCbzDone := fetch_serverStart_eq hmem (idx := 64) (by decide) rfl
    fMovFd   := fetch_serverStart_eq hmem (idx := 65) (by decide) rfl
    fMovBuf  := fetch_serverStart_eq hmem (idx := 66) (by decide) rfl
    fMovCnt  := fetch_serverStart_eq hmem (idx := 67) (by decide) rfl
    fMovNr   := fetch_serverStart_eq hmem (idx := 68) (by decide) rfl
    fSvc     := fetch_serverStart_eq hmem (idx := 69) (by decide) rfl
    fCmpEin  := fetch_serverStart_eq hmem (idx := 70) (by decide) rfl
    fBeqEin  := fetch_serverStart_eq hmem (idx := 71) (by decide) rfl
    fCbzEof  := fetch_serverStart_eq hmem (idx := 72) (by decide) rfl
    fCmpZero := fetch_serverStart_eq hmem (idx := 73) (by decide) rfl
    fBltErr  := fetch_serverStart_eq hmem (idx := 74) (by decide) rfl
    fAddPtr  := fetch_serverStart_eq hmem (idx := 75) (by decide) rfl
    fAddGot  := fetch_serverStart_eq hmem (idx := 76) (by decide) rfl
    fSubRem  := fetch_serverStart_eq hmem (idx := 77) (by decide) rfl
    fBack    := fetch_serverStart_eq hmem (idx := 78) (by decide) rfl }

private theorem srvReadPayloadFetches {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m) :
    ReadNoGotLoopFetches m 87 0x34#64 0x288#64 :=
  { fCbzDone := fetch_serverStart_eq hmem (idx := 87) (by decide) rfl
    fMovFd   := fetch_serverStart_eq hmem (idx := 88) (by decide) rfl
    fMovBuf  := fetch_serverStart_eq hmem (idx := 89) (by decide) rfl
    fMovCnt  := fetch_serverStart_eq hmem (idx := 90) (by decide) rfl
    fMovNr   := fetch_serverStart_eq hmem (idx := 91) (by decide) rfl
    fSvc     := fetch_serverStart_eq hmem (idx := 92) (by decide) rfl
    fCmpEin  := fetch_serverStart_eq hmem (idx := 93) (by decide) rfl
    fBeqEin  := fetch_serverStart_eq hmem (idx := 94) (by decide) rfl
    fCmpZero := fetch_serverStart_eq hmem (idx := 95) (by decide) rfl
    fBleErr  := fetch_serverStart_eq hmem (idx := 96) (by decide) rfl
    fAddPtr  := fetch_serverStart_eq hmem (idx := 97) (by decide) rfl
    fSubRem  := fetch_serverStart_eq hmem (idx := 98) (by decide) rfl
    fBack    := fetch_serverStart_eq hmem (idx := 99) (by decide) rfl }

private theorem srvWriteRespFetches {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m) :
    WriteLoopFetches m 243 0xfffffffffffffd20#64 0x20#64 :=
  { fCbzDone := fetch_serverStart_eq hmem (idx := 243) (by decide) rfl
    fMovFd   := fetch_serverStart_eq hmem (idx := 244) (by decide) rfl
    fMovBuf  := fetch_serverStart_eq hmem (idx := 245) (by decide) rfl
    fMovCnt  := fetch_serverStart_eq hmem (idx := 246) (by decide) rfl
    fMovNr   := fetch_serverStart_eq hmem (idx := 247) (by decide) rfl
    fSvc     := fetch_serverStart_eq hmem (idx := 248) (by decide) rfl
    fCmpEin  := fetch_serverStart_eq hmem (idx := 249) (by decide) rfl
    fBeqEin  := fetch_serverStart_eq hmem (idx := 250) (by decide) rfl
    fCmpZero := fetch_serverStart_eq hmem (idx := 251) (by decide) rfl
    fBleErr  := fetch_serverStart_eq hmem (idx := 252) (by decide) rfl
    fAddPtr  := fetch_serverStart_eq hmem (idx := 253) (by decide) rfl
    fSubRem  := fetch_serverStart_eq hmem (idx := 254) (by decide) rfl
    fBack    := fetch_serverStart_eq hmem (idx := 255) (by decide) rfl }

private theorem srvExecInv_after_pipe_read {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {s s' : VaneState} {loaded : Nat} {shmBase : BitVec 64}
    {off rem : Nat} (hfit : off + rem ≤ 64)
    (hinv : ServerExecInv P ctx s loaded shmBase)
    (hrun' : s'.cpu.status = .Running)
    (hf : MemFramePreserved s.cpu.mem s'.cpu.mem)
    (hout : ∀ a, (∀ j < rem, a ≠ srvBssAddr P.L (P.L.reqBufBssOff + off) + BitVec.ofNat 64 j) →
      s'.cpu.mem.read8 a = s.cpu.mem.read8 a)
    (hq' : s'.cpu.os.fs.stdinQueue = [])
    (hcl' : s'.cpu.os.fs.stdioClosed = s.cpu.os.fs.stdioClosed)
    (hfd0' : ∃ d0', s'.cpu.os.fs.fds 0#64 = some d0' ∧ d0'.kind = .stdio ∧ d0'.accMode.canRead = true)
    (hfdn' : ∀ fd : BitVec 64, fd ≠ 0#64 → s'.cpu.os.fs.fds fd = s.cpu.os.fs.fds fd)
    (hane' : s'.dev.ane = s.dev.ane)
    (hregs : ∀ r : BitVec 5,
      r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨ r = 28#5 →
      s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) :
    ServerExecInv P ctx s' loaded shmBase := by
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le
  have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hMaxFds : AsmCore.FsState.maxOpenFds = 1024 := rfl
  have hSlotFds : ∀ j < loaded, s'.cpu.mem.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) = BitVec.ofNat 64 (4 + j) := by
    intro j hj
    have hld := hinv.loadedLe
    have hbytes : ∀ b < 8, s'.cpu.mem.read8 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j) + BitVec.ofNat 64 b) =
        s.cpu.mem.read8 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j) + BitVec.ofNat 64 b) := by
      intro b hb
      apply hout _ fun k hk heq => ?_
      rw [srvBssAddr_add, srvBssAddr_add] at heq
      have hnat := congrArg BitVec.toNat heq
      unfold srvBssAddr at hnat
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
      omega
    have h64 : s'.cpu.mem.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) =
        s.cpu.mem.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) := by
      simp only [Mem.read64]
      rw [hbytes 0 (by omega), hbytes 1 (by omega), hbytes 2 (by omega), hbytes 3 (by omega),
          hbytes 4 (by omega), hbytes 5 (by omega), hbytes 6 (by omega), hbytes 7 (by omega)]
    rw [h64]; exact hinv.slotFdsMem j hj
  exact {
    running := hrun'
    memOk := serverMemOk_of_frame hinv.memOk hf
    shmMapped := { hinv.shmMapped with
      shmPerm := fun o ho => by rw [hf.2.1]; exact hinv.shmMapped.shmPerm o ho
      shmMeta := fun o ho => hf.2.2 _ (hinv.shmMapped.shmMeta o ho) }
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
      have hld := hinv.loadedLe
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

private theorem shm_preserved_of_reqBuf_hout {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {m m' : Arm64.Memory} {shmBase : BitVec 64} {off rem : Nat}
    (hshm : ShmMappedOk P m shmBase P.L.shmLayout.totalSize) (hfit : off + rem ≤ 64)
    (hout : ∀ a, (∀ j < rem, a ≠ srvBssAddr P.L (P.L.reqBufBssOff + off) + BitVec.ofNat 64 j) →
      m'.read8 a = m.read8 a) :
    ∀ sOff < P.L.shmLayout.totalSize,
      m'.read8 (shmBase + BitVec.ofNat 64 sOff) = m.read8 (shmBase + BitVec.ofNat 64 sOff) := by
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le
  have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hVa := hshm.vaLimit; have hDisj := hshm.disjBss
  intro sOff hsOff
  apply hout _ fun j hj heq => ?_
  rw [srvBssAddr_add] at heq
  have hnat := congrArg BitVec.toNat heq
  unfold srvBssAddr at hnat
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hnat
  omega

-- ============================================================================
-- 3. `read_hdr_loop` (`pcAt 64`): Complete 16B, Clean EOF, Truncated Header
-- ============================================================================

/-- Complete 16-byte header read from `read_hdr_loop` (`pcAt 64`) under arbitrary partial reads and
    finite demonic `-EINTR` interruptions, arriving at `hdr_read_done` (`pcAt 81`). -/
theorem read_hdr_loop_full {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {loaded : Nat} {shmBase : BitVec 64}
    (n : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {got rem : Nat} {chunk rest : List (BitVec 8)},
      s.dev.eintrBudget + rem ≤ n →
      got + rem = 16 →
      chunk.length = rem →
      ServerExecInv P ctx s loaded shmBase →
      s.cpu.pc = pcAt 64 →
      s.cpu.readReg64 Reg.x15 = srvBssAddr P.L P.L.reqBufBssOff →
      s.cpu.readReg64 Reg.x9 = srvBssAddr P.L (P.L.reqBufBssOff + got) →
      s.cpu.readReg64 Reg.x10 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 Reg.x11 = BitVec.ofNat 64 got →
      s.cpu.readReg64 Reg.x14 = -EINTR →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = chunk ++ rest →
      (∀ s',
        ServerExecInv P ctx s' loaded shmBase →
        s'.cpu.pc = pcAt 81 →
        s'.cpu.readReg64 Reg.x15 = srvBssAddr P.L P.L.reqBufBssOff →
        s'.cpu.mem.readBytes (srvBssAddr P.L (P.L.reqBufBssOff + got)) rem = chunk →
        (∀ a, (∀ j < rem, a ≠ srvBssAddr P.L (P.L.reqBufBssOff + got + j)) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os.fs.stdin.drop s'.cpu.os.fs.stdinPos = rest →
        s'.dev.ane = s.dev.ane →
        (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  intro s tr got rem chunk rest hmeas hsum hclen hinv hpc hx15 hx9 hx10 hx11 hx14 hdrop hcont
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le
  have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  rcases hinv.fd0 with ⟨d0, hfd0, hdk0, hdr0⟩
  have hva : (srvBssAddr P.L (P.L.reqBufBssOff + got)).toNat + rem ≤ USER_VA_LIMIT := by
    unfold srvBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  refine pipe_read_loop_full (pcLoop := 64) (pcDone := 81) (offDone := 0x44#64) (offErr := 0x2e0#64)
    (by decide) n hmeas hva hclen hinv.running hpc
    (fun m' hf => srvReadHdrFetches (serverMemOk_of_frame hinv.memOk hf))
    hx9 hx10 hx11 hx14 (hinv.memOk.canWrite_bss (by omega)) hfd0 hdk0 hdr0 hdrop ?_
  intro s' hrun' hpc' hf' hrb' hout' hdrop' hq' hcl' hfd0' hfdn' hane' htr' hreg'
  have hinv' := srvExecInv_after_pipe_read (off := got) (rem := rem) (by omega) hinv hrun' hf' hout'
    (hq'.trans hinv.stdinQueueNil) hcl' hfd0' hfdn' hane'
    (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hreg' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact hcont s' hinv' hpc'
    (by rw [hreg' 15#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx15])
    hrb' (fun a ha => hout' a fun j hj heq => ha j hj (by rw [heq, srvBssAddr_add])) hdrop' hane' htr'

/-- Clean EOF at `read_hdr_loop` (`pcAt 64`) when `got = 0`, `rem = 16`, and `unreadStdin = []`:
    reaches `shutdown_eof` (`pcAt 256`) preserving `ServerExecInv`, `mem`, and `os`. -/
theorem read_hdr_loop_eof {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {loaded : Nat} {shmBase : BitVec 64}
    (budget : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect},
      s.dev.eintrBudget ≤ budget →
      ServerExecInv P ctx s loaded shmBase →
      s.cpu.pc = pcAt 64 →
      s.cpu.readReg64 Reg.x9 = srvBssAddr P.L P.L.reqBufBssOff →
      s.cpu.readReg64 Reg.x10 = 16#64 →
      s.cpu.readReg64 Reg.x11 = 0#64 →
      s.cpu.readReg64 Reg.x14 = -EINTR →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = [] →
      (∀ s',
        ServerExecInv P ctx s' loaded shmBase →
        s'.cpu.pc = pcAt 256 →
        s'.cpu.mem = s.cpu.mem →
        s'.cpu.os = s.cpu.os →
        s'.dev.ane = s.dev.ane →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  intro s tr hbud hinv hpc hx9 hx10 hx11 hx14 hdrop hcont
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le
  have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  rcases hinv.fd0 with ⟨d0, hfd0, hdk0, hdr0⟩
  have hva : (srvBssAddr P.L P.L.reqBufBssOff).toNat + 16 ≤ USER_VA_LIMIT := by
    unfold srvBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  refine pipe_read_loop_eof (pcLoop := 64) (offDone := 0x44#64) (offErr := 0x2e0#64) budget
    (rem := 16) hbud (by omega) hva hinv.running hpc (srvReadHdrFetches hinv.memOk)
    hx9 hx10 hx14 hfd0 hdk0 hdr0 hdrop hinv.stdinQueueNil ?_
  intro s' hrun' hpc' hmem' hos' hane' hreg'
  refine ss_cbz_true 79 256 .x11 0x2c4#64 hrun' hpc' (hmem' ▸ hinv.memOk)
    (by rw [hreg' 11#5 (by decide) (by decide) (by decide) (by decide), hx11]) ?_
  exact hcont _ (serverExecInv_of_unchanged hinv (by simp [hrun']) (by simpa using hmem')
    (by simp [hos']) hane' (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hreg' _ (by decide) (by decide) (by decide) (by decide)))
    rfl (by simpa using hmem') (by simpa using hos') hane'

/-- Truncated header at `read_hdr_loop` (`pcAt 64`) when `0 < got + avail.length` and
    `avail.length < rem` (`got + rem = 16`): reaches `shutdown_trunc` (`pcAt 258`), preserving
    `ServerExecInv`, `SHM_SLOT`, `stdoutBytes`, and `stderrBytes`. -/
theorem read_hdr_loop_trunc {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {loaded : Nat} {shmBase : BitVec 64}
    (n : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {got rem : Nat} {avail : List (BitVec 8)},
      s.dev.eintrBudget + avail.length ≤ n →
      got + rem = 16 →
      0 < got + avail.length →
      avail.length < rem →
      ServerExecInv P ctx s loaded shmBase →
      s.cpu.pc = pcAt 64 →
      s.cpu.readReg64 Reg.x9 = srvBssAddr P.L (P.L.reqBufBssOff + got) →
      s.cpu.readReg64 Reg.x10 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 Reg.x11 = BitVec.ofNat 64 got →
      s.cpu.readReg64 Reg.x14 = -EINTR →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = avail →
      (∀ s',
        ServerExecInv P ctx s' loaded shmBase →
        s'.cpu.pc = pcAt 258 →
        (∀ off < P.L.shmLayout.totalSize, s'.cpu.mem.read8 (shmBase + BitVec.ofNat 64 off) = s.cpu.mem.read8 (shmBase + BitVec.ofNat 64 off)) →
        s'.dev.ane = s.dev.ane →
        (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  intro s tr got rem avail hmeas hsum hpos hlt hinv hpc hx9 hx10 hx11 hx14 hdrop hcont
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le
  have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  rcases hinv.fd0 with ⟨d0, hfd0, hdk0, hdr0⟩
  have hva : (srvBssAddr P.L (P.L.reqBufBssOff + got)).toNat + rem ≤ USER_VA_LIMIT := by
    unfold srvBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  refine pipe_read_loop_trunc (pcLoop := 64) (offDone := 0x44#64) (offErr := 0x2e0#64) n
    hmeas hlt hva hinv.running hpc
    (fun m' hf => srvReadHdrFetches (serverMemOk_of_frame hinv.memOk hf))
    hx9 hx10 hx11 hx14 (hinv.memOk.canWrite_bss (by omega)) hfd0 hdk0 hdr0 hdrop hinv.stdinQueueNil ?_
  intro s' hrun' hpc' hx11' hf' hout' hq' hcl' hfd0' hfdn' hane' htr' hreg'
  have hinv' := srvExecInv_after_pipe_read (off := got) (rem := rem) (by omega) hinv hrun' hf' hout'
    hq' hcl' hfd0' hfdn' hane'
    (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hreg' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  have hx11Ne : s'.cpu.readReg64 .x11 ≠ 0#64 := by
    rw [hx11']; exact bss_addr_ne_of_disjoint (a := got + avail.length) (b := 0) (by omega) (by omega) (by decide)
  refine ss_cbz_false 79 .x11 0x2c4#64 hrun' hpc' hinv'.memOk hx11Ne ?_
  refine ss_b 80 258 0x2c8#64 (by simp [hrun']) rfl (by simpa using hinv'.memOk) ?_
  exact hcont _ (serverExecInv_of_unchanged hinv' (by simp [hrun']) rfl rfl rfl (fun _ _ => rfl))
    rfl (shm_preserved_of_reqBuf_hout hinv.shmMapped (by omega) hout') hane' htr'

-- ============================================================================
-- 4. `read_payload_loop` (`pcAt 87`): Complete 4B vs Truncated Payload
-- ============================================================================

/-- Complete 4-byte `shmSlotIdx` payload read from `read_payload_loop` (`pcAt 87`) under partial reads
    and finite `-EINTR` interruptions, arriving at `payload_read_done` (`pcAt 100`). -/
theorem read_payload_loop_full {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {loaded : Nat} {shmBase : BitVec 64}
    (n : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {got rem : Nat} {chunk rest : List (BitVec 8)},
      s.dev.eintrBudget + rem ≤ n →
      got + rem = 4 →
      chunk.length = rem →
      ServerExecInv P ctx s loaded shmBase →
      s.cpu.pc = pcAt 87 →
      s.cpu.readReg64 Reg.x15 = srvBssAddr P.L P.L.reqBufBssOff →
      s.cpu.readReg64 Reg.x9 = srvBssAddr P.L (P.L.reqBufBssOff + 16 + got) →
      s.cpu.readReg64 Reg.x10 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 Reg.x14 = -EINTR →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = chunk ++ rest →
      (∀ s',
        ServerExecInv P ctx s' loaded shmBase →
        s'.cpu.pc = pcAt 100 →
        s'.cpu.readReg64 Reg.x15 = srvBssAddr P.L P.L.reqBufBssOff →
        s'.cpu.mem.readBytes (srvBssAddr P.L (P.L.reqBufBssOff + 16 + got)) rem = chunk →
        (∀ a, (∀ j < rem, a ≠ srvBssAddr P.L (P.L.reqBufBssOff + 16 + got + j)) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os.fs.stdin.drop s'.cpu.os.fs.stdinPos = rest →
        s'.dev.ane = s.dev.ane →
        (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  intro s tr got rem chunk rest hmeas hsum hclen hinv hpc hx15 hx9 hx10 hx14 hdrop hcont
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le
  have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  rcases hinv.fd0 with ⟨d0, hfd0, hdk0, hdr0⟩
  have hva : (srvBssAddr P.L (P.L.reqBufBssOff + 16 + got)).toNat + rem ≤ USER_VA_LIMIT := by
    unfold srvBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  refine pipe_read_nogot_loop_full (pcLoop := 87) (pcDone := 100) (offDone := 0x34#64) (offErr := 0x288#64)
    (by decide) n hmeas hva hclen hinv.running hpc
    (fun m' hf => srvReadPayloadFetches (serverMemOk_of_frame hinv.memOk hf))
    hx9 hx10 hx14 (hinv.memOk.canWrite_bss (by omega)) hfd0 hdk0 hdr0 hdrop ?_
  intro s' hrun' hpc' hf' hrb' hout' hdrop' hq' hcl' hfd0' hfdn' hane' htr' hreg'
  have hinv' := srvExecInv_after_pipe_read (off := 16 + got) (rem := rem) (by omega) hinv hrun' hf'
    (by simpa [Nat.add_assoc] using hout') (hq'.trans hinv.stdinQueueNil) hcl' hfd0' hfdn' hane'
    (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hreg' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact hcont s' hinv' hpc'
    (by rw [hreg' 15#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx15])
    hrb' (fun a ha => hout' a fun j hj heq => ha j hj (by rw [heq, srvBssAddr_add])) hdrop' hane' htr'

/-- Truncated payload at `read_payload_loop` (`pcAt 87`) when `avail.length < rem` (`got + rem = 4`):
    reaches `shutdown_trunc` (`pcAt 258`), preserving `ServerExecInv`, `SHM_SLOT`, `stdoutBytes`, `stderrBytes`. -/
theorem read_payload_loop_trunc {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {loaded : Nat} {shmBase : BitVec 64}
    (n : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {got rem : Nat} {avail : List (BitVec 8)},
      s.dev.eintrBudget + avail.length ≤ n →
      got + rem = 4 →
      avail.length < rem →
      ServerExecInv P ctx s loaded shmBase →
      s.cpu.pc = pcAt 87 →
      s.cpu.readReg64 Reg.x9 = srvBssAddr P.L (P.L.reqBufBssOff + 16 + got) →
      s.cpu.readReg64 Reg.x10 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 Reg.x14 = -EINTR →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = avail →
      (∀ s',
        ServerExecInv P ctx s' loaded shmBase →
        s'.cpu.pc = pcAt 258 →
        (∀ off < P.L.shmLayout.totalSize, s'.cpu.mem.read8 (shmBase + BitVec.ofNat 64 off) = s.cpu.mem.read8 (shmBase + BitVec.ofNat 64 off)) →
        s'.dev.ane = s.dev.ane →
        (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  intro s tr got rem avail hmeas hsum hlt hinv hpc hx9 hx10 hx14 hdrop hcont
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le
  have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  rcases hinv.fd0 with ⟨d0, hfd0, hdk0, hdr0⟩
  have hva : (srvBssAddr P.L (P.L.reqBufBssOff + 16 + got)).toNat + rem ≤ USER_VA_LIMIT := by
    unfold srvBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  refine pipe_read_nogot_loop_trunc (pcLoop := 87) (pcErr := 258) (offDone := 0x34#64) (offErr := 0x288#64)
    (by decide) n hmeas hlt hva hinv.running hpc
    (fun m' hf => srvReadPayloadFetches (serverMemOk_of_frame hinv.memOk hf))
    hx9 hx10 hx14 (hinv.memOk.canWrite_bss (by omega)) hfd0 hdk0 hdr0 hdrop hinv.stdinQueueNil ?_
  intro s' hrun' hpc' hf' hout' hq' hcl' hfd0' hfdn' hane' htr' hreg'
  have houtAssoc : ∀ a, (∀ j < rem, a ≠ srvBssAddr P.L (P.L.reqBufBssOff + (16 + got)) + BitVec.ofNat 64 j) →
      s'.cpu.mem.read8 a = s.cpu.mem.read8 a := by simpa [Nat.add_assoc] using hout'
  have hinv' := srvExecInv_after_pipe_read (off := 16 + got) (rem := rem) (by omega) hinv hrun' hf' houtAssoc
    hq' hcl' hfd0' hfdn' hane'
    (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hreg' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact hcont s' hinv' hpc' (shm_preserved_of_reqBuf_hout hinv.shmMapped (by omega) houtAssoc) hane' htr'

-- ============================================================================
-- 5. `write_resp_loop` (`pcAt 243`): 20-Byte Atomic Response Write
-- ============================================================================

/-- Complete 20-byte response write from `write_resp_loop` (`pcAt 243`) under arbitrary partial
    writes and finite `-EINTR` interruptions, looping back to `req_loop` (`pcAt 59`) with exact
    `stdoutBytes` append and `stderrBytes`, `mem`, `fs`, `dev.ane` unchanged. -/
theorem write_resp_loop_run {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {loaded : Nat} {shmBase : BitVec 64}
    (n : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {written rem : Nat} {tail : List (BitVec 8)},
      s.dev.eintrBudget + rem ≤ n →
      written + rem = 20 →
      s.cpu.mem.readBytes (srvBssAddr P.L (P.L.reqBufBssOff + 32 + written)) rem = tail →
      ServerExecInv P ctx s loaded shmBase →
      s.cpu.pc = pcAt 243 →
      s.cpu.readReg64 Reg.x9 = srvBssAddr P.L (P.L.reqBufBssOff + 32 + written) →
      s.cpu.readReg64 Reg.x10 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 Reg.x14 = -EINTR →
      (∀ s',
        ServerExecInv P ctx s' loaded shmBase →
        s'.cpu.pc = pcAt 59 →
        s'.cpu.mem = s.cpu.mem →
        s'.cpu.os.fs = s.cpu.os.fs →
        s'.dev.ane = s.dev.ane →
        (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = tail ∧ stderrBytesOfTrace ev = []) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  intro s tr written rem tail hmeas hsum hrb hinv hpc hx9 hx10 hx14 hcont
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le
  have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  rcases hinv.fd1 with ⟨d1, hfd1, hdk1, hdw1⟩
  have hva : (srvBssAddr P.L (P.L.reqBufBssOff + 32 + written)).toNat + rem ≤ USER_VA_LIMIT := by
    unfold srvBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hopen : s.cpu.os.fs.isStdioClosed 1#64 = false := by
    unfold FsState.isStdioClosed; simp [hinv.stdioClosed0]
  refine pipe_write_loop_full (pcLoop := 243) (pcDone := 59) (offDone := 0xfffffffffffffd20#64) (offErr := 0x20#64)
    (by decide) n hmeas hva hinv.running hpc (srvWriteRespFetches hinv.memOk)
    hx9 hx10 hx14 (hinv.memOk.canRead_bss (by omega)) hfd1 hdk1 hdw1 hopen ?_
  intro s' hrun' hpc' hmem' hfs' hane' ⟨ev, htr', ho', he'⟩ hreg'
  have hinv' := serverExecInv_of_unchanged hinv hrun' hmem' hfs' hane' (fun r hr => by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hreg' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact hcont s' hinv' hpc' hmem' hfs' hane' ⟨ev, htr', by rw [ho', hrb], he'⟩

end Vane.Proofs.Elf.ServerIoLoops
