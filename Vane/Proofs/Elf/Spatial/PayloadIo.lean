module

public import Vane.Proofs.Elf.Spatial.Inv
import Vane.Proofs.Elf.Spatial.Io
import Vane.Proofs.Elf.Core.IoComb
import all Vane.Proofs.Elf.Spatial.Decode

public section

/-!
# Spatial-Tile `VaneServer` Payload Read & Response Write Loops (`Vane.Proofs.Elf.SpatialServerPayloadIo`)

Proves `sp_read_payload_loop_full` (`pcAt 84 → 97`), `sp_read_payload_loop_trunc` (`84 → 237`),
and `sp_write_resp_loop_run` (`222 → 56`) by delegating strong induction to
`Vane.Proofs.Elf.Core.IoComb`.
-/

namespace Vane.Proofs.Elf.SpatialServerPayloadIo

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
open Vane.Proofs.Elf.SpatialServerIo

private theorem spReadPayloadFetches {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m : Arm64.Memory} (hmem : SpatialMemOk P ctx m) :
    ReadNoGotLoopFetches m 84 0x34#64 0x240#64 :=
  { fCbzDone := hmem.codeLoaded.fetch_eq (idx := 84) (by decide) rfl
    fMovFd   := hmem.codeLoaded.fetch_eq (idx := 85) (by decide) rfl
    fMovBuf  := hmem.codeLoaded.fetch_eq (idx := 86) (by decide) rfl
    fMovCnt  := hmem.codeLoaded.fetch_eq (idx := 87) (by decide) rfl
    fMovNr   := hmem.codeLoaded.fetch_eq (idx := 88) (by decide) rfl
    fSvc     := hmem.codeLoaded.fetch_eq (idx := 89) (by decide) rfl
    fCmpEin  := hmem.codeLoaded.fetch_eq (idx := 90) (by decide) rfl
    fBeqEin  := hmem.codeLoaded.fetch_eq (idx := 91) (by decide) rfl
    fCmpZero := hmem.codeLoaded.fetch_eq (idx := 92) (by decide) rfl
    fBleErr  := hmem.codeLoaded.fetch_eq (idx := 93) (by decide) rfl
    fAddPtr  := hmem.codeLoaded.fetch_eq (idx := 94) (by decide) rfl
    fSubRem  := hmem.codeLoaded.fetch_eq (idx := 95) (by decide) rfl
    fBack    := hmem.codeLoaded.fetch_eq (idx := 96) (by decide) rfl }

private theorem spWriteRespFetches {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m : Arm64.Memory} (hmem : SpatialMemOk P ctx m) :
    WriteLoopFetches m 222 0xfffffffffffffd68#64 0x20#64 :=
  { fCbzDone := hmem.codeLoaded.fetch_eq (idx := 222) (by decide) rfl
    fMovFd   := hmem.codeLoaded.fetch_eq (idx := 223) (by decide) rfl
    fMovBuf  := hmem.codeLoaded.fetch_eq (idx := 224) (by decide) rfl
    fMovCnt  := hmem.codeLoaded.fetch_eq (idx := 225) (by decide) rfl
    fMovNr   := hmem.codeLoaded.fetch_eq (idx := 226) (by decide) rfl
    fSvc     := hmem.codeLoaded.fetch_eq (idx := 227) (by decide) rfl
    fCmpEin  := hmem.codeLoaded.fetch_eq (idx := 228) (by decide) rfl
    fBeqEin  := hmem.codeLoaded.fetch_eq (idx := 229) (by decide) rfl
    fCmpZero := hmem.codeLoaded.fetch_eq (idx := 230) (by decide) rfl
    fBleErr  := hmem.codeLoaded.fetch_eq (idx := 231) (by decide) rfl
    fAddPtr  := hmem.codeLoaded.fetch_eq (idx := 232) (by decide) rfl
    fSubRem  := hmem.codeLoaded.fetch_eq (idx := 233) (by decide) rfl
    fBack    := hmem.codeLoaded.fetch_eq (idx := 234) (by decide) rfl }

-- ============================================================================
-- 2. `read_payload_loop` (`pcAt 84`): Complete 4B & Truncated Payload
-- ============================================================================

theorem sp_read_payload_loop_full {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {loaded : Nat} {shmBase : BitVec 64}
    (n : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {got rem : Nat} {chunk rest : List (BitVec 8)},
      s.dev.eintrBudget + rem ≤ n →
      got + rem = 4 →
      chunk.length = rem →
      SpatialExecInv P ctx s loaded shmBase →
      s.cpu.pc = pcAt 84 →
      s.cpu.readReg64 Reg.x15 = spBssAddr P.L P.L.reqBufBssOff →
      s.cpu.readReg64 Reg.x9 = spBssAddr P.L (P.L.reqBufBssOff + 16 + got) →
      s.cpu.readReg64 Reg.x10 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 Reg.x14 = -EINTR →
      s.cpu.os.fs.stdin.drop s.cpu.os.fs.stdinPos = chunk ++ rest →
      (∀ s',
        SpatialExecInv P ctx s' loaded shmBase →
        s'.cpu.pc = pcAt 97 →
        s'.cpu.readReg64 Reg.x15 = spBssAddr P.L P.L.reqBufBssOff →
        s'.cpu.mem.readBytes (spBssAddr P.L (P.L.reqBufBssOff + 16 + got)) rem = chunk →
        (∀ a, (∀ j < rem, a ≠ spBssAddr P.L (P.L.reqBufBssOff + 16 + got + j)) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os.fs.stdin.drop s'.cpu.os.fs.stdinPos = rest →
        s'.dev.ane = s.dev.ane →
        (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧ stdoutBytesOfTrace ev = [] ∧ stderrBytesOfTrace ev = []) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  intro s tr got rem chunk rest hmeas hsum hclen hinv hpc hx15 hx9 hx10 hx14 hdrop hcont
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le
  have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  rcases hinv.fd0 with ⟨d0, hfd0, hdk0, hdr0⟩
  have hva : (spBssAddr P.L (P.L.reqBufBssOff + 16 + got)).toNat + rem ≤ USER_VA_LIMIT := by
    unfold spBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  refine pipe_read_nogot_loop_full (pcLoop := 84) (pcDone := 97) (offDone := 0x34#64) (offErr := 0x240#64)
    (by decide) n hmeas hva hclen hinv.running hpc
    (fun m' hf => spReadPayloadFetches (spMemOk_of_frame hinv.memOk hf))
    hx9 hx10 hx14 (hinv.memOk.canWrite_bss (by omega)) hfd0 hdk0 hdr0 hdrop ?_
  intro s' hrun' hpc' hf' hrb' hout' hdrop' hq' hcl' hfd0' hfdn' hane' htr' hreg'
  have hinv' := spExecInv_after_pipe_read (off := 16 + got) (rem := rem) (by omega) hinv hrun' hf'
    (by simpa [Nat.add_assoc] using hout') (hq'.trans hinv.stdinQueueNil) hcl' hfd0' hfdn' hane'
    (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hreg' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact hcont s' hinv' hpc'
    (by rw [hreg' 15#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx15])
    hrb' (fun a ha => hout' a fun j hj heq => ha j hj (by rw [heq, spBssAddr_add])) hdrop' hane' htr'

theorem sp_read_payload_loop_trunc {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {loaded : Nat} {shmBase : BitVec 64}
    (n : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {got rem : Nat} {avail : List (BitVec 8)},
      s.dev.eintrBudget + avail.length ≤ n →
      got + rem = 4 →
      avail.length < rem →
      SpatialExecInv P ctx s loaded shmBase →
      s.cpu.pc = pcAt 84 →
      s.cpu.readReg64 Reg.x9 = spBssAddr P.L (P.L.reqBufBssOff + 16 + got) →
      s.cpu.readReg64 Reg.x10 = BitVec.ofNat 64 rem →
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
  intro s tr got rem avail hmeas hsum hlt hinv hpc hx9 hx10 hx14 hdrop hcont
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le
  have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  rcases hinv.fd0 with ⟨d0, hfd0, hdk0, hdr0⟩
  have hva : (spBssAddr P.L (P.L.reqBufBssOff + 16 + got)).toNat + rem ≤ USER_VA_LIMIT := by
    unfold spBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  refine pipe_read_nogot_loop_trunc (pcLoop := 84) (pcErr := 237) (offDone := 0x34#64) (offErr := 0x240#64)
    (by decide) n hmeas hlt hva hinv.running hpc
    (fun m' hf => spReadPayloadFetches (spMemOk_of_frame hinv.memOk hf))
    hx9 hx10 hx14 (hinv.memOk.canWrite_bss (by omega)) hfd0 hdk0 hdr0 hdrop hinv.stdinQueueNil ?_
  intro s' hrun' hpc' hf' hout' hq' hcl' hfd0' hfdn' hane' htr' hreg'
  have houtAssoc : ∀ a, (∀ j < rem, a ≠ spBssAddr P.L (P.L.reqBufBssOff + (16 + got)) + BitVec.ofNat 64 j) →
      s'.cpu.mem.read8 a = s.cpu.mem.read8 a := by simpa [Nat.add_assoc] using hout'
  have hinv' := spExecInv_after_pipe_read (off := 16 + got) (rem := rem) (by omega) hinv hrun' hf' houtAssoc
    hq' hcl' hfd0' hfdn' hane'
    (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hreg' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact hcont s' hinv' hpc' (fun off hoff => houtAssoc _ fun j hj => by
    rw [spBssAddr_add]; exact sp_shm_bss_addr_ne hinv.shmMapped hoff (by omega)) hane' htr'

-- ============================================================================
-- 3. `write_resp_loop` (`pcAt 222 → 56`)
-- ============================================================================

theorem sp_write_resp_loop_run {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {loaded : Nat} {shmBase : BitVec 64}
    (n : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {written rem : Nat} {tail : List (BitVec 8)},
      s.dev.eintrBudget + rem ≤ n →
      written + rem = 20 →
      s.cpu.mem.readBytes (spBssAddr P.L (P.L.reqBufBssOff + 32 + written)) rem = tail →
      SpatialExecInv P ctx s loaded shmBase →
      s.cpu.pc = pcAt 222 →
      s.cpu.readReg64 Reg.x9 = spBssAddr P.L (P.L.reqBufBssOff + 32 + written) →
      s.cpu.readReg64 Reg.x10 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 Reg.x14 = -EINTR →
      (∀ s',
        SpatialExecInv P ctx s' loaded shmBase →
        s'.cpu.pc = pcAt 56 →
        s'.cpu.mem = s.cpu.mem →
        s'.cpu.os.fs = s.cpu.os.fs →
        s'.dev.ane = s.dev.ane →
        (∃ ev, s'.cpu.os.trace = s.cpu.os.trace ++ ev ∧
          stdoutBytesOfTrace ev = tail ∧ stderrBytesOfTrace ev = []) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  intro s tr written rem tail hmeas hsum htail hinv hpc hx9 hx10 hx14 hcont
  have hB := spBss_bounds P; have hMax := P.L.userEnd_le
  have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  rcases hinv.fd1 with ⟨d1, hfd1, hdk1, hdw1⟩
  have hva : (spBssAddr P.L (P.L.reqBufBssOff + 32 + written)).toNat + rem ≤ USER_VA_LIMIT := by
    unfold spBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  have hopen : s.cpu.os.fs.isStdioClosed 1#64 = false := by
    unfold FsState.isStdioClosed; simp [hinv.stdioClosed0]
  refine pipe_write_loop_full (pcLoop := 222) (pcDone := 56) (offDone := 0xfffffffffffffd68#64) (offErr := 0x20#64)
    (by decide) n hmeas hva hinv.running hpc (spWriteRespFetches hinv.memOk)
    hx9 hx10 hx14 (hinv.memOk.canRead_bss (by omega)) hfd1 hdk1 hdw1 hopen ?_
  intro s' hrun' hpc' hmem' hfs' hane' ⟨ev, htr', ho', he'⟩ hreg'
  have hinv' := spatialExecInv_of_unchanged hinv hrun' hmem' hfs' hane' (fun r hr => by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact hreg' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  exact hcont s' hinv' hpc' hmem' hfs' hane' ⟨ev, htr', by rw [ho', htail], he'⟩

end Vane.Proofs.Elf.SpatialServerPayloadIo
