module

public import Vane.Proofs.Elf.Server.Loader

import Vane.Proofs.Elf.Core.SyscallComb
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
open Vane.Proofs.Elf.ServerLayout
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.Core.SyscallComb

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
  have hf : CloseLoopFetches s.cpu.mem 267 :=
    { fCmp  := fetch_serverStart_eq hmem (idx := 267) (by decide) rfl
      fBcs  := fetch_serverStart_eq hmem (idx := 268) (by decide) rfl
      fAdd  := fetch_serverStart_eq hmem (idx := 269) (by decide) rfl
      fLdr  := fetch_serverStart_eq hmem (idx := 270) (by decide) rfl
      fMovz := fetch_serverStart_eq hmem (idx := 271) (by decide) rfl
      fSvc  := fetch_serverStart_eq hmem (idx := 272) (by decide) rfl
      fInc  := fetch_serverStart_eq hmem (idx := 273) (by decide) rfl
      fBack := fetch_serverStart_eq hmem (idx := 274) (by decide) rfl }
  refine close_fds_loop_run (pcLoop := 267) (fdBase := 4) (loaded := loaded)
    (exitReg := 22#5) (slotFdsBase := srvBssAddr P.L P.L.slotFdsBssOff) (exitCode := exitCode)
    (by decide) (by omega) rem hsum hrun hpc hf hx9 hx20 hx21 hx22
    (fun k _ hk => by rw [srvBssAddr_add]; exact hmem.canRead_bss (by omega))
    (fun k hk1 hk2 => by rw [srvBssAddr_add]; exact hslotFds k hk1 hk2)
    haneOpen ?_
  intro s' tr' hrun' hpc' hmem' hx22' htr' hdm' hfn' hsh' hSlC hSlP hEx
  exact hcont s' tr' hrun' hpc' (hmem' ▸ hmem) hx22' htr' hdm' hfn' hsh' hSlC hSlP hEx

end Vane.Proofs.Elf.ServerCloseLoop
