module

public import Vane.Proofs.Elf.Llm.LeafLoops.Mem
import all Vane.Proofs.Elf.Llm.StepRules
import Vane.Proofs.Elf.Core.IoComb
import Vane.Proofs.Elf.ServerStepComb

public section

/-!
# Leaf I/O Loops (`Vane.Proofs.Elf.LlmLeafLoopsIo`)

`fn_read_exact` (`pcAt 541`) — full read, clean EOF, and truncated EOF cases — and
`fn_write_exact_spec` (`pcAt 569`), both with finite demonic `-EINTR` retry loops, delegating
the shared partial-I/O + `-EINTR` strong induction to `Vane.Proofs.Elf.Core.IoComb`. Submodule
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
open Vane.Proofs.Elf.Core.IoComb
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.LlmStepRules

private theorem llmReadFetches {m : Arm64.Memory} (hcode : LlmCodeLoaded m) :
    ReadLoopFetches m 546 0x54#64 0x24#64 :=
  { fCbzDone := hcode.fetch_eq (idx := 546) (by decide) rfl
    fMovFd   := hcode.fetch_eq (idx := 547) (by decide) rfl
    fMovBuf  := hcode.fetch_eq (idx := 548) (by decide) rfl
    fMovCnt  := hcode.fetch_eq (idx := 549) (by decide) rfl
    fMovNr   := hcode.fetch_eq (idx := 550) (by decide) rfl
    fSvc     := hcode.fetch_eq (idx := 551) (by decide) rfl
    fCmpEin  := hcode.fetch_eq (idx := 552) (by decide) rfl
    fBeqEin  := hcode.fetch_eq (idx := 553) (by decide) rfl
    fCbzEof  := hcode.fetch_eq (idx := 554) (by decide) rfl
    fCmpZero := hcode.fetch_eq (idx := 555) (by decide) rfl
    fBltErr  := hcode.fetch_eq (idx := 556) (by decide) rfl
    fAddPtr  := hcode.fetch_eq (idx := 557) (by decide) rfl
    fAddGot  := hcode.fetch_eq (idx := 558) (by decide) rfl
    fSubRem  := hcode.fetch_eq (idx := 559) (by decide) rfl
    fBack    := hcode.fetch_eq (idx := 560) (by decide) rfl }

private theorem llmWriteFetches {m : Arm64.Memory} (hcode : LlmCodeLoaded m) :
    WriteLoopFetches m 572 0x3c#64 0x10#64 :=
  { fCbzDone := hcode.fetch_eq (idx := 572) (by decide) rfl
    fMovFd   := hcode.fetch_eq (idx := 573) (by decide) rfl
    fMovBuf  := hcode.fetch_eq (idx := 574) (by decide) rfl
    fMovCnt  := hcode.fetch_eq (idx := 575) (by decide) rfl
    fMovNr   := hcode.fetch_eq (idx := 576) (by decide) rfl
    fSvc     := hcode.fetch_eq (idx := 577) (by decide) rfl
    fCmpEin  := hcode.fetch_eq (idx := 578) (by decide) rfl
    fBeqEin  := hcode.fetch_eq (idx := 579) (by decide) rfl
    fCmpZero := hcode.fetch_eq (idx := 580) (by decide) rfl
    fBleErr  := hcode.fetch_eq (idx := 581) (by decide) rfl
    fAddPtr  := hcode.fetch_eq (idx := 582) (by decide) rfl
    fSubRem  := hcode.fetch_eq (idx := 583) (by decide) rfl
    fBack    := hcode.fetch_eq (idx := 584) (by decide) rfl }

-- ============================================================================
-- 3. `fn_read_exact` (`pcAt 541`): Full Read, Clean EOF, Truncated EOF
-- ============================================================================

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
  refine ls_movReg 541 .x9 .x0 dst hrun hpc hcode hx0 ?_
  refine ls_movReg 542 .x10 .x1 (BitVec.ofNat 64 len) (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx1]) ?_
  refine ls_movz 543 .x11 0#16 0 0#64 (by simp [hrun]) rfl hcode ?_
  refine ls_movReg 544 .x12 .x2 allowClean (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx2]) ?_
  refine ls_movn 545 .x14 3#16 0 (-EINTR) (by simp [hrun]) rfl hcode ?_
  apply srv_with_state; intro s0 hs0
  refine pipe_read_loop_full (pcLoop := 546) (pcDone := 567) (offDone := 0x54#64) (offErr := 0x24#64)
    (by decide) (s0.dev.eintrBudget + len) (s := s0) (dst := dst) (got := 0) (rem := len)
    (chunk := chunk) (rest := rest) (d0 := d0)
    (Nat.le_refl _) hva hclen (by rw [hs0]; simp [hrun]) (by rw [hs0]; rfl)
    (fun m' hf => llmReadFetches (MemFramePreserved.codeLoaded hf (by rw [hs0]; exact hcode)))
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; exact hcw) (by rw [hs0]; exact hfd0) hdk0 hdr0 (by rw [hs0]; exact hdrop) ?_
  intro s' hrun' hpc' hf' hrb' hout' hdrop' hq' hcl' hfd0' hfdn' hane' htr' hreg'
  have hcode' : LlmCodeLoaded s'.cpu.mem := MemFramePreserved.codeLoaded hf' (by rw [hs0]; exact hcode)
  have hlr' : s'.cpu.readReg64 (.gpr 30#5) = retPc := by
    rw [hreg' 30#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs0]
    simp [readReg64_writeReg64_gpr, hlr]
  refine ls_movz 567 .x0 0#16 0 0#64 hrun' hpc' hcode' ?_
  refine ls_ret 568 retPc (by simp [hrun']) rfl hcode' (by simp [readReg64_writeReg64_gpr, hlr']) ?_
  refine hcont _ (by simp [hrun']) rfl (by simp [readReg64_writeReg64_gpr])
    (by rw [hs0] at hf'; exact hf') hrb' (fun a ha => (hout' a ha).trans (by rw [hs0]; rfl)) hdrop'
    (hq'.trans (by rw [hs0]; rfl)) (hcl'.trans (by rw [hs0]; rfl)) hfd0'
    (fun fd hfd => (hfdn' fd hfd).trans (by rw [hs0]; rfl))
    (hane'.trans (by rw [hs0])) (by rw [hs0] at htr'; exact htr') ?_
  intro r h0 h1 h2 h8 h9 h10 h11 h12 h14
  by_cases h31 : r = 31#5; · subst h31; rfl
  · simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
    rw [hreg' r h0 h1 h2 h8 h9 h10 h11, hs0]
    simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9,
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
  intro s tr dst retPc allowClean got rem d0 hbud hremPos hva hrun hpc hcode
    hx9 hx10 hx11 hx12 hx14 hlr hfd0 hdk0 hdr0 hdrop hqueue hcont
  refine pipe_read_loop_eof (pcLoop := 546) (offDone := 0x54#64) (offErr := 0x24#64) budget
    hbud hremPos hva hrun hpc (llmReadFetches hcode) hx9 hx10 hx14 hfd0 hdk0 hdr0 hdrop hqueue ?_
  intro s' hrun' hpc' hmem' hos' hane' hreg'
  have hcode' : LlmCodeLoaded s'.cpu.mem := hmem' ▸ hcode
  have hx11' : s'.cpu.readReg64 .x11 = BitVec.ofNat 64 got := by
    rw [hreg' 11#5 (by decide) (by decide) (by decide) (by decide), hx11]
  have hx12' : s'.cpu.readReg64 .x12 = allowClean := by
    rw [hreg' 12#5 (by decide) (by decide) (by decide) (by decide), hx12]
  have hlr' : s'.cpu.readReg64 (.gpr 30#5) = retPc := by
    rw [hreg' 30#5 (by decide) (by decide) (by decide) (by decide), hlr]
  by_cases hAllow : allowClean = 0#64
  · refine ls_cbz_true 561 565 .x12 0x10#64 hrun' hpc' hcode' (by rw [hx12', hAllow]) ?_
    refine ls_movz 565 .x0 2#16 0 2#64 (by simp [hrun']) rfl hcode' ?_
    refine ls_ret 566 retPc (by simp [hrun']) rfl hcode' (by simp [readReg64_writeReg64_gpr, hlr']) ?_
    refine hcont _ (by simp [hrun']) rfl (by simp [readReg64_writeReg64_gpr, hAllow]) hmem' hos' hane' ?_
    intro r h0 h1 h2 h8 _ _ _ _ _
    by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0, hreg' r h0 h1 h2 h8]
  · refine ls_cbz_false 561 .x12 0x10#64 hrun' hpc' hcode' (by rw [hx12']; exact hAllow) ?_
    by_cases hGot : BitVec.ofNat 64 got = 0#64
    · refine ls_cbnz_false 562 .x11 0xc#64 (by simp [hrun']) rfl hcode' (by simp [hx11', hGot]) ?_
      refine ls_movz 563 .x0 1#16 0 1#64 (by simp [hrun']) rfl hcode' ?_
      refine ls_ret 564 retPc (by simp [hrun']) rfl hcode' (by simp [readReg64_writeReg64_gpr, hlr']) ?_
      refine hcont _ (by simp [hrun']) rfl (by simp [readReg64_writeReg64_gpr, bne_iff_ne, hAllow, hGot]) hmem' hos' hane' ?_
      intro r h0 h1 h2 h8 _ _ _ _ _
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0, hreg' r h0 h1 h2 h8]
    · refine ls_cbnz_true 562 565 .x11 0xc#64 (by simp [hrun']) rfl hcode' (by simp [hx11']; exact hGot) ?_
      refine ls_movz 565 .x0 2#16 0 2#64 (by simp [hrun']) rfl hcode' ?_
      refine ls_ret 566 retPc (by simp [hrun']) rfl hcode' (by simp [readReg64_writeReg64_gpr, hlr']) ?_
      refine hcont _ (by simp [hrun']) rfl (by simp [readReg64_writeReg64_gpr, beq_false_of_ne hGot]) hmem' hos' hane' ?_
      intro r h0 h1 h2 h8 _ _ _ _ _
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0, hreg' r h0 h1 h2 h8]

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
  have hx0_1 : s'.cpu.readReg64 .x0 = 1#64 := by rw [hx0']; simp [bne_iff_ne, hAllow]
  refine hcont s' hrun' hpc' hx0_1 (hmem'.trans (by rw [hs0]; rfl))
    (hos'.trans (by rw [hs0]; rfl)) (hane'.trans (by rw [hs0])) ?_
  intro r h0 h1 h2 h8 h9 h10 h11 h12 h14
  rw [hreg' r h0 h1 h2 h8 h9 h10 h11 h12 h14, hs0]
  by_cases h31 : r = 31#5; · subst h31; rfl
  · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9,
      beq_false_of_ne h10, beq_false_of_ne h11, beq_false_of_ne h12, beq_false_of_ne h14]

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
  refine pipe_read_loop_trunc (pcLoop := 546) (offDone := 0x54#64) (offErr := 0x24#64)
    (s0.dev.eintrBudget + avail.length) (s := s0) (dst := dst) (got := 0) (rem := len)
    (avail := avail) (d0 := d0)
    (Nat.le_refl _) havLt hva (by rw [hs0]; simp [hrun]) (by rw [hs0]; rfl)
    (fun m' hf => llmReadFetches (MemFramePreserved.codeLoaded hf (by rw [hs0]; exact hcode)))
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; exact hcw) (by rw [hs0]; exact hfd0) hdk0 hdr0
    (by rw [hs0]; exact hdrop) (by rw [hs0]; exact hqueue) ?_
  intro s' hrun' hpc' hx11' hf' hout' _ _ _ _ hane' htr' hreg'
  have hcode' : LlmCodeLoaded s'.cpu.mem := MemFramePreserved.codeLoaded hf' (by rw [hs0]; exact hcode)
  have hx12' : s'.cpu.readReg64 .x12 = allowClean := by
    rw [hreg' 12#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs0]
    simp [readReg64_writeReg64_gpr]
  have hlr' : s'.cpu.readReg64 (.gpr 30#5) = retPc := by
    rw [hreg' 30#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs0]
    simp [readReg64_writeReg64_gpr, hlr]
  have finish : ∀ s2 : VaneState,
      s2.cpu.status = .Running → s2.cpu.pc = pcAt 565 →
      s2.cpu.mem = s'.cpu.mem → s2.cpu.os = s'.cpu.os → s2.dev = s'.dev →
      (∀ r : BitVec 5, s2.cpu.readReg64 (.gpr r) = s'.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s2 tr := by
    intro s2 hrun2 hpc2 hmem2 hos2 hdev2 hreg2
    refine ls_movz 565 .x0 2#16 0 2#64 hrun2 hpc2 (hmem2 ▸ hcode') ?_
    refine ls_ret 566 retPc (by simp [hrun2]) rfl (hmem2 ▸ hcode') (by simp [readReg64_writeReg64_gpr, hreg2 30#5, hlr']) ?_
    refine hcont _ (by simp [hrun2]) rfl (by simp [readReg64_writeReg64_gpr])
      (by rw [hs0] at hf'; simp only [setPC_mem, writeReg64_mem, hmem2]; exact hf')
      (fun a ha => by simp only [setPC_mem, writeReg64_mem, hmem2]; exact (hout' a ha).trans (by rw [hs0]; rfl))
      (by rw [hdev2, hane', hs0])
      (by simp only [setPC_os, writeReg64_os, hos2]; rw [hs0] at htr'; exact htr') ?_
    intro r h0 h1 h2 h8 h9 h10 h11 h12 h14
    by_cases h31 : r = 31#5; · subst h31; rfl
    · simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
      rw [hreg2 r, hreg' r h0 h1 h2 h8 h9 h10 h11, hs0]
      simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9,
        beq_false_of_ne h10, beq_false_of_ne h11, beq_false_of_ne h12, beq_false_of_ne h14]
  by_cases hAllow : allowClean = 0#64
  · refine ls_cbz_true 561 565 .x12 0x10#64 hrun' hpc' hcode' (by rw [hx12', hAllow]) ?_
    exact finish _ (by simp [hrun']) rfl rfl rfl rfl (fun _ => rfl)
  · have havPos : 0 < avail.length := hCond.resolve_left hAllow
    have hx11Ne : s'.cpu.readReg64 .x11 ≠ 0#64 := by
      rw [hx11', Nat.zero_add]
      exact bss_addr_ne_of_disjoint (a := avail.length) (b := 0) (by omega) (by omega) (by decide)
    refine ls_cbz_false 561 .x12 0x10#64 hrun' hpc' hcode' (by rw [hx12']; exact hAllow) ?_
    refine ls_cbnz_true 562 565 .x11 0xc#64 (by simp [hrun']) rfl hcode' (by simp [hx11Ne]) ?_
    exact finish _ (by simp [hrun']) rfl rfl rfl rfl (fun _ => rfl)

-- ============================================================================
-- 4. `fn_write_exact` (`pcAt 569`)
-- ============================================================================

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
  refine pipe_write_loop_full (pcLoop := 572) (pcDone := 587) (offDone := 0x3c#64) (offErr := 0x10#64)
    (by decide) (s0.dev.eintrBudget + len) (s := s0) (src := src) (rem := len) (d1 := d1)
    (Nat.le_refl _) hva (by rw [hs0]; simp [hrun]) (by rw [hs0]; rfl)
    (llmWriteFetches (by rw [hs0]; exact hcode))
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; exact hcr) (by rw [hs0]; exact hfd1) hdk1 hdw1 (by rw [hs0]; exact hopen) ?_
  intro s' hrun' hpc' hmem' hfs' hane' htr' hreg'
  have hcode' : LlmCodeLoaded s'.cpu.mem := hmem' ▸ (by rw [hs0]; exact hcode)
  have hlr' : s'.cpu.readReg64 (.gpr 30#5) = retPc := by
    rw [hreg' 30#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hs0]
    simp [readReg64_writeReg64_gpr, hlr]
  refine ls_movz 587 .x0 0#16 0 0#64 hrun' hpc' hcode' ?_
  refine ls_ret 588 retPc (by simp [hrun']) rfl hcode' (by simp [readReg64_writeReg64_gpr, hlr']) ?_
  refine hcont _ (by simp [hrun']) rfl (by simp [readReg64_writeReg64_gpr])
    (hmem'.trans (by rw [hs0]; rfl)) (hfs'.trans (by rw [hs0]; rfl))
    (hane'.trans (by rw [hs0])) (by rw [hs0] at htr'; exact htr') ?_
  intro r h0 h1 h2 h8 h9 h10 h14
  by_cases h31 : r = 31#5; · subst h31; rfl
  · simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
    rw [hreg' r h0 h1 h2 h8 h9 h10, hs0]
    simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9,
      beq_false_of_ne h10, beq_false_of_ne h14]

end Vane.Proofs.Elf.LlmLeafLoops
