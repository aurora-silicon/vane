module

public import Vane.Proofs.Elf.Llm.StartupShutdownLoad
import Vane.Proofs.Elf.Server.Syscalls
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.Server.LoadLoop
import Vane.Proofs.Elf.Server.Rodata
import all Vane.Proofs.Elf.Llm.Loader
import all Vane.VerifiedHwx
import all Vane.Verify
import all Vane.Proofs.Elf.Llm.StepRules
import Vane.Proofs.Elf.Server.Inv
import Vane.Proofs.Elf.Llm.Inv

public section

/-!
# LLM Startup Load Loop (`Vane.Proofs.Elf.LlmStartupShutdownLoadLoop`)

Load-argument writers, `H16_LOAD_EXT` ioctl preparation, opened-fd recording, and the startup
load loop `llm_load_loop_run` (`pcAt 20 -> 85`). Submodule of `Vane.Proofs.Elf.LlmStartupShutdown`.
-/

namespace Vane.Proofs.Elf.LlmStartupShutdown

open AsmCore
open AsmCore.Process
open Arm64
open Vane.Hwx
open Vane.Verify
open Vane.VerifiedHwx
open Vane.Sections
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Decode
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerSyscalls
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.ServerLoadLoop
open Vane.Proofs.Elf.ServerRodata
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmInv

/-- First half (`67..71`) of `llm_write_load_args`: writes `hwxPtr` and `hwxSize` at `loadArgsOff`. -/
private theorem llm_write_load_args_01 {target : TaskStream.Target} {spec buf srv}
    {P : CompiledLlmPlan spec buf srv} {ctx : LlmLoadedCtx P.L}
    {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {wBase : BitVec 64} {loaded : Nat}
    (hltProgs : loaded < P.L.bundle.progs.length)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt 67)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hx22 : s.cpu.readReg64 (.gpr 22#5) = wBase)
    (hx23 : s.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff)
    (hx25 : s.cpu.readReg64 (.gpr 25#5) = llmRodataAddr (P.L.progTableOff + 80 * loaded))
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = pcAt 72 →
      s'.cpu.mem = (s.cpu.mem.write64 (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)
        (wBase + BitVec.ofNat 64 (P.L.bundle.progs[loaded]'hltProgs).hwxRelOff)).write64
        (llmBssAddr P.L P.L.bundle.bss.loadArgsOff + 8#64)
        (BitVec.ofNat 64 (P.L.bundle.progs[loaded]'hltProgs).hwxSize) →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      s'.cpu.readReg64 .x9 = s.cpu.readReg64 .x9 →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  let p := P.L.bundle.progs[loaded]'hltProgs
  have hB := P.L.bssBounds
  have hTotLe := llmBss_total_le_seg1MemSz P.L
  have hLoadArgsEnd : P.L.bundle.bss.loadArgsOff + 448 ≤ P.L.seg1MemSz := by
    have h1 := hB.region_le_total .loadArgsBlock; dsimp only [LlmBssBounds.regionRange] at h1; omega
  have hcode := hmem.codeLoaded
  have hpt := llmProgTable_read64 hmem hltProgs
  have hSeg0Len : srv.elfBytes.length = P.L.seg0Len := by rw [P.L.elfBytes_eq, baBytes_length, P.L.buf_size]
  have hPtEnd : P.L.progTableOff + 80 * loaded + 80 ≤ P.L.seg0Len := by
    have h := (P.L.progTable_at loaded hltProgs).1
    rw [hSeg0Len, llmProgEntryBytes_length] at h; exact h
  have hFr8 : FrozenRead64 s.cpu.mem (llmRodataAddr (P.L.progTableOff + 80 * loaded) + 8#64) (BitVec.ofNat 64 p.hwxSize) :=
    ⟨hpt.2.1.2, hpt.2.1.1, fun k hk => by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat, llmRodataAddr_add]
      exact llmSeg0_frozen_at hmem (by omega)⟩
  have hcwLA : s.cpu.mem.canWrite (llmBssAddr P.L P.L.bundle.bss.loadArgsOff) 248 = true :=
    hmem.canWrite_bss (by omega)
  refine ls_ldr64 67 .x10 (.gpr 25#5) 0#64 _ (BitVec.ofNat 64 p.hwxRelOff) hrun hpc hcode
    (by simp [hx25]) hpt.1.2 hpt.1.1 ?_
  refine ls_addRegLsl 68 .x10 .x10 (.gpr 22#5) 0 (wBase + BitVec.ofNat 64 p.hwxRelOff) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hx22, BitVec.add_comm]) ?_
  have hcw0 : s.cpu.mem.canWrite (llmBssAddr P.L P.L.bundle.bss.loadArgsOff) 8 = true := by
    simpa using canWrite_subrange hcwLA (off := 0) (sub := 8) (by omega)
  refine ls_str64 69 .x10 (.gpr 23#5) 0#64 (llmBssAddr P.L P.L.bundle.bss.loadArgsOff) (wBase + BitVec.ofNat 64 p.hwxRelOff)
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx23]) (by simp [readReg64_writeReg64_gpr]) hcw0 ?_
  have hfL0 := memFramePreserved_write64 (m := s.cpu.mem) (addr := llmBssAddr P.L P.L.bundle.bss.loadArgsOff)
    (wBase + BitVec.ofNat 64 p.hwxRelOff) hcw0
  have hFr8A := hFr8.of_frame hfL0
  refine ls_ldr64 70 .x10 (.gpr 25#5) 8#64 _ (BitVec.ofNat 64 p.hwxSize) (by simp [hrun]) rfl (hfL0.codeLoaded hcode)
    (by simp [readReg64_writeReg64_gpr, hx25]) hFr8A.1 hFr8A.2.1 ?_
  have hcw8 := hfL0.canWrite (canWrite_subrange hcwLA (off := 8) (sub := 8) (by omega))
  refine ls_str64 71 .x10 (.gpr 23#5) 8#64 (llmBssAddr P.L P.L.bundle.bss.loadArgsOff + 8#64) (BitVec.ofNat 64 p.hwxSize)
    (by simp [hrun]) rfl (hfL0.codeLoaded hcode) (by simp [readReg64_writeReg64_gpr, hx23]) (by simp [readReg64_writeReg64_gpr]) hcw8 ?_
  have hfL1 := hfL0.trans (memFramePreserved_write64 (BitVec.ofNat 64 p.hwxSize) hcw8)
  refine hcont _ (by simp [hrun]) rfl rfl hfL1 rfl rfl (by simp [readReg64_writeReg64_gpr]) ?_
  intro r hr1 hr2
  have hne10 : r ≠ 10#5 := fun h => by subst h; simp at hr1
  have hne31 : r ≠ 31#5 := fun h => by subst h; simp at hr2
  simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr,
    beq_false_of_ne hne10, beq_false_of_ne hne31, Bool.false_eq_true, ↓reduceIte]

/-- Isolated helper for instructions `67..74`: writes the 4 header qwords of
    `H16LoadExtArgs` (`hwxPtr, hwxSize, sectionsPtr, 4`) at `loadArgsOff`, returning at `pcAt 75`. -/
private theorem llm_write_load_args {target : TaskStream.Target} {spec buf srv}
    {P : CompiledLlmPlan spec buf srv} {ctx : LlmLoadedCtx P.L}
    {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {wBase : BitVec 64} {loaded : Nat}
    (hltProgs : loaded < P.L.bundle.progs.length)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt 67)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hx9 : s.cpu.readReg64 .x9 = llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 256))
    (hx22 : s.cpu.readReg64 (.gpr 22#5) = wBase)
    (hx23 : s.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff)
    (hx25 : s.cpu.readReg64 (.gpr 25#5) = llmRodataAddr (P.L.progTableOff + 80 * loaded))
    (hZero : ∀ k < 248, s.cpu.mem.read8 (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + k)) = 0#8)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = pcAt 75 →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      ((readH16LoadExtArgs s'.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).hwxPtr = wBase + BitVec.ofNat 64 (P.L.bundle.progs[loaded]'hltProgs).hwxRelOff ∧
       (readH16LoadExtArgs s'.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).hwxSize = BitVec.ofNat 64 (P.L.bundle.progs[loaded]'hltProgs).hwxSize ∧
       (readH16LoadExtArgs s'.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).sectionsPtr = llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 256) ∧
       (readH16LoadExtArgs s'.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).sectionCount = SECTIONS_COUNT ∧
       (readH16LoadExtArgs s'.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).flags = 0#32 ∧
       (readH16LoadExtArgs s'.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).bankCount = 0#8 ∧
       (readH16LoadExtArgs s'.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).reserved = [0#8, 0#8, 0#8] ∧
       (readH16LoadExtArgs s'.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).externalSurfacesPtr = 0#64 ∧
       (readH16LoadExtArgs s'.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).externalSurfaceCount = 0#32 ∧
       (readH16LoadExtArgs s'.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).externalPad = 0#32) →
      (∀ a, (∀ k < 32, a ≠ llmBssAddr P.L P.L.bundle.bss.loadArgsOff + BitVec.ofNat 64 k) →
        s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  let p := P.L.bundle.progs[loaded]'hltProgs
  let secAddr : BitVec 64 := llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 256)
  have hB := P.L.bssBounds
  have hTotLe := llmBss_total_le_seg1MemSz P.L
  have hLoadArgsEnd : P.L.bundle.bss.loadArgsOff + 448 ≤ P.L.seg1MemSz := by
    have h1 := hB.region_le_total .loadArgsBlock; dsimp only [LlmBssBounds.regionRange] at h1; omega
  have hcwLA : s.cpu.mem.canWrite (llmBssAddr P.L P.L.bundle.bss.loadArgsOff) 248 = true :=
    hmem.canWrite_bss (by omega)
  refine llm_write_load_args_01 hltProgs hrun hpc hmem hx22 hx23 hx25 ?_
  intro s1 h1_run h1_pc h1_mem hf1 h1_os h1_dev h1_x9 h1_reg
  have h1_code : LlmCodeLoaded s1.cpu.mem := hf1.codeLoaded hmem.codeLoaded
  have h1_x23 : s1.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff := by
    rw [h1_reg 23#5 (by decide) (by decide), hx23]
  have hcw16 := hf1.canWrite (canWrite_subrange hcwLA (off := 16) (sub := 8) (by omega))
  refine ls_str64 72 .x9 (.gpr 23#5) 16#64 (llmBssAddr P.L P.L.bundle.bss.loadArgsOff + 16#64) secAddr
    h1_run h1_pc h1_code (by simp [h1_x23]) (by rw [h1_x9, hx9]) hcw16 ?_
  have hf2 := memFramePreserved_write64 (m := s1.cpu.mem) secAddr hcw16
  refine ls_movz 73 .x10 4#16 0 4#64 (by simp [h1_run]) rfl (hf2.codeLoaded h1_code) ?_
  have hcw24 := hf2.canWrite (hf1.canWrite (canWrite_subrange hcwLA (off := 24) (sub := 8) (by omega)))
  refine ls_str64 74 .x10 (.gpr 23#5) 24#64 (llmBssAddr P.L P.L.bundle.bss.loadArgsOff + 24#64) 4#64
    (by simp [h1_run]) rfl (hf2.codeLoaded h1_code) (by simp [readReg64_writeReg64_gpr, h1_x23])
    (by simp [readReg64_writeReg64_gpr]) hcw24 ?_
  have hf3 := hf2.trans (memFramePreserved_write64 4#64 hcw24)
  have hPop := llmReadH16LoadExtArgs_populated P.L (m := s.cpu.mem) (off := P.L.bundle.bss.loadArgsOff)
    (by omega) hZero (wBase + BitVec.ofNat 64 p.hwxRelOff) (BitVec.ofNat 64 p.hwxSize) secAddr
  refine hcont _ (by simp [h1_run]) rfl (hf1.trans hf3) h1_os h1_dev ?_
    (by simp only [setPC_mem, writeReg64_mem, setMem_mem, h1_mem]; exact hPop) ?_
  · intro r hr1 hr2
    have hne10 : r ≠ 10#5 := fun h => by subst h; simp at hr1
    have hne31 : r ≠ 31#5 := fun h => by subst h; simp at hr2
    simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr,
      beq_false_of_ne hne10, beq_false_of_ne hne31, Bool.false_eq_true, ↓reduceIte, h1_reg r hr1 hr2]
  · intro a ha
    simp only [setPC_mem, writeReg64_mem, setMem_mem, h1_mem]
    rw [read8_write64_ne _ _ (fun j hj => by rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, bv64_add_ofNat]; exact ha (24 + j) (by omega)),
        read8_write64_ne _ _ (fun j hj => by rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_add_ofNat]; exact ha (16 + j) (by omega)),
        read8_write64_ne _ _ (fun j hj => by rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat]; exact ha (8 + j) (by omega)),
        read8_write64_ne _ _ (fun j hj => ha j (by omega))]

/-- Isolated helper for instructions `67..79`: populates `H16LoadExtArgs` at `loadArgsOff`
    from `progTable[loaded]`, `wBase`, and `x9 = secAddr`, and loads `ioctl(x26, H16_LOAD_EXT, x23)`
    argument registers, returning at `pcAt 80`. -/
private theorem llm_prep_load_ioctl {target : TaskStream.Target} {spec buf srv}
    {P : CompiledLlmPlan spec buf srv} {ctx : LlmLoadedCtx P.L}
    {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {wBase newFd : BitVec 64} {loaded : Nat}
    (hltProgs : loaded < P.L.bundle.progs.length)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt 67)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hx9 : s.cpu.readReg64 .x9 = llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 256))
    (hx22 : s.cpu.readReg64 (.gpr 22#5) = wBase)
    (hx23 : s.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff)
    (hx25 : s.cpu.readReg64 (.gpr 25#5) = llmRodataAddr (P.L.progTableOff + 80 * loaded))
    (hx26 : s.cpu.readReg64 (.gpr 26#5) = newFd)
    (hZero : ∀ k < 248, s.cpu.mem.read8 (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + k)) = 0#8)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = pcAt 80 →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      s'.cpu.readReg64 .x0 = newFd →
      s'.cpu.readReg64 .x1 = 0xc0f86447#64 →
      s'.cpu.readReg64 .x2 = llmBssAddr P.L P.L.bundle.bss.loadArgsOff →
      s'.cpu.readReg64 .x8 = SYS_IOCTL →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      ((readH16LoadExtArgs s'.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).hwxPtr = wBase + BitVec.ofNat 64 (P.L.bundle.progs[loaded]'hltProgs).hwxRelOff ∧
       (readH16LoadExtArgs s'.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).hwxSize = BitVec.ofNat 64 (P.L.bundle.progs[loaded]'hltProgs).hwxSize ∧
       (readH16LoadExtArgs s'.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).sectionsPtr = llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 256) ∧
       (readH16LoadExtArgs s'.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).sectionCount = SECTIONS_COUNT ∧
       (readH16LoadExtArgs s'.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).flags = 0#32 ∧
       (readH16LoadExtArgs s'.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).bankCount = 0#8 ∧
       (readH16LoadExtArgs s'.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).reserved = [0#8, 0#8, 0#8] ∧
       (readH16LoadExtArgs s'.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).externalSurfacesPtr = 0#64 ∧
       (readH16LoadExtArgs s'.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).externalSurfaceCount = 0#32 ∧
       (readH16LoadExtArgs s'.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).externalPad = 0#32) →
      (∀ a, (∀ k < 32, a ≠ llmBssAddr P.L P.L.bundle.bss.loadArgsOff + BitVec.ofNat 64 k) →
        s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  refine llm_write_load_args hltProgs hrun hpc hmem hx9 hx22 hx23 hx25 hZero ?_
  intro sM hM_run hM_pc hfM hM_os hM_dev hM_reg hPop hM_out
  have hM_code : LlmCodeLoaded sM.cpu.mem := hfM.codeLoaded hmem.codeLoaded
  refine ls_movReg 75 .x0 (.gpr 26#5) newFd hM_run hM_pc hM_code
    (by rw [hM_reg 26#5 (by decide) (by decide), hx26]) ?_
  refine ls_movz 76 .x1 0x6447#16 0 0x6447#64 (by simp [hM_run]) rfl hM_code ?_
  refine ls_movk 77 .x1 0xc0f8#16 16 0xc0f86447#64 (by simp [hM_run]) rfl hM_code (by simp [readReg64_writeReg64_gpr]) ?_
  refine ls_movReg 78 .x2 (.gpr 23#5) (llmBssAddr P.L P.L.bundle.bss.loadArgsOff) (by simp [hM_run]) rfl hM_code
    (by simp [readReg64_writeReg64_gpr, hM_reg 23#5 (by decide) (by decide), hx23]) ?_
  refine ls_movz 79 .x8 29#16 0 SYS_IOCTL (by simp [hM_run]) rfl hM_code ?_
  refine hcont _ (by simp [hM_run]) rfl hfM hM_os hM_dev
    (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr]) ?_ hPop hM_out
  intro r hr1 hr2
  have hne : ∀ k, (k < 16 ∨ 29 ≤ k) → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
    subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1 hr2; omega
  simp [readReg64_writeReg64_gpr, hM_reg r hr1 hr2,
    beq_false_of_ne (hne 0 (Or.inl (by omega)) (by omega)),
    beq_false_of_ne (hne 1 (Or.inl (by omega)) (by omega)),
    beq_false_of_ne (hne 2 (Or.inl (by omega)) (by omega)),
    beq_false_of_ne (hne 8 (Or.inl (by omega)) (by omega)),
    beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega))]

/-- Isolated 6-instruction helper for instructions `29..34`: checks `x0 = newFd ≥ 0`, stores
    `newFd` into `slotFds[loaded]`, saves `x26 = newFd`, and increments `x21 := loaded + 1`. -/
private theorem llm_record_opened_fd {target : TaskStream.Target} {spec buf srv}
    {P : CompiledLlmPlan spec buf srv} {ctx : LlmLoadedCtx P.L}
    {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {loaded : Nat}
    (hlt : loaded < P.L.bundle.numProgs)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt 29)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hx0 : s.cpu.readReg64 .x0 = BitVec.ofNat 64 (5 + loaded))
    (hx20 : s.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff)
    (hx21 : s.cpu.readReg64 (.gpr 21#5) = BitVec.ofNat 64 loaded)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = pcAt 35 →
      s'.cpu.mem = s.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * loaded)) (BitVec.ofNat 64 (5 + loaded)) →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      s'.cpu.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (loaded + 1) →
      s'.cpu.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (5 + loaded) →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 21#5 → r ≠ 26#5 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hProgsLe : P.L.bundle.numProgs ≤ LLM_MAX_PROGRAM_SLOTS := P.L.numProgs_eq ▸ P.L.numProgs_le
  have hMaxSlotsV : LLM_MAX_PROGRAM_SLOTS = 1019 := rfl
  have hB := P.L.bssBounds
  have hTotLe := llmBss_total_le_seg1MemSz P.L
  have hSlotFdsEnd : P.L.bundle.bss.slotFdsOff + P.L.bundle.numProgs * 8 ≤ P.L.seg1MemSz := by
    have h1 := hB.region_le_total .slotFds; dsimp only [LlmBssBounds.regionRange] at h1; omega
  let newFd : BitVec 64 := BitVec.ofNat 64 (5 + loaded)
  have hcode := hmem.codeLoaded
  have hNewFdLt263 : newFd.toNat < 2 ^ 63 := by
    simp only [newFd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 5 + loaded < 2 ^ 64 by omega)]; omega
  have hSlotAddr : llmBssAddr P.L P.L.bundle.bss.slotFdsOff + (BitVec.ofNat 64 loaded <<< (3 % 64)) =
      llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * loaded) := by
    have hsh : BitVec.ofNat 64 loaded <<< (3 % 64) = BitVec.ofNat 64 (8 * loaded) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show loaded < 2 ^ 64 by omega), Nat.shiftLeft_eq]
      rw [show 2 ^ (3 % 64) = 8 by decide, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [hsh, llmBssAddr_add]
  have hcwSlotFd : s.cpu.mem.canWrite (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * loaded)) 8 = true :=
    hmem.canWrite_bss (by omega)
  refine ls_cmpImm 29 .x0 0#12 false hrun hpc hcode ?_
  refine ls_bCond_false 30 .LT 0x77c#64 (by simp [hrun]) rfl hcode
    (by simpa [hx0] using condHolds_lt_of_lt_2_63 hNewFdLt263) ?_
  refine ls_addRegLsl 31 .x9 (.gpr 20#5) (.gpr 21#5) 3 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * loaded))
    (by simp [hrun]) rfl hcode (by simp [hx20, hx21, hSlotAddr]) ?_
  refine ls_str64 32 .x0 .x9 0#64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * loaded)) newFd
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, hx0, newFd]) hcwSlotFd ?_
  have hfSlot := memFramePreserved_write64 (m := s.cpu.mem) (addr := llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * loaded)) newFd hcwSlotFd
  have hcodeS := hfSlot.codeLoaded hcode
  refine ls_movReg 33 (.gpr 26#5) .x0 newFd (by simp [hrun]) rfl hcodeS (by simp [readReg64_writeReg64_gpr, hx0, newFd]) ?_
  refine ls_addImm 34 (.gpr 21#5) (.gpr 21#5) 1#12 false (BitVec.ofNat 64 (loaded + 1)) (by simp [hrun]) rfl hcodeS
    (by simp [readReg64_writeReg64_gpr, hx21]; apply BitVec.eq_of_toNat_eq; simp) ?_
  refine hcont _ (by simp [hrun]) rfl rfl hfSlot rfl rfl
    (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr, newFd]) ?_
  intro r hr1 hr2 h21 h26
  have hne9 : r ≠ 9#5 := fun h => by subst h; simp at hr1
  have hne31 : r ≠ 31#5 := fun h => by subst h; simp at hr2
  simp only [setPC_readReg64, setPState_readReg64, setMem_readReg64, readReg64_writeReg64_gpr,
    beq_false_of_ne hne9, beq_false_of_ne hne31, beq_false_of_ne h21, beq_false_of_ne h26,
    Bool.false_eq_true, ↓reduceIte]

/-- Phase 1a of one startup load iteration (`pcAt 20 → 80`): checks `loaded < numProgs`, opens
    the ANE device fd `5 + loaded`, records it in `slotFds[loaded]`, zeroes `loadArgs`, builds the
    4 `H16Section` descriptors, and prepares `H16LoadExtArgs` + ioctl registers. -/
private theorem llm_load_open_to_ioctl {spec buf srv}
    {P : CompiledLlmPlan spec buf srv} {ctx : LlmLoadedCtx P.L}
    {done : VaneState → List VaneEffect → Prop}
    {wBase : BitVec 64} {wt : ExternalWeightsState} {shm : ShmSlotState}
    {loaded : Nat} (hlt : loaded < P.L.bundle.numProgs)
    {s : VaneState} {tr : List VaneEffect}
    (hpc : s.cpu.pc = pcAt 20)
    (hinv : LlmPreShmInv P ctx s tr loaded wBase wt shm)
    (hcont : ∀ sPreI,
      sPreI.cpu.status = .Running →
      sPreI.cpu.pc = pcAt 80 →
      MemFramePreserved s.cpu.mem sPreI.cpu.mem →
      (∃ entry : AsmCore.FdEntry, entry.kind = .custom ANE_FD_TAG ∧
        sPreI.cpu.os = s.cpu.os.setFs (s.cpu.os.fs.setFd (BitVec.ofNat 64 (5 + loaded)) (some entry))) →
      sPreI.dev = s.dev.setAne (s.dev.ane.setSlot (BitVec.ofNat 64 (5 + loaded)) (some none)) →
      sPreI.cpu.readReg64 .x0 = BitVec.ofNat 64 (5 + loaded) →
      sPreI.cpu.readReg64 .x1 = 0xc0f86447#64 →
      sPreI.cpu.readReg64 .x2 = llmBssAddr P.L P.L.bundle.bss.loadArgsOff →
      sPreI.cpu.readReg64 .x8 = SYS_IOCTL →
      sPreI.cpu.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (loaded + 1) →
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 21#5 → r ≠ 26#5 →
        sPreI.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      ((readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).hwxPtr = wBase + BitVec.ofNat 64 (P.L.bundle.progs[loaded]'(P.progsLen.symm ▸ hlt)).hwxRelOff ∧
       (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).hwxSize = BitVec.ofNat 64 (P.L.bundle.progs[loaded]'(P.progsLen.symm ▸ hlt)).hwxSize ∧
       (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).sectionsPtr = llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 256) ∧
       (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).sectionCount = SECTIONS_COUNT ∧
       (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).flags = 0#32 ∧
       (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).bankCount = 0#8 ∧
       (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).reserved = [0#8, 0#8, 0#8] ∧
       (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).externalSurfacesPtr = 0#64 ∧
       (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).externalSurfaceCount = 0#32 ∧
       (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).externalPad = 0#32) →
      readLoadSections sPreI.cpu.mem (readH16Sections sPreI.cpu.mem (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).sectionsPtr 4) =
        .ok (P.progVh loaded (P.progsLen.symm ▸ hlt)).sections →
      (∀ off, off < P.L.seg1MemSz →
        (off < P.L.bundle.bss.loadArgsOff ∨ P.L.bundle.bss.loadArgsOff + 448 ≤ off) →
        sPreI.cpu.mem.read8 (llmBssAddr P.L off) =
          (s.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * loaded)) (BitVec.ofNat 64 (5 + loaded))).read8 (llmBssAddr P.L off)) →
      VaneServerStepReachesTrace .h17 done sPreI (tr ++ [.ane (.aneOpen (BitVec.ofNat 64 (5 + loaded)))])) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hProgsLe : P.L.bundle.numProgs ≤ LLM_MAX_PROGRAM_SLOTS := P.L.numProgs_eq ▸ P.L.numProgs_le
  have hMaxSlotsV : LLM_MAX_PROGRAM_SLOTS = 1019 := rfl
  have hMaxFds : AsmCore.FsState.maxOpenFds = 1024 := rfl
  have hB := P.L.bssBounds
  have hTotLe := llmBss_total_le_seg1MemSz P.L
  have hLoadArgsEnd : P.L.bundle.bss.loadArgsOff + 448 ≤ P.L.bundle.bss.reqBufOff := hB.loadArgs_le_reqBuf
  have hReqEnd : P.L.bundle.bss.reqBufOff ≤ P.L.seg1MemSz := by
    have h1 := hB.region_le_total .reqBuf; dsimp only [LlmBssBounds.regionRange] at h1; omega
  have hltProgs : loaded < P.L.bundle.progs.length := P.progsLen.symm ▸ hlt
  have hcode := hinv.memOk.codeLoaded
  have hcfg0 := llmCfg_read64_at hinv.memOk 0 (by decide)
  have hcfg0V : P.L.cfg_fields[0]'(P.L.cfg_fields_len ▸ (by decide : 0 < LLM_CFG_U64_COUNT)) =
      SEG0_VADDR + P.L.devPathOff := by simp [P.L.cfg_fields_eq]
  rw [hcfg0V] at hcfg0
  refine ls_cmpReg 20 (.gpr 21#5) (.gpr 24#5) hinv.running hpc hcode ?_
  refine ls_bCond_false 21 .CS 0x100#64 (by simp [hinv.running]) rfl hcode
    (by simp only [setPC_pstate, setPState_pstate, hinv.x21, hinv.x24]; exact conditionHolds_cs_false hlt (by omega)) ?_
  refine ls_movn 22 .x0 99#16 0 (~~~99#64) (by simp [hinv.running]) rfl hcode ?_
  refine ls_ldr64 23 .x1 (.gpr 19#5) 0#64 (BitVec.ofNat 64 (LLM_CFG_VADDR + 8 * 0)) (llmRodataAddr P.L.devPathOff)
    (by simp [hinv.running]) rfl hcode (by simp [readReg64_writeReg64_gpr, hinv.x19]) hcfg0.2 hcfg0.1 ?_
  refine ls_movz 24 .x2 0x0002#16 0 0x0002#64 (by simp [hinv.running]) rfl hcode ?_
  refine ls_movk 25 .x2 0x0008#16 16 0x80002#64 (by simp [hinv.running]) rfl hcode (by simp [readReg64_writeReg64_gpr]) ?_
  refine ls_movz 26 .x3 0#16 0 0#64 (by simp [hinv.running]) rfl hcode ?_
  refine ls_movz 27 .x8 56#16 0 SYS_OPENAT (by simp [hinv.running]) rfl hcode ?_
  apply srv_with_state; intro sPreO hsPreO
  let newFd : BitVec 64 := BitVec.ofNat 64 (5 + loaded)
  have hAlloc : sPreO.cpu.os.fs.allocFd = some newFd := by
    rw [hsPreO]
    apply llm_allocFd_next
      (by rcases hinv.fd3 with ⟨d3, h, _⟩; exact ⟨d3, h⟩)
      (by rcases hinv.fd4 with ⟨d4, h, _⟩; exact ⟨d4, h⟩)
      (fun j hj => by
        have ha := hinv.aneOpen j hj; unfold isAneFd at ha
        cases hd : s.cpu.os.fs.fds (BitVec.ofNat 64 (5 + j)) with
        | none => simp [hd] at ha
        | some _ => rfl)
      (hinv.fdsFree (5 + loaded) (Nat.le_refl _) (by omega))
      (by omega)
  refine step_srv_openat_ok (idx := 28) (fd := newFd)
    (by rw [hsPreO]; exact hinv.running) (by rw [hsPreO]; rfl)
    (by rw [hsPreO]; exact hcode.fetch_eq (idx := 28) (by decide) rfl)
    (by rw [hsPreO]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreO]; simp [readReg64_writeReg64_gpr]; exact llmRodata_readCString_devPath hinv.memOk)
    (by rw [hsPreO]; exact hinv.deviceFaultNone)
    (by rw [hsPreO]; simp [readReg64_writeReg64_gpr]; decide)
    (by rw [hsPreO]; exact hasClosedFreeStdioSlot_of_zero hinv.stdioClosed0)
    hAlloc ?_
  intro sveO _
  apply srv_with_state; intro sO hsO
  have hO_run : sO.cpu.status = .Running := by rw [hsO]; simp [hsPreO, hinv.running]
  have hO_mem : sO.cpu.mem = s.cpu.mem := by rw [hsO, hsPreO]; rfl
  have hO_code : LlmCodeLoaded sO.cpu.mem := hO_mem ▸ hcode
  have hO_x0 : sO.cpu.readReg64 .x0 = newFd := by rw [hsO]; simp [syscallRetState_readReg64]
  have hO_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 8#5 →
      sO.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h3 h8 => by
    rw [hsO, hsPreO]; by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
        beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h8]
  have hO_x20 : sO.cpu.readReg64 (.gpr 20#5) = llmBssAddr P.L P.L.bundle.bss.slotFdsOff := by
    rw [hO_reg 20#5 (by decide) (by decide) (by decide) (by decide) (by decide), hinv.x20]
  have hO_x21 : sO.cpu.readReg64 (.gpr 21#5) = BitVec.ofNat 64 loaded := by
    rw [hO_reg 21#5 (by decide) (by decide) (by decide) (by decide) (by decide), hinv.x21]
  have hO_x23 : sO.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff := by
    rw [hO_reg 23#5 (by decide) (by decide) (by decide) (by decide) (by decide), hinv.x23]
  have hO_x22 : sO.cpu.readReg64 (.gpr 22#5) = wBase := by
    rw [hO_reg 22#5 (by decide) (by decide) (by decide) (by decide) (by decide), hinv.x22]
  have hO_x25 : sO.cpu.readReg64 (.gpr 25#5) = llmRodataAddr (P.L.progTableOff + 80 * loaded) := by
    rw [hO_reg 25#5 (by decide) (by decide) (by decide) (by decide) (by decide), hinv.x25]
  refine llm_record_opened_fd hlt hO_run (by rw [hsO]; rfl) (hO_mem ▸ hinv.memOk) hO_x0 hO_x20 hO_x21 ?_
  intro sB hB_run hB_pc hB_mem hfSlot hB_os hB_dev hB_x21 hB_x26 hB_reg
  have hB_code : LlmCodeLoaded sB.cpu.mem := hfSlot.codeLoaded hO_code
  refine ls_movReg 35 .x0 (.gpr 23#5) (llmBssAddr P.L P.L.bundle.bss.loadArgsOff) hB_run hB_pc hB_code
    (by rw [hB_reg 23#5 (by decide) (by decide) (by decide) (by decide), hO_x23]) ?_
  refine ls_movz 36 .x1 248#16 0 (BitVec.ofNat 64 (8 * 31)) (by simp [hB_run]) rfl hB_code ?_
  refine ls_bl 37 527 0x7a8#64 (by simp [hB_run]) rfl hB_code ?_
  have hcwLoadArgs : sB.cpu.mem.canWrite (llmBssAddr P.L P.L.bundle.bss.loadArgsOff) (8 * 31) = true :=
    hfSlot.canWrite (hO_mem ▸ hinv.memOk.canWrite_bss (by omega))
  refine fn_memzero8_spec 31 (dst := llmBssAddr P.L P.L.bundle.bss.loadArgsOff) (retPc := pcAt 38) (by omega)
    (by simp [hB_run]) rfl hB_code (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr]) hcwLoadArgs ?_
  intro sZ hZ_run hZ_pc hfZ hZ_zero hZ_out hZ_os hZ_dev hZ_reg
  simp only [setPC_mem, writeReg64_mem] at hfZ hZ_out
  have hfOZ : MemFramePreserved sO.cpu.mem sZ.cpu.mem := hfSlot.trans hfZ
  have hZ_memOk : LlmMemOk P.L ctx sZ.cpu.mem := llmMemOk_of_frame (hO_mem ▸ hinv.memOk) hfOZ
  have hZ_x22 : sZ.cpu.readReg64 (.gpr 22#5) = wBase := by
    rw [hZ_reg 22#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hB_reg 22#5 (by decide) (by decide) (by decide) (by decide), hO_x22]
  have hZ_x23 : sZ.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff := by
    rw [hZ_reg 23#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hB_reg 23#5 (by decide) (by decide) (by decide) (by decide), hO_x23]
  have hZ_x25 : sZ.cpu.readReg64 (.gpr 25#5) = llmRodataAddr (P.L.progTableOff + 80 * loaded) := by
    rw [hZ_reg 25#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hB_reg 25#5 (by decide) (by decide) (by decide) (by decide), hO_x25]
  have hZ_x26 : sZ.cpu.readReg64 (.gpr 26#5) = newFd := by
    rw [hZ_reg 26#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hB_x26, newFd]
  let secAddr : BitVec 64 := llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 256)
  have hSecOff : ∀ k : Nat, secAddr + BitVec.ofNat 64 k = llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 256 + k) :=
    fun k => llmBssAddr_add P.L _ k
  refine llm_build_4_sections hltProgs hZ_run hZ_pc hZ_memOk hZ_x22 hZ_x23 hZ_x25 ?_
  intro sS3 hS3_run hS3_pc hfSecs hS3_os hS3_dev hS3_x9 hS3_reg hS3_r0 hS3_r1 hS3_r2 hS3_r3 hS3_outSecs
  have hS3_memOk : LlmMemOk P.L ctx sS3.cpu.mem := llmMemOk_of_frame hZ_memOk hfSecs
  have hS3_x22 : sS3.cpu.readReg64 (.gpr 22#5) = wBase := by rw [hS3_reg 22#5 (by decide) (by decide), hZ_x22]
  have hS3_x23 : sS3.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff := by
    rw [hS3_reg 23#5 (by decide) (by decide), hZ_x23]
  have hS3_x25 : sS3.cpu.readReg64 (.gpr 25#5) = llmRodataAddr (P.L.progTableOff + 80 * loaded) := by
    rw [hS3_reg 25#5 (by decide) (by decide), hZ_x25]
  have hS3_x26 : sS3.cpu.readReg64 (.gpr 26#5) = newFd := by
    rw [hS3_reg 26#5 (by decide) (by decide), hZ_x26]
  have hZeroS3 : ∀ k < 248, sS3.cpu.mem.read8 (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + k)) = 0#8 := by
    intro k hk
    rw [hS3_outSecs _ fun j hj => by
      rw [hSecOff j]
      exact llmBss_addr_ne_of_disj P.L (by omega) (by omega) (Or.inl (by omega)) hk hj]
    have h0 := hZ_zero k (by omega)
    rwa [llmBssAddr_add] at h0
  refine llm_prep_load_ioctl hltProgs hS3_run hS3_pc hS3_memOk hS3_x9 hS3_x22 hS3_x23 hS3_x25 hS3_x26 hZeroS3 ?_
  intro sPreI hPreI_run hPreI_pc hfL3 hPreI_os1 hPreI_dev1 hPreI_x0 hPreI_x1 hPreI_x2 hPreI_x8 hPreI_reg hArgsPop hPreI_out32
  have hfO_I : MemFramePreserved sO.cpu.mem sPreI.cpu.mem := (hfOZ.trans hfSecs).trans hfL3
  have hPreI_wtOk : WeightsMappedOk P.L sPreI.cpu.mem wBase srv.bundleBytes.size :=
    weightsMappedOk_of_frame (hO_mem ▸ hinv.wtMapped) hfO_I
  have hPreI_os : sPreI.cpu.os = sO.cpu.os := hPreI_os1.trans (hS3_os.trans (hZ_os.trans hB_os))
  have hPreI_dev : sPreI.dev = sO.dev := hPreI_dev1.trans (hS3_dev.trans (hZ_dev.trans hB_dev))
  have hPreI_secRead : ∀ off, off < 64 → sPreI.cpu.mem.read8 (secAddr + BitVec.ofNat 64 off) = sS3.cpu.mem.read8 (secAddr + BitVec.ofNat 64 off) := by
    intro off hoff
    exact hPreI_out32 _ fun k hk => by
      rw [hSecOff off, llmBssAddr_add]
      exact llmBss_addr_ne_of_disj P.L (by omega) (by omega) (Or.inr (by omega)) hoff hk
  have hSecPres : ∀ (off : Nat), off + 16 ≤ 64 →
      readH16Section sPreI.cpu.mem (secAddr + BitVec.ofNat 64 off) =
      readH16Section sS3.cpu.mem (secAddr + BitVec.ofNat 64 off) := fun off hoff =>
    readH16Section_eq_of_read8 fun k hk => by
      rw [BitVec.add_assoc, bv64_add_ofNat]; exact hPreI_secRead (off + k) (by omega)
  have hReadSecs : readLoadSections sPreI.cpu.mem (readH16Sections sPreI.cpu.mem (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).sectionsPtr 4) =
      .ok (P.progVh loaded hltProgs).sections := by
    rw [hArgsPop.2.2.1]
    exact llmReadLoadSections_from_weights hPreI_wtOk (P.progBounds loaded hltProgs)
      (by simpa using (hSecPres 0 (by omega)).trans (by simpa using hS3_r0))
      ((hSecPres 16 (by omega)).trans hS3_r1)
      ((hSecPres 32 (by omega)).trans hS3_r2)
      ((hSecPres 48 (by omega)).trans hS3_r3)
  have hMemPresOutside : ∀ off, off < P.L.seg1MemSz →
      (off < P.L.bundle.bss.loadArgsOff ∨ P.L.bundle.bss.loadArgsOff + 448 ≤ off) →
      sPreI.cpu.mem.read8 (llmBssAddr P.L off) =
        (s.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * loaded)) newFd).read8 (llmBssAddr P.L off) := by
    intro off hoff hOutLA
    have hDisjLA : ∀ start len, P.L.bundle.bss.loadArgsOff ≤ start → start + len ≤ P.L.bundle.bss.loadArgsOff + 448 →
        ∀ k < len, llmBssAddr P.L off ≠ llmBssAddr P.L start + BitVec.ofNat 64 k := by
      intro start len hs1 hs2 k hk
      rw [llmBssAddr_add]
      simpa using llmBss_addr_ne_of_disj P.L (a := off) (alen := 1) (b := start) (blen := len) (i := 0)
        (by omega) (by omega)
        (by unfold BssRangesDisjoint; omega)
        (by omega) hk
    rw [hPreI_out32 _ (hDisjLA P.L.bundle.bss.loadArgsOff 32 (Nat.le_refl _) (by omega)),
        hS3_outSecs _ (hDisjLA (P.L.bundle.bss.loadArgsOff + 256) 64 (by omega) (by omega))]
    exact (hZ_out _ (hDisjLA P.L.bundle.bss.loadArgsOff 248 (Nat.le_refl _) (by omega))).trans (by rw [hB_mem, hO_mem])
  refine hcont sPreI hPreI_run hPreI_pc (hO_mem ▸ hfO_I)
    ⟨_, rfl, by rw [hPreI_os, hsO, hsPreO]; rfl⟩
    (by rw [hPreI_dev, hsO, hsPreO])
    hPreI_x0 hPreI_x1 hPreI_x2 hPreI_x8
    (by rw [hPreI_reg 21#5 (by decide) (by decide), hS3_reg 21#5 (by decide) (by decide), hZ_reg 21#5 (by decide) (by decide)]
        simp [readReg64_writeReg64_gpr, hB_x21])
    (fun r hr1 hr2 h21 h26 => by
      have hne : ∀ k, (k < 16 ∨ 29 ≤ k) → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
        subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1 hr2; omega
      rw [hPreI_reg r (by omega) (by omega), hS3_reg r (by omega) (by omega),
          hZ_reg r (hne 0 (Or.inl (by omega)) (by omega)) (hne 1 (Or.inl (by omega)) (by omega))]
      simp only [setPC_readReg64, readReg64_writeReg64_gpr,
        beq_false_of_ne (hne 0 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 1 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
        Bool.false_eq_true, ↓reduceIte]
      rw [hB_reg r (by omega) (by omega) h21 h26]
      exact hO_reg r (hne 0 (Or.inl (by omega)) (by omega)) (hne 1 (Or.inl (by omega)) (by omega))
        (hne 2 (Or.inl (by omega)) (by omega)) (hne 3 (Or.inl (by omega)) (by omega))
        (hne 8 (Or.inl (by omega)) (by omega)))
    hArgsPop hReadSecs hMemPresOutside

/-- Phase 1b of one startup load iteration (`pcAt 80 → 20`): issues `IOCTL_ANE_H16_LOAD_EXT`,
    verifies `x0 ≥ 0`, advances `x25 += 80`, branches back to `pcAt 20`, and re-establishes
    `LlmPreShmInv` for `loaded + 1`. -/
private theorem llm_load_ioctl_and_advance {spec buf srv}
    {P : CompiledLlmPlan spec buf srv} {ctx : LlmLoadedCtx P.L}
    {done : VaneState → List VaneEffect → Prop}
    {wBase : BitVec 64} {wt : ExternalWeightsState} {shm : ShmSlotState}
    {loaded : Nat} (hlt : loaded < P.L.bundle.numProgs)
    {s sPreI : VaneState} {tr : List VaneEffect} {entry : AsmCore.FdEntry}
    (hinv : LlmPreShmInv P ctx s tr loaded wBase wt shm)
    (hPreI_run : sPreI.cpu.status = .Running)
    (hPreI_pc : sPreI.cpu.pc = pcAt 80)
    (hfS_I : MemFramePreserved s.cpu.mem sPreI.cpu.mem)
    (hEntryKind : entry.kind = .custom ANE_FD_TAG)
    (hPreI_os : sPreI.cpu.os = s.cpu.os.setFs (s.cpu.os.fs.setFd (BitVec.ofNat 64 (5 + loaded)) (some entry)))
    (hPreI_dev : sPreI.dev = s.dev.setAne (s.dev.ane.setSlot (BitVec.ofNat 64 (5 + loaded)) (some none)))
    (hPreI_x0 : sPreI.cpu.readReg64 .x0 = BitVec.ofNat 64 (5 + loaded))
    (hPreI_x1 : sPreI.cpu.readReg64 .x1 = 0xc0f86447#64)
    (hPreI_x2 : sPreI.cpu.readReg64 .x2 = llmBssAddr P.L P.L.bundle.bss.loadArgsOff)
    (hPreI_x8 : sPreI.cpu.readReg64 .x8 = SYS_IOCTL)
    (hPreI_x21 : sPreI.cpu.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (loaded + 1))
    (hPreI_reg : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 21#5 → r ≠ 26#5 →
      sPreI.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hArgsPop :
      let hltProgs : loaded < P.L.bundle.progs.length := P.progsLen.symm ▸ hlt
      (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).hwxPtr = wBase + BitVec.ofNat 64 (P.L.bundle.progs[loaded]'hltProgs).hwxRelOff ∧
      (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).hwxSize = BitVec.ofNat 64 (P.L.bundle.progs[loaded]'hltProgs).hwxSize ∧
      (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).sectionsPtr = llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 256) ∧
      (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).sectionCount = SECTIONS_COUNT ∧
      (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).flags = 0#32 ∧
      (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).bankCount = 0#8 ∧
      (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).reserved = [0#8, 0#8, 0#8] ∧
      (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).externalSurfacesPtr = 0#64 ∧
      (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).externalSurfaceCount = 0#32 ∧
      (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).externalPad = 0#32)
    (hReadSecs : readLoadSections sPreI.cpu.mem (readH16Sections sPreI.cpu.mem (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).sectionsPtr 4) =
      .ok (P.progVh loaded (P.progsLen.symm ▸ hlt)).sections)
    (hMemPresOutside0 : ∀ off, off < P.L.seg1MemSz →
      (off < P.L.bundle.bss.loadArgsOff ∨ P.L.bundle.bss.loadArgsOff + 448 ≤ off) →
      sPreI.cpu.mem.read8 (llmBssAddr P.L off) =
        (s.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * loaded)) (BitVec.ofNat 64 (5 + loaded))).read8 (llmBssAddr P.L off))
    (hcont : ∀ sN,
      sN.cpu.pc = pcAt 20 →
      LlmPreShmInv P ctx sN ((tr ++ [.ane (.aneOpen (BitVec.ofNat 64 (5 + loaded)))]) ++ [.ane (.aneLoad (BitVec.ofNat 64 (5 + loaded)) (P.progVh loaded (P.progsLen.symm ▸ hlt)).hwx)]) (loaded + 1) wBase wt shm →
      VaneServerStepReachesTrace .h17 done sN ((tr ++ [.ane (.aneOpen (BitVec.ofNat 64 (5 + loaded)))]) ++ [.ane (.aneLoad (BitVec.ofNat 64 (5 + loaded)) (P.progVh loaded (P.progsLen.symm ▸ hlt)).hwx)])) :
    VaneServerStepReachesTrace .h17 done sPreI (tr ++ [.ane (.aneOpen (BitVec.ofNat 64 (5 + loaded)))]) := by
  have hProgsLe : P.L.bundle.numProgs ≤ LLM_MAX_PROGRAM_SLOTS := P.L.numProgs_eq ▸ P.L.numProgs_le
  have hMaxSlotsV : LLM_MAX_PROGRAM_SLOTS = 1019 := rfl
  have hMaxFds : AsmCore.FsState.maxOpenFds = 1024 := rfl
  have hB := P.L.bssBounds
  have hTotLe := llmBss_total_le_seg1MemSz P.L
  have hSlotFdsLe : P.L.bundle.bss.slotFdsOff + P.L.bundle.numProgs * 8 ≤ P.L.bundle.bss.loadArgsOff := by
    have := hB.slotFds_le_loadArgs; rw [hB.slotFdsOff_eq]; omega
  have hLoadArgsEnd : P.L.bundle.bss.loadArgsOff + 448 ≤ P.L.bundle.bss.reqBufOff := hB.loadArgs_le_reqBuf
  have hReqEnd : P.L.bundle.bss.reqBufOff ≤ P.L.seg1MemSz := by
    have h1 := hB.region_le_total .reqBuf; dsimp only [LlmBssBounds.regionRange] at h1; omega
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hltProgs : loaded < P.L.bundle.progs.length := P.progsLen.symm ▸ hlt
  let newFd : BitVec 64 := BitVec.ofNat 64 (5 + loaded)
  let p := P.L.bundle.progs[loaded]'hltProgs
  let vh := P.progVh loaded hltProgs
  have hpb : LlmProgBound srv.bundleBytes p vh := P.progBounds loaded hltProgs
  have hPreI_memOk : LlmMemOk P.L ctx sPreI.cpu.mem := llmMemOk_of_frame hinv.memOk hfS_I
  have hPreI_wtOk : WeightsMappedOk P.L sPreI.cpu.mem wBase srv.bundleBytes.size :=
    weightsMappedOk_of_frame hinv.wtMapped hfS_I
  have hPreI_code := hPreI_memOk.codeLoaded
  rcases hArgsPop with ⟨hAP_ptr, hAP_sz, hAP_sec, hAP_cnt, hAP_flg, hAP_bk, hAP_res, hAP_ep, hAP_ec, hAP_epad⟩
  have hHwxRd := hPreI_wtOk.bytesAt_mem hpb.hHwxAt
  rw [baBytes_length, ← hpb.hHwxSz] at hHwxRd
  have hHwxSzLt : p.hwxSize < 2 ^ 64 := by
    have hfit := hpb.hHwxAt.1; rw [baBytes_length, baBytes_length, ← hpb.hHwxSz] at hfit
    have := P.L.bundleSize_le; have : MAX_LLM_BUNDLE_BYTES = 4 * 1024 * 1024 * 1024 := rfl; omega
  have hHwxToNat : (BitVec.ofNat 64 p.hwxSize).toNat = p.hwxSize := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hHwxSzLt]
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hWtVa := hPreI_wtOk.vaLimit
  have hHwxFit : p.hwxRelOff + p.hwxSize ≤ srv.bundleBytes.size := by
    have := hpb.hHwxAt.1; rwa [baBytes_length, baBytes_length, ← hpb.hHwxSz] at this
  have hHwxRng : userRangeOk (wBase + BitVec.ofNat 64 p.hwxRelOff) p.hwxSize = true := by
    unfold userRangeOk
    have htn : (wBase + BitVec.ofNat 64 p.hwxRelOff).toNat = wBase.toNat + p.hwxRelOff := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [htn]; simp; omega
  have hBssRng : ∀ off len, off + len ≤ P.L.seg1MemSz → userRangeOk (llmBssAddr P.L off) len = true := by
    intro off len hfit; unfold userRangeOk llmBssAddr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega
  have hSeal := hpb.hSeal
  have hTgtEq : vh.info.target = .h17 := hpb.hTarget
  have hSealBase : sealHwx vh.hwx vh.sections = .ok vh := by
    unfold sealHwxWithTarget at hSeal
    cases hs : sealHwx vh.hwx vh.sections with
    | error _ => simp [hs, bind, Except.bind] at hSeal
    | ok v =>
      simp only [hs, bind, Except.bind] at hSeal
      by_cases hne : (v.info.target != .h17) = true
      · simp [hne] at hSeal
      · simp only [hne, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hSeal
        subst hSeal; rfl
  have hSealUnp : validateHwx vh.hwx = .ok vh.info ∧
      (∃ summary fps, verifyHwxTasksWithFootprints vh.hwx vh.info true = .ok (summary, fps)) ∧
      validateSectionsWithInfo vh.info vh.sections = .ok () := by
    unfold sealHwx verifyHwxTasksSummary at hSealBase
    cases hv : validateHwx vh.hwx with
    | error _ => simp [hv, bind, Except.bind] at hSealBase
    | ok inf =>
      simp only [hv, bind, Except.bind] at hSealBase
      cases h2 : verifyHwxTasksWithFootprints vh.hwx inf true with
      | error _ => simp [h2, Except.map] at hSealBase
      | ok p2 =>
        simp only [h2, Except.map] at hSealBase
        cases h3 : validateSectionsWithInfo inf vh.sections with
        | error _ => simp [h3] at hSealBase
        | ok _ =>
          simp only [h3, pure, Except.pure, Except.ok.injEq] at hSealBase
          have hInf : inf = vh.info := congrArg VerifiedHwx.info hSealBase
          subst hInf
          exact ⟨rfl, ⟨p2.1, p2.2, h2⟩, h3⟩
  rcases hSealUnp with ⟨hValHwx, ⟨summary, fps, hVerEq⟩, hSecV⟩
  have hFdNonneg : (newFd.truncate 32).slt 0#32 = false := bv64_fd_trunc_nonneg (by omega)
  have hFdZE : (newFd.truncate 32).zeroExtend 64 = newFd := by
    apply BitVec.eq_of_toNat_eq; simp only [newFd, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 5 + loaded < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 5 + loaded < 2 ^ 32 by omega)]
  have hNewFdAne : isAneFd sPreI.cpu.os newFd = true := by
    rw [hPreI_os]; unfold isAneFd; simp [LinuxOsState.setFs, setFd_fds_eq, newFd, hEntryKind]; rfl
  have hNewFdSlot : sPreI.dev.ane.slots newFd = some none := by
    rw [hPreI_dev]; simp [VaneDeviceState.setAne, AneDeviceState.setSlot, newFd]
  have hLA248 : H16_LOAD_EXT_ARGS_SIZE = 248 := rfl
  have hSec16 : H16_SECTION_SIZE = 16 := rfl
  refine step_srv_ioctl_load_ext (target := .h17) (idx := 80) (fd := newFd)
    (argPtr := llmBssAddr P.L P.L.bundle.bss.loadArgsOff)
    (secs := vh.sections) (hwxBytes := vh.hwx) (info := vh.info) (summary := summary) (fps := fps)
    hPreI_run hPreI_pc
    (hPreI_pc ▸ hPreI_code.fetch_eq (idx := 80) (by decide) rfl)
    hPreI_x8
    (by rw [hPreI_x0]; exact hFdNonneg)
    (by rw [hPreI_x0]; exact hFdZE)
    hNewFdAne
    (by rw [hPreI_x1]; decide)
    hPreI_x2
    hNewFdSlot rfl
    (hBssRng _ _ (by omega)) (hPreI_memOk.canRead_bss (by omega)) (hPreI_memOk.canWrite_bss (by omega))
    ⟨hAP_flg, hAP_res, hAP_ep, hAP_ec, hAP_epad, by rw [hAP_bk]; decide, hAP_cnt,
     by rw [hAP_sz, hHwxToNat, hpb.hHwxSz]; exact hpb.hHwxPos,
     by rw [hAP_sz, hHwxToNat, hpb.hHwxSz]; exact hpb.hHwxMax,
     by rw [hAP_ptr, hAP_sz, hHwxToNat]; exact hHwxRng,
     by rw [hAP_ptr, hAP_sz, hHwxToNat]; exact hHwxRd.2,
     by rw [hAP_sec]; exact hBssRng _ _ (by omega),
     by rw [hAP_sec]; exact hPreI_memOk.canRead_bss (by omega)⟩
    hReadSecs
    (by rw [hAP_ptr, hAP_sz, hHwxToNat, hHwxRd.1]; exact bytesToByteArray_baBytes vh.hwx)
    hValHwx hTgtEq hpb.hSurfLo hpb.hSurfHi hpb.hOut1 hVerEq hSecV ?_
  intro sveI _
  apply srv_with_state; intro sI hsI
  obtain ⟨hfWInfo, hOutWInfo⟩ := memFramePreserved_writeLoadExtInfo vh.info.surfaces
    (hPreI_memOk.canWrite_bss (off := P.L.bundle.bss.loadArgsOff) (len := H16_LOAD_EXT_ARGS_SIZE) (by omega))
  have hfAll : MemFramePreserved s.cpu.mem sI.cpu.mem := by
    rw [hsI]; exact hfS_I.trans hfWInfo
  have hI_run : sI.cpu.status = .Running := by rw [hsI]; exact hPreI_run
  have hI_memOk : LlmMemOk P.L ctx sI.cpu.mem := llmMemOk_of_frame hinv.memOk hfAll
  have hI_wtOk : WeightsMappedOk P.L sI.cpu.mem wBase srv.bundleBytes.size :=
    weightsMappedOk_of_frame hinv.wtMapped hfAll
  have hI_code := hI_memOk.codeLoaded
  have hI_x0 : sI.cpu.readReg64 .x0 = 0#64 := by rw [hsI]; simp [syscallRetState_readReg64]
  have hI_reg : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 21#5 → r ≠ 26#5 →
      sI.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := by
    intro r hr1 hr2 h21 h26
    have hne : ∀ k, (k < 16 ∨ 29 ≤ k) → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
      subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1 hr2; omega
    have hSr : sI.cpu.readReg64 (.gpr r) = sPreI.cpu.readReg64 (.gpr r) := by
      rw [hsI]; simp only [syscallRetState_readReg64,
        beq_false_of_ne (hne 0 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
        Bool.false_eq_true, ↓reduceIte]
    rw [hSr]; exact hPreI_reg r hr1 hr2 h21 h26
  have hI_x21 : sI.cpu.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (loaded + 1) := by
    rw [hsI]; simp [syscallRetState_readReg64, hPreI_x21]
  have hI_x25 : sI.cpu.readReg64 (.gpr 25#5) = llmRodataAddr (P.L.progTableOff + 80 * loaded) := by
    rw [hI_reg 25#5 (by decide) (by decide) (by decide) (by decide), hinv.x25]
  refine ls_cmpImm 81 .x0 0#12 false hI_run (by rw [hsI]; rfl) hI_code ?_
  refine ls_bCond_false 82 .LT 0x6ac#64 (by simp [hI_run]) rfl hI_code (by simp [hI_x0]; decide) ?_
  refine ls_addImm 83 (.gpr 25#5) (.gpr 25#5) 80#12 false (llmRodataAddr (P.L.progTableOff + 80 * (loaded + 1)))
    (by simp [hI_run]) rfl hI_code
    (by
      simp only [setPC_readReg64, setPState_readReg64, hI_x25, Bool.false_eq_true, ↓reduceIte,
        show BitVec.zeroExtend 64 80#12 = BitVec.ofNat 64 80 from rfl]
      rw [llmRodataAddr_add, show P.L.progTableOff + 80 * loaded + 80 = P.L.progTableOff + 80 * (loaded + 1) by omega]) ?_
  refine ls_b 84 20 0xffffffffffffff00#64 (by simp [hI_run]) rfl hI_code ?_
  apply srv_with_state; intro sN hsN
  have hMemPresOutside : ∀ off, off < P.L.seg1MemSz →
      (off < P.L.bundle.bss.loadArgsOff ∨ P.L.bundle.bss.loadArgsOff + 448 ≤ off) →
      sI.cpu.mem.read8 (llmBssAddr P.L off) =
        (s.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * loaded)) newFd).read8 (llmBssAddr P.L off) := by
    intro off hoff hOutLA
    rw [hsI]; simp only [syscallRetState_mem]
    rw [hOutWInfo _ fun k hk => by
      rw [llmBssAddr_add]
      simpa using llmBss_addr_ne_of_disj P.L (a := off) (alen := 1)
        (b := P.L.bundle.bss.loadArgsOff) (blen := H16_LOAD_EXT_ARGS_SIZE) (i := 0)
        (by omega) (by omega) (by unfold BssRangesDisjoint; omega) (by omega) hk]
    exact hMemPresOutside0 off hoff hOutLA
  have hN_os : sN.cpu.os = s.cpu.os.setFs (s.cpu.os.fs.setFd newFd (some entry)) := by
    rw [hsN, hsI]; exact hPreI_os
  have hN_mem : sN.cpu.mem = sI.cpu.mem := by rw [hsN]; rfl
  have hN_dev : sN.dev = sI.dev := by rw [hsN]
  refine hcont sN (by rw [hsN]; rfl) {
    running := by rw [hsN]; simp [hI_run]
    memOk := hN_mem ▸ hI_memOk
    wtMapped := hN_mem ▸ hI_wtOk
    permOutW := fun a hout => by rw [hN_mem, hfAll.2.1]; exact hinv.permOutW a hout
    loadedLe := by omega
    x19 := by rw [hsN]; simp [readReg64_writeReg64_gpr, hI_reg 19#5 (by decide) (by decide) (by decide) (by decide), hinv.x19]
    x20 := by rw [hsN]; simp [readReg64_writeReg64_gpr, hI_reg 20#5 (by decide) (by decide) (by decide) (by decide), hinv.x20]
    x21 := by rw [hsN]; simp [readReg64_writeReg64_gpr, hI_x21]
    x22 := by rw [hsN]; simp [readReg64_writeReg64_gpr, hI_reg 22#5 (by decide) (by decide) (by decide) (by decide), hinv.x22]
    x23 := by rw [hsN]; simp [readReg64_writeReg64_gpr, hI_reg 23#5 (by decide) (by decide) (by decide) (by decide), hinv.x23]
    x24 := by rw [hsN]; simp [readReg64_writeReg64_gpr, hI_reg 24#5 (by decide) (by decide) (by decide) (by decide), hinv.x24]
    x25 := by rw [hsN]; simp [readReg64_writeReg64_gpr]
    x28 := by rw [hsN]; simp [readReg64_writeReg64_gpr, hI_reg 28#5 (by decide) (by decide) (by decide) (by decide), hinv.x28]
    traceNil := by rw [hN_os]; exact hinv.traceNil
    stdinPos0 := by rw [hN_os]; simp [LinuxOsState.setFs, FsState.setFd, hinv.stdinPos0]
    stdioClosed0 := by rw [hN_os]; simp [LinuxOsState.setFs, FsState.setFd, hinv.stdioClosed0]
    stdinQueueNil := by rw [hN_os]; simp [LinuxOsState.setFs, FsState.setFd, hinv.stdinQueueNil]
    fd0 := by
      rw [hN_os]; rcases hinv.fd0 with ⟨d0, h0, h1, h2⟩
      have hne : (0#64 : BitVec 64) ≠ newFd := bss_addr_ne_of_disjoint (a := 0) (b := 5 + loaded) (by omega) (by omega) (by omega)
      exact ⟨d0, by simp [LinuxOsState.setFs, setFd_fds_eq, beq_false_of_ne hne, h0], h1, h2⟩
    fd1 := by
      rw [hN_os]; rcases hinv.fd1 with ⟨d1, h0, h1, h2⟩
      have hne : (1#64 : BitVec 64) ≠ newFd := bss_addr_ne_of_disjoint (a := 1) (b := 5 + loaded) (by omega) (by omega) (by omega)
      exact ⟨d1, by simp [LinuxOsState.setFs, setFd_fds_eq, beq_false_of_ne hne, h0], h1, h2⟩
    fd3 := by
      rw [hN_os]; rcases hinv.fd3 with ⟨d3, h0, h1⟩
      have hne : (3#64 : BitVec 64) ≠ newFd := bss_addr_ne_of_disjoint (a := 3) (b := 5 + loaded) (by omega) (by omega) (by omega)
      exact ⟨d3, by simp [LinuxOsState.setFs, setFd_fds_eq, beq_false_of_ne hne, h0], h1⟩
    fd4 := by
      rw [hN_os]; rcases hinv.fd4 with ⟨d4, h0, h1⟩
      have hne : (4#64 : BitVec 64) ≠ newFd := bss_addr_ne_of_disjoint (a := 4) (b := 5 + loaded) (by omega) (by omega) (by omega)
      exact ⟨d4, by simp [LinuxOsState.setFs, setFd_fds_eq, beq_false_of_ne hne, h0], h1⟩
    aneOpen := fun j hj => by
      rw [hN_os]; unfold isAneFd
      by_cases hje : j = loaded
      · subst hje; simp [LinuxOsState.setFs, setFd_fds_eq, newFd, hEntryKind]; rfl
      · have hne : BitVec.ofNat 64 (5 + j) ≠ newFd :=
          bss_addr_ne_of_disjoint (a := 5 + j) (b := 5 + loaded) (by omega) (by omega) (by omega)
        have h1 := hinv.aneOpen j (by omega); unfold isAneFd at h1
        simpa [LinuxOsState.setFs, setFd_fds_eq, beq_false_of_ne hne] using h1
    fdsFree := fun n h1 h2 => by
      rw [hN_os]
      have hne : BitVec.ofNat 64 n ≠ newFd :=
        bss_addr_ne_of_disjoint (a := n) (b := 5 + loaded) (by omega) (by omega) (by omega)
      simpa [LinuxOsState.setFs, setFd_fds_eq, beq_false_of_ne hne] using hinv.fdsFree n (by omega) h2
    slotFdsMem := fun j hj => by
      rw [hN_mem]
      have h64 : sI.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) =
          (s.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * loaded)) newFd).read64
            (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * j)) :=
        read64_eq_of_read8 fun k hk => by
          rw [llmBssAddr_add]
          exact hMemPresOutside _ (by omega) (Or.inl (by omega))
      rw [h64]
      by_cases hje : j = loaded
      · subst hje; exact read64_write64_self _ _ _
      · rw [read64_eq_of_read8 (m2 := s.cpu.mem) fun k hk =>
          read8_write64_ne _ _ fun b hb => by
            rw [llmBssAddr_add, llmBssAddr_add]
            exact llmBss_addr_ne_of_disj P.L (a := P.L.bundle.bss.slotFdsOff + 8 * j) (alen := 8)
              (b := P.L.bundle.bss.slotFdsOff + 8 * loaded) (blen := 8)
              (by omega) (by omega)
              (by unfold BssRangesDisjoint; rcases Nat.lt_or_gt_of_ne hje with h | h
                  · exact Or.inl (by omega)
                  · exact Or.inr (by omega))
              hk hb]
        exact hinv.slotFdsMem j (by omega)
    bssAboveReqZero := fun off ho1 ho2 => by
      rw [hN_mem, hMemPresOutside off ho2 (Or.inr (by omega))]
      rw [read8_write64_ne _ _ fun b hb => by
        rw [llmBssAddr_add]
        simpa using llmBss_addr_ne_of_disj P.L (a := off) (alen := 1) (b := P.L.bundle.bss.slotFdsOff + 8 * loaded) (blen := 8)
          (i := 0) (by omega) (by omega) (Or.inr (by omega)) (by omega) hb]
      exact hinv.bssAboveReqZero off ho1 ho2
    aneSlots := fun j hj => by
      rw [hN_dev, hsI, hPreI_dev]
      by_cases hje : j = loaded
      · subst hje
        refine ⟨{ hwx := vh.hwx, info := vh.info, summary := summary, fps := fps, sections := vh.sections }, ?_, rfl, rfl, rfl, hVerEq⟩
        simp [VaneDeviceState.setAne, AneDeviceState.withLoadedProg, AneDeviceState.setSlot, newFd]
      · have hne : BitVec.ofNat 64 (5 + j) ≠ newFd :=
          bss_addr_ne_of_disjoint (a := 5 + j) (b := 5 + loaded) (by omega) (by omega) (by omega)
        simpa [VaneDeviceState.setAne, AneDeviceState.withLoadedProg, AneDeviceState.setSlot, newFd, hne] using
          hinv.aneSlots j (by omega)
    slotsNoneOut := fun fd hnot => by
      rw [hN_dev, hsI, hPreI_dev]
      have hne : fd ≠ newFd := hnot loaded (by omega)
      simpa [VaneDeviceState.setAne, AneDeviceState.withLoadedProg, AneDeviceState.setSlot, newFd, hne] using
        hinv.slotsNoneOut fd (fun j hj => hnot j (by omega))
    dmabufsNone := by rw [hN_dev, hsI, hPreI_dev]; exact hinv.dmabufsNone
    fencesNone := by rw [hN_dev, hsI, hPreI_dev]; exact hinv.fencesNone
    shmEq := by rw [hN_dev, hsI, hPreI_dev]; exact hinv.shmEq
    wtEq := by rw [hN_dev, hsI, hPreI_dev]; exact hinv.wtEq
    deviceFaultNone := by rw [hN_dev, hsI, hPreI_dev]; exact hinv.deviceFaultNone
    loadsTotalEq := by
      rw [hN_dev, hsI, hPreI_dev]
      simp [VaneDeviceState.setAne, AneDeviceState.withLoadedProg, AneDeviceState.setSlot, hinv.loadsTotalEq]
    openCnt := by rw [aneOpenCount_append, aneOpenCount_append, hinv.openCnt]; rfl
    loadCnt := by rw [aneLoadCount_append, aneLoadCount_append, hinv.loadCnt]; simp [aneLoadCount]
    closeCnt := by rw [aneCloseCount_append, aneCloseCount_append, hinv.closeCnt]; rfl
    execCnt := by rw [accelExecCount_append, accelExecCount_append, hinv.execCnt]; rfl
  }

/-- Phase 1 startup load loop (`pcAt 20 → 85`): opens and loads all `rem` remaining ANE programs
    from the mapped weights bundle at `wBase`. -/
theorem llm_load_loop_run {spec buf srv}
    {P : CompiledLlmPlan spec buf srv} {ctx : LlmLoadedCtx P.L}
    {done : VaneState → List VaneEffect → Prop}
    {wBase : BitVec 64} {wt : ExternalWeightsState} {shm : ShmSlotState}
    (rem : Nat) {loaded : Nat} (hsum : loaded + rem = P.L.bundle.numProgs)
    {s : VaneState} {tr : List VaneEffect}
    (hpc : s.cpu.pc = pcAt 20)
    (hinv : LlmPreShmInv P ctx s tr loaded wBase wt shm)
    (hcont : ∀ s' tr',
      LlmPreShmInv P ctx s' tr' P.L.bundle.numProgs wBase wt shm →
      s'.cpu.pc = pcAt 85 →
      VaneServerStepReachesTrace .h17 done s' tr') :
    VaneServerStepReachesTrace .h17 done s tr := by
  induction rem generalizing loaded s tr with
  | zero =>
    have hEq : loaded = P.L.bundle.numProgs := by omega
    subst hEq
    have hcode := hinv.memOk.codeLoaded
    refine ls_cmpReg 20 (.gpr 21#5) (.gpr 24#5) hinv.running hpc hcode ?_
    refine ls_bCond_true 21 85 .CS 0x100#64 (by simp [hinv.running]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, hinv.x21, hinv.x24]; exact conditionHolds_cs_true_self _) ?_
    exact hcont _ tr { hinv with } rfl
  | succ rem' ih =>
    have hlt : loaded < P.L.bundle.numProgs := by omega
    refine llm_load_open_to_ioctl hlt hpc hinv ?_
    intro sPreI hPreI_run hPreI_pc hfS_I ⟨entry, hEntryKind, hPreI_os⟩ hPreI_dev
      hPreI_x0 hPreI_x1 hPreI_x2 hPreI_x8 hPreI_x21 hPreI_reg hArgsPop hReadSecs hMemPres0
    refine llm_load_ioctl_and_advance hlt hinv hPreI_run hPreI_pc hfS_I hEntryKind hPreI_os hPreI_dev
      hPreI_x0 hPreI_x1 hPreI_x2 hPreI_x8 hPreI_x21 hPreI_reg hArgsPop hReadSecs hMemPres0 ?_
    intro sN hN_pc hN_inv
    exact ih (by omega) hN_pc hN_inv

end Vane.Proofs.Elf.LlmStartupShutdown
