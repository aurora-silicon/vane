module

public import Vane.Proofs.Elf.Llm.StartupShutdownLoad
public import Vane.Proofs.Elf.Core.LoadLoopComb
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.Server.LoadLoop
import Vane.Proofs.Elf.Server.Rodata
import all Vane.Proofs.Elf.Llm.Loader
import Vane.Proofs.Elf.Llm.Inv

public section

/-!
# LLM Startup Load Loop (`Vane.Proofs.Elf.LlmStartupShutdownLoadLoop`)

Load-argument writer and the startup load loop `llm_load_loop_run` (`pcAt 20 → 85`), delegating
`openat`/fd recording, `H16_LOAD_EXT` ioctl + loop advance, and OS/device/memory updates to
`Vane.Proofs.Elf.Core.LoadLoopComb`. Submodule of `Vane.Proofs.Elf.LlmStartupShutdown`.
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
open Vane.Proofs.Elf.Core.LoadLoopComb
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerLoadLoop
open Vane.Proofs.Elf.ServerRodata
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmInv

theorem llmOpenAneFetches {m : Arm64.Memory} (hc : LlmCodeLoaded m) :
    ServerOpenAneFdFetches m 20 26#5 0x100#64 0x77c#64 := fun k hk => by
  match k with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14 => exact hc.fetch_eq (by decide) rfl | _ + 15 => omega

private theorem llmIoctlLoadFetches {m : Arm64.Memory} (hc : LlmCodeLoaded m) :
    ServerIoctlH16LoadExtFetches m 75 26#5 25#5 80#12 0x6ac#64 0xffffffffffffff00#64 := fun k hk => by
  match k with | 0|1|2|3|4|5|6|7|8|9 => exact hc.fetch_eq (by decide) rfl | _ + 10 => omega

/-- Instructions `67..74`: writes the 4 header qwords of `H16LoadExtArgs` at `loadArgsOff`. -/
private theorem llm_write_load_args {target : TaskStream.Target} {spec buf srv}
    {P : CompiledLlmPlan spec buf srv} {ctx : LlmLoadedCtx P.L}
    {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {wBase : BitVec 64} {loaded : Nat}
    (hltProgs : loaded < P.L.bundle.progs.length) (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 67) (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hx9 : s.cpu.readReg64 .x9 = llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 256))
    (hx22 : s.cpu.readReg64 (.gpr 22#5) = wBase)
    (hx23 : s.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff)
    (hx25 : s.cpu.readReg64 (.gpr 25#5) = llmRodataAddr (P.L.progTableOff + 80 * loaded))
    (hZero : ∀ k < 248, s.cpu.mem.read8 (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + k)) = 0#8)
    (hcont : ∀ s', s'.cpu.status = .Running → s'.cpu.pc = pcAt 75 →
      MemFramePreserved s.cpu.mem s'.cpu.mem → s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      (let a := readH16LoadExtArgs s'.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)
       a.hwxPtr = wBase + BitVec.ofNat 64 (P.L.bundle.progs[loaded]'hltProgs).hwxRelOff ∧
       a.hwxSize = BitVec.ofNat 64 (P.L.bundle.progs[loaded]'hltProgs).hwxSize ∧
       a.sectionsPtr = llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 256) ∧
       a.sectionCount = SECTIONS_COUNT ∧ a.flags = 0#32 ∧ a.bankCount = 0#8 ∧
       a.reserved = [0#8, 0#8, 0#8] ∧ a.externalSurfacesPtr = 0#64 ∧
       a.externalSurfaceCount = 0#32 ∧ a.externalPad = 0#32) →
      (∀ a, (∀ k < 32, a ≠ llmBssAddr P.L P.L.bundle.bss.loadArgsOff + BitVec.ofNat 64 k) →
        s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  let p := P.L.bundle.progs[loaded]'hltProgs
  let base := llmBssAddr P.L P.L.bundle.bss.loadArgsOff
  let secAddr := llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 256)
  have hLoadArgsEnd : P.L.bundle.bss.loadArgsOff + 448 ≤ P.L.seg1MemSz := by
    have h1 := P.L.bssBounds.region_le_total .loadArgsBlock; have h2 := llmBss_total_le_seg1MemSz P.L
    dsimp only [LlmBssBounds.regionRange] at h1; omega
  have hcode := hmem.codeLoaded; have hpt := llmProgTable_read64 hmem hltProgs
  have hSeg0Len : srv.elfBytes.length = P.L.seg0Len := by rw [P.L.elfBytes_eq, baBytes_length, P.L.buf_size]
  have hPtEnd : P.L.progTableOff + 80 * loaded + 80 ≤ P.L.seg0Len := by
    have h := (P.L.progTable_at loaded hltProgs).1; rw [hSeg0Len, llmProgEntryBytes_length] at h; exact h
  have hFr8 : FrozenRead64 s.cpu.mem (llmRodataAddr (P.L.progTableOff + 80 * loaded) + 8#64) (BitVec.ofNat 64 p.hwxSize) :=
    ⟨hpt.2.1.2, hpt.2.1.1, fun k hk => by
      rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat, llmRodataAddr_add]
      exact llmSeg0_frozen_at hmem (by omega)⟩
  have hcwLA : s.cpu.mem.canWrite base 248 = true := hmem.canWrite_bss (by omega)
  have hcw0 : s.cpu.mem.canWrite base 8 = true := by simpa using canWrite_subrange hcwLA (off := 0) (sub := 8) (by omega)
  have hf0 := memFramePreserved_write64 (m := s.cpu.mem) (addr := base) (wBase + BitVec.ofNat 64 p.hwxRelOff) hcw0
  have hFr8A := hFr8.of_frame hf0
  have hcw8 := hf0.canWrite (canWrite_subrange hcwLA (off := 8) (sub := 8) (by omega))
  have hf1 := hf0.trans (memFramePreserved_write64 (BitVec.ofNat 64 p.hwxSize) hcw8)
  have hcw16 := hf1.canWrite (canWrite_subrange hcwLA (off := 16) (sub := 8) (by omega))
  have hf2 := hf1.trans (memFramePreserved_write64 secAddr hcw16)
  have hcw24 := hf2.canWrite (canWrite_subrange hcwLA (off := 24) (sub := 8) (by omega))
  have hf3 := hf2.trans (memFramePreserved_write64 4#64 hcw24)
  refine ls_ldr64 67 .x10 (.gpr 25#5) 0#64 _ (BitVec.ofNat 64 p.hwxRelOff) hrun hpc hcode (by simp [hx25]) hpt.1.2 hpt.1.1 ?_
  refine ls_addRegLsl 68 .x10 .x10 (.gpr 22#5) 0 (wBase + BitVec.ofNat 64 p.hwxRelOff) (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx22, BitVec.add_comm]) ?_
  refine ls_str64 69 .x10 (.gpr 23#5) 0#64 base (wBase + BitVec.ofNat 64 p.hwxRelOff) (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx23, base]) (by simp [readReg64_writeReg64_gpr]) hcw0 ?_
  refine ls_ldr64 70 .x10 (.gpr 25#5) 8#64 _ (BitVec.ofNat 64 p.hwxSize) (by simp [hrun]) rfl (hf0.codeLoaded hcode) (by simp [readReg64_writeReg64_gpr, hx25]) hFr8A.1 hFr8A.2.1 ?_
  refine ls_str64 71 .x10 (.gpr 23#5) 8#64 (base + 8#64) (BitVec.ofNat 64 p.hwxSize) (by simp [hrun]) rfl (hf0.codeLoaded hcode) (by simp [readReg64_writeReg64_gpr, hx23, base]) (by simp [readReg64_writeReg64_gpr]) hcw8 ?_
  apply srv_with_state; intro s1 hs1
  have h1_run : s1.cpu.status = .Running := by rw [hs1]; simp [hrun]
  have h1_mem : s1.cpu.mem = (s.cpu.mem.write64 base (wBase + BitVec.ofNat 64 p.hwxRelOff)).write64 (base + 8#64) (BitVec.ofNat 64 p.hwxSize) := by rw [hs1]; rfl
  have h1_x9 : s1.cpu.readReg64 .x9 = secAddr := by rw [hs1]; simp [readReg64_writeReg64_gpr, hx9, secAddr]
  have h1_x23 : s1.cpu.readReg64 (.gpr 23#5) = base := by rw [hs1]; simp [readReg64_writeReg64_gpr, hx23, base]
  refine ls_str64 72 .x9 (.gpr 23#5) 16#64 (base + 16#64) secAddr h1_run (by rw [hs1]; rfl) (h1_mem ▸ hf1.codeLoaded hcode) (by simp [h1_x23]) h1_x9 (h1_mem ▸ hcw16) ?_
  refine ls_movz 73 .x10 4#16 0 4#64 (by simp [h1_run]) rfl (h1_mem ▸ hf2.codeLoaded hcode) ?_
  refine ls_str64 74 .x10 (.gpr 23#5) 24#64 (base + 24#64) 4#64 (by simp [h1_run]) rfl (h1_mem ▸ hf2.codeLoaded hcode) (by simp [readReg64_writeReg64_gpr, h1_x23]) (by simp [readReg64_writeReg64_gpr]) (h1_mem ▸ hcw24) ?_
  refine hcont _ (by simp [h1_run]) rfl (by simp only [setPC_mem, writeReg64_mem, setMem_mem, h1_mem]; exact hf3)
    (by rw [hs1]; rfl) (by rw [hs1]) ?_
    (by simp only [setPC_mem, writeReg64_mem, setMem_mem, h1_mem]
        exact llmReadH16LoadExtArgs_populated P.L (by omega) hZero (wBase + BitVec.ofNat 64 p.hwxRelOff) (BitVec.ofNat 64 p.hwxSize) secAddr) ?_
  · intro r hr1 hr2
    have hne10 : r ≠ 10#5 := fun h => by subst h; simp at hr1
    have hne31 : r ≠ 31#5 := fun h => by subst h; simp at hr2
    simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr, hs1,
      beq_false_of_ne hne10, beq_false_of_ne hne31, Bool.false_eq_true, ↓reduceIte]
  · intro a ha
    simp only [setPC_mem, writeReg64_mem, setMem_mem, h1_mem]
    rw [read8_write64_ne _ _ (fun j hj => by rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, bv64_add_ofNat]; exact ha (24 + j) (by omega)),
        read8_write64_ne _ _ (fun j hj => by rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_add_ofNat]; exact ha (16 + j) (by omega)),
        read8_write64_ne _ _ (fun j hj => by rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat]; exact ha (8 + j) (by omega)),
        read8_write64_ne _ _ (fun j hj => ha j (by omega))]

/-- Phase 1 startup load loop (`pcAt 20 → 85`): opens and loads all `rem` remaining ANE programs
    from the mapped weights bundle at `wBase`. -/
theorem llm_load_loop_run {spec buf srv}
    {P : CompiledLlmPlan spec buf srv} {ctx : LlmLoadedCtx P.L}
    {done : VaneState → List VaneEffect → Prop}
    {wBase : BitVec 64} {wt : ExternalWeightsState} {shm : ShmSlotState}
    (rem : Nat) {loaded : Nat} (hsum : loaded + rem = P.L.bundle.numProgs)
    {s : VaneState} {tr : List VaneEffect} (hpc : s.cpu.pc = pcAt 20)
    (hinv : LlmPreShmInv P ctx s tr loaded wBase wt shm)
    (hcont : ∀ s' tr', LlmPreShmInv P ctx s' tr' P.L.bundle.numProgs wBase wt shm →
      s'.cpu.pc = pcAt 85 → VaneServerStepReachesTrace .h17 done s' tr') :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hProgsLe : P.L.bundle.numProgs ≤ LLM_MAX_PROGRAM_SLOTS := P.L.numProgs_eq ▸ P.L.numProgs_le
  have hMaxSlotsV : LLM_MAX_PROGRAM_SLOTS = 1019 := rfl
  have hMaxFds : AsmCore.FsState.maxOpenFds = 1024 := rfl
  have hB := P.L.bssBounds; have hTotLe := llmBss_total_le_seg1MemSz P.L
  have hSlotFdsLe : P.L.bundle.bss.slotFdsOff + P.L.bundle.numProgs * 8 ≤ P.L.bundle.bss.loadArgsOff := by
    have := hB.slotFds_le_loadArgs; rw [hB.slotFdsOff_eq]; omega
  have hLoadArgsEnd : P.L.bundle.bss.loadArgsOff + 448 ≤ P.L.bundle.bss.reqBufOff := hB.loadArgs_le_reqBuf
  have hReqEnd : P.L.bundle.bss.reqBufOff ≤ P.L.seg1MemSz := by
    have h1 := hB.region_le_total .reqBuf; dsimp only [LlmBssBounds.regionRange] at h1; omega
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hBssRng : ∀ off len, off + len ≤ P.L.seg1MemSz → userRangeOk (llmBssAddr P.L off) len = true := fun off len hfit => by
    unfold userRangeOk llmBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega
  induction rem generalizing loaded s tr with
  | zero =>
    have hEq : loaded = P.L.bundle.numProgs := by omega
    subst hEq
    refine serverOpenAneFd_done_core (pcBase := 20) (pcExit := 85) (fdReg := 26#5)
      (offExit := 0x100#64) (offErr := 0x77c#64)
      hinv.running hpc (llmOpenAneFetches hinv.memOk.codeLoaded) (by unfold pcAt; decide) hinv.x21 hinv.x24 ?_
    intro s' hrun' hpc' hmem' hos' hdev' hreg'
    exact hcont s' tr { hinv with
      running := hrun', memOk := hmem' ▸ hinv.memOk, wtMapped := hmem' ▸ hinv.wtMapped,
      permOutW := fun a h => by rw [hmem']; exact hinv.permOutW a h,
      x19 := (hreg' 19#5).trans hinv.x19, x20 := (hreg' 20#5).trans hinv.x20, x21 := (hreg' 21#5).trans hinv.x21,
      x22 := (hreg' 22#5).trans hinv.x22, x23 := (hreg' 23#5).trans hinv.x23, x24 := (hreg' 24#5).trans hinv.x24,
      x25 := (hreg' 25#5).trans hinv.x25, x28 := (hreg' 28#5).trans hinv.x28,
      traceNil := hos' ▸ hinv.traceNil, stdinPos0 := hos' ▸ hinv.stdinPos0, stdioClosed0 := hos' ▸ hinv.stdioClosed0,
      stdinQueueNil := hos' ▸ hinv.stdinQueueNil, fd0 := hos' ▸ hinv.fd0, fd1 := hos' ▸ hinv.fd1,
      fd3 := hos' ▸ hinv.fd3, fd4 := hos' ▸ hinv.fd4,
      aneOpen := fun j hj => hos' ▸ hinv.aneOpen j hj, fdsFree := fun n h1 h2 => hos' ▸ hinv.fdsFree n h1 h2,
      slotFdsMem := fun j hj => hmem' ▸ hinv.slotFdsMem j hj, bssAboveReqZero := fun o h1 h2 => hmem' ▸ hinv.bssAboveReqZero o h1 h2,
      aneSlots := fun j hj => hdev' ▸ hinv.aneSlots j hj, slotsNoneOut := fun fd hf => hdev' ▸ hinv.slotsNoneOut fd hf,
      dmabufsNone := hdev' ▸ hinv.dmabufsNone, fencesNone := hdev' ▸ hinv.fencesNone, shmEq := hdev' ▸ hinv.shmEq,
      wtEq := hdev' ▸ hinv.wtEq, deviceFaultNone := hdev' ▸ hinv.deviceFaultNone,
      loadsTotalEq := hdev' ▸ hinv.loadsTotalEq } hpc'
  | succ rem' ih =>
    have hlt : loaded < P.L.bundle.numProgs := by omega
    have hltProgs : loaded < P.L.bundle.progs.length := P.progsLen.symm ▸ hlt
    let newFd : BitVec 64 := BitVec.ofNat 64 (5 + loaded)
    let p := P.L.bundle.progs[loaded]'hltProgs
    let vh := P.progVh loaded hltProgs
    have hpb := P.progBounds loaded hltProgs
    have hcode := hinv.memOk.codeLoaded
    have hcfg0 := llmCfg_read64_at hinv.memOk 0 (by decide)
    have hcfg0V : P.L.cfg_fields[0]'(P.L.cfg_fields_len ▸ (by decide : 0 < LLM_CFG_U64_COUNT)) =
        SEG0_VADDR + P.L.devPathOff := by simp [P.L.cfg_fields_eq]
    rw [hcfg0V] at hcfg0
    have hAlloc : s.cpu.os.fs.allocFd = some newFd :=
      llm_allocFd_next (by rcases hinv.fd3 with ⟨d3, h, _⟩; exact ⟨d3, h⟩)
        (by rcases hinv.fd4 with ⟨d4, h, _⟩; exact ⟨d4, h⟩)
        (fun j hj => by have ha := hinv.aneOpen j hj; unfold isAneFd at ha; cases hd : s.cpu.os.fs.fds (BitVec.ofNat 64 (5 + j)) with | none => simp [hd] at ha | some _ => rfl)
        (hinv.fdsFree (5 + loaded) (Nat.le_refl _) (by omega)) (by omega)
    refine serverOpenAneFd_ok_core (pcBase := 20) (fdBase := 5) (loaded := loaded) (numSlots := P.L.bundle.numProgs)
      (fdReg := 26#5) (offExit := 0x100#64) (offErr := 0x77c#64)
      (cfgBase := BitVec.ofNat 64 LLM_CFG_VADDR) (devPathAddr := llmRodataAddr P.L.devPathOff)
      (slotFdsBase := llmBssAddr P.L P.L.bundle.bss.slotFdsOff)
      (by decide) hlt (by omega) (by omega) (by omega) hinv.running hpc
      (fun m' hf => llmOpenAneFetches (hcode.of_keepsFrozen hf.1))
      hinv.x19 hinv.x20 hinv.x21 hinv.x24 (by simpa [llmRodataAddr] using hcfg0)
      (llmRodata_readCString_devPath hinv.memOk) hinv.deviceFaultNone hinv.stdioClosed0 hAlloc
      (by rw [llmBssAddr_add]; exact hinv.memOk.canWrite_bss (by omega)) ?_
    intro sB hB_run hB_pc hB_mem hfSlot hB_os hB_dev hB_x26 hB_x21 hB_reg
    have hB_code : LlmCodeLoaded sB.cpu.mem := hcode.of_keepsFrozen hfSlot.1
    have hB_reg19 : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 21#5 → r ≠ 26#5 →
        sB.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 _ h21 h26 => by
      have hne : ∀ k < 16, r ≠ BitVec.ofNat 5 k := fun k hk heq => by subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hr1; omega
      exact hB_reg r (hne 0 (by omega)) (hne 1 (by omega)) (hne 2 (by omega)) (hne 3 (by omega)) (hne 8 (by omega)) (hne 9 (by omega)) h21 h26
    have hB_x23 : sB.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff := by
      rw [hB_reg19 23#5 (by decide) (by decide) (by decide) (by decide), hinv.x23]
    refine ls_movReg 35 .x0 (.gpr 23#5) (llmBssAddr P.L P.L.bundle.bss.loadArgsOff) hB_run hB_pc hB_code hB_x23 ?_
    refine ls_movz 36 .x1 248#16 0 (BitVec.ofNat 64 (8 * 31)) (by simp [hB_run]) rfl hB_code ?_
    refine ls_bl 37 527 0x7a8#64 (by simp [hB_run]) rfl hB_code ?_
    refine fn_memzero8_spec 31 (dst := llmBssAddr P.L P.L.bundle.bss.loadArgsOff) (retPc := pcAt 38) (by omega)
      (by simp [hB_run]) rfl hB_code (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr])
      (by simp [readReg64_writeReg64_gpr]) (MemFramePreserved.canWrite hfSlot (hinv.memOk.canWrite_bss (by omega))) ?_
    intro sZ hZ_run hZ_pc hfZ hZ_zero hZ_out hZ_os hZ_dev hZ_reg
    simp only [setPC_mem, writeReg64_mem] at hfZ hZ_out
    have hfSZ : MemFramePreserved s.cpu.mem sZ.cpu.mem := MemFramePreserved.trans hfSlot hfZ
    have hZ_memOk := llmMemOk_of_frame hinv.memOk hfSZ
    have hZ_x22 : sZ.cpu.readReg64 (.gpr 22#5) = wBase := by rw [hZ_reg 22#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hB_reg19 22#5 (by decide) (by decide) (by decide) (by decide), hinv.x22]
    have hZ_x23 : sZ.cpu.readReg64 (.gpr 23#5) = llmBssAddr P.L P.L.bundle.bss.loadArgsOff := by rw [hZ_reg 23#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hB_x23]
    have hZ_x25 : sZ.cpu.readReg64 (.gpr 25#5) = llmRodataAddr (P.L.progTableOff + 80 * loaded) := by rw [hZ_reg 25#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hB_reg19 25#5 (by decide) (by decide) (by decide) (by decide), hinv.x25]
    let secAddr : BitVec 64 := llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 256)
    refine llm_build_4_sections hltProgs hZ_run hZ_pc hZ_memOk hZ_x22 hZ_x23 hZ_x25 ?_
    intro sS3 hS3_run hS3_pc hfSecs hS3_os hS3_dev hS3_x9 hS3_reg hS3_r0 hS3_r1 hS3_r2 hS3_r3 hS3_outSecs
    have hS3_memOk := llmMemOk_of_frame hZ_memOk hfSecs
    have hZeroS3 : ∀ k < 248, sS3.cpu.mem.read8 (llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + k)) = 0#8 := fun k hk => by
      rw [hS3_outSecs _ fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_disj P.L (by omega) (by omega) (Or.inl (by omega)) hk hj]
      have h0 := hZ_zero k (by omega); rwa [llmBssAddr_add] at h0
    refine llm_write_load_args hltProgs hS3_run hS3_pc hS3_memOk hS3_x9
      (by rw [hS3_reg 22#5 (by decide) (by decide), hZ_x22])
      (by rw [hS3_reg 23#5 (by decide) (by decide), hZ_x23])
      (by rw [hS3_reg 25#5 (by decide) (by decide), hZ_x25]) hZeroS3 ?_
    intro sPreI hPreI_run hPreI_pc hfL3 hPreI_os1 hPreI_dev1 hPreI_reg hArgsPop hPreI_out32
    have hfS_I : MemFramePreserved s.cpu.mem sPreI.cpu.mem := (hfSZ.trans hfSecs).trans hfL3
    have hPreI_memOk := llmMemOk_of_frame hinv.memOk hfS_I
    have hPreI_wtOk := weightsMappedOk_of_frame hinv.wtMapped hfS_I
    have hPreI_os : sPreI.cpu.os = sB.cpu.os := hPreI_os1.trans (hS3_os.trans hZ_os)
    have hPreI_dev : sPreI.dev = sB.dev := hPreI_dev1.trans (hS3_dev.trans hZ_dev)
    have hPreI_regS : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 21#5 → r ≠ 26#5 →
        sPreI.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 h21 h26 => by
      have hne : ∀ k, (k < 16 ∨ 29 ≤ k) → k < 32 → r ≠ BitVec.ofNat 5 k := fun k hk hk32 heq => by
        subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr1 hr2; omega
      rw [hPreI_reg r (by omega) (by omega), hS3_reg r (by omega) (by omega),
          hZ_reg r (hne 0 (Or.inl (by omega)) (by omega)) (hne 1 (Or.inl (by omega)) (by omega))]
      simp only [setPC_readReg64, readReg64_writeReg64_gpr,
        beq_false_of_ne (hne 0 (Or.inl (by omega)) (by omega)), beq_false_of_ne (hne 1 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega)), beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
        Bool.false_eq_true, ↓reduceIte]
      exact hB_reg19 r hr1 hr2 h21 h26
    have hSecPres : ∀ off, off + 16 ≤ 64 →
        readH16Section sPreI.cpu.mem (secAddr + BitVec.ofNat 64 off) = readH16Section sS3.cpu.mem (secAddr + BitVec.ofNat 64 off) := fun off hoff =>
      readH16Section_eq_of_read8 fun k hk => by
        rw [BitVec.add_assoc, bv64_add_ofNat]
        exact hPreI_out32 _ fun j hj => by
          rw [llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_disj P.L (by omega) (by omega) (Or.inr (by omega)) (by omega : off + k < 64) hj
    rcases hArgsPop with ⟨hAP_ptr, hAP_sz, hAP_sec, hAP_cnt, hAP_flg, hAP_bk, hAP_res, hAP_ep, hAP_ec, hAP_epad⟩
    have hReadSecs : readLoadSections sPreI.cpu.mem (readH16Sections sPreI.cpu.mem (readH16LoadExtArgs sPreI.cpu.mem (llmBssAddr P.L P.L.bundle.bss.loadArgsOff)).sectionsPtr 4) = .ok vh.sections := by
      rw [hAP_sec]
      exact llmReadLoadSections_from_weights hPreI_wtOk hpb
        (by simpa using (hSecPres 0 (by omega)).trans (by simpa using hS3_r0))
        ((hSecPres 16 (by omega)).trans hS3_r1) ((hSecPres 32 (by omega)).trans hS3_r2) ((hSecPres 48 (by omega)).trans hS3_r3)
    have hHwxRd := hPreI_wtOk.bytesAt_mem hpb.hHwxAt; rw [baBytes_length, ← hpb.hHwxSz] at hHwxRd
    have hHwxFit : p.hwxRelOff + p.hwxSize ≤ srv.bundleBytes.size := by have := hpb.hHwxAt.1; rwa [baBytes_length, baBytes_length, ← hpb.hHwxSz] at this
    have hHwxToNat : (BitVec.ofNat 64 p.hwxSize).toNat = p.hwxSize := by
      have := P.L.bundleSize_le; have : MAX_LLM_BUNDLE_BYTES = 4 * 1024 * 1024 * 1024 := rfl
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hHwxRng : userRangeOk (wBase + BitVec.ofNat 64 p.hwxRelOff) p.hwxSize = true := by
      have hWtVa := hPreI_wtOk.vaLimit; unfold userRangeOk
      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; simp; omega
    rcases sealHwxWithTarget_parts hpb.hSeal with ⟨hValHwx, ⟨fps, hVerEq⟩, hSecV⟩
    have hLA248 : H16_LOAD_EXT_ARGS_SIZE = 248 := rfl; have hSec16 : H16_SECTION_SIZE = 16 := rfl
    refine serverIoctlH16LoadExt_and_loop_core (target := .h17) (pcIoctl := 75) (pcLoop := 20)
      (fdReg := 26#5) (ptrReg := 25#5) (stride := 80#12)
      (offErr := 0x6ac#64) (offBack := 0xffffffffffffff00#64)
      (argPtr := llmBssAddr P.L P.L.bundle.bss.loadArgsOff)
      (ptrVal := llmRodataAddr (P.L.progTableOff + 80 * loaded))
      (ptrNext := llmRodataAddr (P.L.progTableOff + 80 * (loaded + 1))) (fdNat := 5 + loaded)
      (secs := vh.sections) (hwxBytes := vh.hwx) (info := vh.info) (summary := vh.summary) (fps := fps)
      (by decide) (by omega) hPreI_run hPreI_pc
      (fun m' hf => llmIoctlLoadFetches (hPreI_memOk.codeLoaded.of_keepsFrozen hf.1)) (by unfold pcAt; decide)
      (by rw [hPreI_reg 26#5 (by decide) (by decide), hS3_reg 26#5 (by decide) (by decide), hZ_reg 26#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hB_x26])
      (by rw [hPreI_regS 23#5 (by decide) (by decide) (by decide) (by decide), hinv.x23])
      (by rw [hPreI_regS 25#5 (by decide) (by decide) (by decide) (by decide), hinv.x25])
      (by rw [show BitVec.zeroExtend 64 80#12 = BitVec.ofNat 64 80 from rfl, llmRodataAddr_add, show P.L.progTableOff + 80 * loaded + 80 = P.L.progTableOff + 80 * (loaded + 1) by omega])
      (by rw [hPreI_os, hB_os]; unfold isAneFd; simp [LinuxOsState.setFs, setFd_fds_eq]; rfl)
      (by rw [hPreI_dev, hB_dev]; simp [VaneDeviceState.setAne, AneDeviceState.setSlot])
      rfl (hBssRng _ _ (by omega)) (hPreI_memOk.canRead_bss (by omega)) (hPreI_memOk.canWrite_bss (by omega))
      ⟨hAP_flg, hAP_res, hAP_ep, hAP_ec, hAP_epad, by rw [hAP_bk]; decide, hAP_cnt,
       by rw [hAP_sz, hHwxToNat, hpb.hHwxSz]; exact hpb.hHwxPos, by rw [hAP_sz, hHwxToNat, hpb.hHwxSz]; exact hpb.hHwxMax,
       by rw [hAP_ptr, hAP_sz, hHwxToNat]; exact hHwxRng, by rw [hAP_ptr, hAP_sz, hHwxToNat]; exact hHwxRd.2,
       by rw [hAP_sec]; exact hBssRng _ _ (by omega), by rw [hAP_sec]; exact hPreI_memOk.canRead_bss (by omega)⟩
      hReadSecs (by rw [hAP_ptr, hAP_sz, hHwxToNat, hHwxRd.1]; exact bytesToByteArray_baBytes vh.hwx)
      hValHwx hpb.hTarget hpb.hSurfLo hpb.hSurfHi hpb.hOut1 hVerEq hSecV ?_
    intro sN hN_run hN_pc _ hfWInfo hOutWInfo hN_os1 hN_dev1 hN_x25 hN_reg
    have hfAll : MemFramePreserved s.cpu.mem sN.cpu.mem := MemFramePreserved.trans hfS_I hfWInfo
    have hN_os : sN.cpu.os = s.cpu.os.setFs (s.cpu.os.fs.setFd newFd (some {
        path := ANE_DEV_PATH, accMode := .rdwr, append := false,
        cloexec := ((0x80002#64 : BitVec 64).truncate 32 &&& AsmCore.O_CLOEXEC_W32) != 0#32,
        offset := 0, kind := .custom ANE_FD_TAG })) := (hN_os1.trans hPreI_os).trans hB_os
    have hN_ane : sN.dev.ane =
        (s.dev.ane.setSlot newFd (some none)).withLoadedProg newFd
          { hwx := vh.hwx, info := vh.info, summary := vh.summary, fps := fps, sections := vh.sections } := by
      rw [hN_dev1, hPreI_dev, hB_dev]; rfl
    have hFds := aneFds_after_open (os := s.cpu.os) (fdBase := 5) (k := loaded) (by omega) (entry := {
        path := ANE_DEV_PATH, accMode := .rdwr, append := false,
        cloexec := ((0x80002#64 : BitVec 64).truncate 32 &&& AsmCore.O_CLOEXEC_W32) != 0#32,
        offset := 0, kind := .custom ANE_FD_TAG }) rfl hinv.aneOpen hinv.fdsFree
    have hSlots := aneSlots_after_load (ane := s.dev.ane) (fdBase := 5) (k := loaded)
      (prog := { hwx := vh.hwx, info := vh.info, summary := vh.summary, fps := fps, sections := vh.sections })
      (by omega) hinv.slotsNoneOut
    have hMemOut : ∀ off < P.L.seg1MemSz, (off < P.L.bundle.bss.loadArgsOff ∨ P.L.bundle.bss.loadArgsOff + 448 ≤ off) →
        sN.cpu.mem.read8 (llmBssAddr P.L off) = (s.cpu.mem.write64 (llmBssAddr P.L (P.L.bundle.bss.slotFdsOff + 8 * loaded)) newFd).read8 (llmBssAddr P.L off) := fun off hoff hOutLA => by
      have hDisjLA : ∀ start len, P.L.bundle.bss.loadArgsOff ≤ start → start + len ≤ P.L.bundle.bss.loadArgsOff + 448 →
          ∀ k < len, llmBssAddr P.L off ≠ llmBssAddr P.L start + BitVec.ofNat 64 k := fun start len hs1 hs2 k hk => by
        rw [llmBssAddr_add]; simpa using llmBss_addr_ne_of_disj P.L (a := off) (alen := 1) (b := start) (blen := len) (i := 0)
          (by omega) (by omega) (by unfold BssRangesDisjoint; omega) (by omega) hk
      rw [hOutWInfo _ (hDisjLA P.L.bundle.bss.loadArgsOff H16_LOAD_EXT_ARGS_SIZE (Nat.le_refl _) (by omega)),
          hPreI_out32 _ (hDisjLA P.L.bundle.bss.loadArgsOff 32 (Nat.le_refl _) (by omega)),
          hS3_outSecs _ (hDisjLA (P.L.bundle.bss.loadArgsOff + 256) 64 (by omega) (by omega)),
          hZ_out _ (hDisjLA P.L.bundle.bss.loadArgsOff 248 (Nat.le_refl _) (by omega)), hB_mem, llmBssAddr_add]
    exact ih (loaded := loaded + 1) (by omega) hN_pc {
      running := hN_run, memOk := llmMemOk_of_frame hinv.memOk hfAll, wtMapped := weightsMappedOk_of_frame hinv.wtMapped hfAll
      permOutW := fun a hout => by rw [hfAll.2.1]; exact hinv.permOutW a hout, loadedLe := by omega
      x19 := by rw [hN_reg 19#5 (by decide) (by decide) (by decide) (by decide) (by decide), hPreI_regS 19#5 (by decide) (by decide) (by decide) (by decide), hinv.x19]
      x20 := by rw [hN_reg 20#5 (by decide) (by decide) (by decide) (by decide) (by decide), hPreI_regS 20#5 (by decide) (by decide) (by decide) (by decide), hinv.x20]
      x21 := by rw [hN_reg 21#5 (by decide) (by decide) (by decide) (by decide) (by decide), hPreI_reg 21#5 (by decide) (by decide), hS3_reg 21#5 (by decide) (by decide), hZ_reg 21#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hB_x21]
      x22 := by rw [hN_reg 22#5 (by decide) (by decide) (by decide) (by decide) (by decide), hPreI_regS 22#5 (by decide) (by decide) (by decide) (by decide), hinv.x22]
      x23 := by rw [hN_reg 23#5 (by decide) (by decide) (by decide) (by decide) (by decide), hPreI_regS 23#5 (by decide) (by decide) (by decide) (by decide), hinv.x23]
      x24 := by rw [hN_reg 24#5 (by decide) (by decide) (by decide) (by decide) (by decide), hPreI_regS 24#5 (by decide) (by decide) (by decide) (by decide), hinv.x24]
      x25 := hN_x25
      x28 := by rw [hN_reg 28#5 (by decide) (by decide) (by decide) (by decide) (by decide), hPreI_regS 28#5 (by decide) (by decide) (by decide) (by decide), hinv.x28]
      traceNil := by rw [hN_os]; exact hinv.traceNil, stdinPos0 := by rw [hN_os]; exact hinv.stdinPos0
      stdioClosed0 := by rw [hN_os]; exact hinv.stdioClosed0, stdinQueueNil := by rw [hN_os]; exact hinv.stdinQueueNil
      fd0 := by rw [hN_os, show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, hFds.1 0 (by omega)]; exact hinv.fd0
      fd1 := by rw [hN_os, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, hFds.1 1 (by omega)]; exact hinv.fd1
      fd3 := by rw [hN_os, show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, hFds.1 3 (by omega)]; exact hinv.fd3
      fd4 := by rw [hN_os, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, hFds.1 4 (by omega)]; exact hinv.fd4
      aneOpen := fun j hj => by rw [hN_os]; exact hFds.2.1 j hj, fdsFree := fun n h1 h2 => by rw [hN_os]; exact hFds.2.2 n h1 h2
      slotFdsMem := fun j hj => by
        rw [← llmBssAddr_add]
        exact slotFdsMem_after_load (m := s.cpu.mem) (mEnd := sN.cpu.mem)
          (slotFdsBase := llmBssAddr P.L P.L.bundle.bss.slotFdsOff) (fdBase := 5) (k := loaded) (by omega)
          (fun j' hj' => by rw [llmBssAddr_add]; exact hinv.slotFdsMem j' hj')
          (fun j' hj' b hb => by rw [llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; exact hMemOut _ (by omega) (Or.inl (by omega))) j hj
      bssAboveReqZero := fun off ho1 ho2 => by
        rw [hMemOut off ho2 (Or.inr (by omega)), read8_write64_ne _ _ fun b hb => by
          rw [llmBssAddr_add]; simpa using llmBss_addr_ne_of_disj P.L (a := off) (alen := 1) (b := P.L.bundle.bss.slotFdsOff + 8 * loaded) (blen := 8) (i := 0) (by omega) (by omega) (Or.inr (by omega)) (by omega) hb]
        exact hinv.bssAboveReqZero off ho1 ho2
      aneSlots := fun j hj => by
        rw [hN_ane]; by_cases hje : j = loaded
        · subst hje; exact ⟨_, hSlots.1, rfl, rfl, rfl, hVerEq⟩
        · rw [hSlots.2.1 j (by omega)]; exact hinv.aneSlots j (by omega)
      slotsNoneOut := fun fd hnot => by rw [hN_ane]; exact hSlots.2.2 fd hnot
      dmabufsNone := by rw [hN_ane]; exact hinv.dmabufsNone, fencesNone := by rw [hN_ane]; exact hinv.fencesNone
      shmEq := by rw [hN_ane]; exact hinv.shmEq, wtEq := by rw [hN_ane]; exact hinv.wtEq
      deviceFaultNone := by rw [hN_ane]; exact hinv.deviceFaultNone
      loadsTotalEq := by rw [hN_ane]; change s.dev.ane.loadsTotal + 1 = loaded + 1; rw [hinv.loadsTotalEq]
      openCnt := by rw [aneOpenCount_append, aneOpenCount_append, hinv.openCnt]; rfl
      loadCnt := by rw [aneLoadCount_append, aneLoadCount_append, hinv.loadCnt]; simp [aneLoadCount]
      closeCnt := by rw [aneCloseCount_append, aneCloseCount_append, hinv.closeCnt]; rfl
      execCnt := by rw [accelExecCount_append, accelExecCount_append, hinv.execCnt]; rfl
    }

end Vane.Proofs.Elf.LlmStartupShutdown
