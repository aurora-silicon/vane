module

public import Vane.Proofs.Elf.Server.Loader
import Vane.Proofs.Elf.Server.Rodata
import Vane.Proofs.Elf.Server.ExecBridge
import Vane.Proofs.Elf.ServerStepComb
import all Vane.Proofs.Elf.Server.Loader
public import Vane.Proofs.Elf.Core.LoadLoopComb
import Vane.Proofs.Elf.Core.VaneSep.Hoare
import all Vane.UnifiedChain
import all Vane.Sections

public section

/-!
# Persistent `VaneServer` Startup Load Loop (`Vane.Proofs.Elf.ServerLoadLoop`)

Proves:
1. Trace-count append homomorphisms (`aneOpenCount_append`, `aneLoadCount_append`, `aneCloseCount_append`).
2. `PreMmapInv` loop invariant and `srvLoadLoop_run` (`load_loop`, `pcAt 9 → 48`), delegating the
   loop iteration to `Vane.Proofs.Elf.Core.LoadLoopComb.onnxLoadSlot_core` and the inline
   `zero_load_args` loop (`pcAt 26 → 30`) to `Vane.Proofs.Elf.Core.VaneSep.vaneSep_memzero8_raw_loop`.
3. Phase 0 config-load prefix `srv_startup_open_run` (`pcAt 0 → 9`), delegating to
   `Vane.Proofs.Elf.Core.LoadLoopComb.onnxPhase0Init_core`.
-/

namespace Vane.Proofs.Elf.ServerLoadLoop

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
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Core.LeafMem
open Vane.Proofs.Elf.Core.LoadLoopComb
open Vane.Proofs.Elf.Core.VaneSep
open Vane.Proofs.Elf.ServerLayout
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerRodata
open Vane.Proofs.Elf.ServerExecBridge

theorem aneOpenCount_append (a b : List VaneEffect) :
    aneOpenCount (a ++ b) = aneOpenCount a + aneOpenCount b := by
  induction a with
  | nil => simp [aneOpenCount]
  | cons e rest ih => cases e with | ane ev => cases ev <;> simp [aneOpenCount, ih] <;> omega

theorem aneLoadCount_append (a b : List VaneEffect) :
    aneLoadCount (a ++ b) = aneLoadCount a + aneLoadCount b := by
  induction a with
  | nil => simp [aneLoadCount]
  | cons e rest ih => cases e with | ane ev => cases ev <;> simp [aneLoadCount, ih] <;> omega

theorem aneCloseCount_append (a b : List VaneEffect) :
    aneCloseCount (a ++ b) = aneCloseCount a + aneCloseCount b := by
  induction a with
  | nil => simp [aneCloseCount]
  | cons e rest ih => cases e with | ane ev => cases ev <;> simp [aneCloseCount, ih] <;> omega

theorem maxSectionSize_lt_2_32 : maxSectionSize < 2 ^ 32 := by
  unfold maxSectionSize; decide

private theorem srvMemOk_of_frame {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m m' : Arm64.Memory} (h : ServerMemOk P ctx m) (hf : MemFramePreserved m m') :
    ServerMemOk P ctx m' :=
  ⟨keepsFrozen_trans h.keepsFrozen hf.1, fun off hoff => (hf.2.1 _).trans (h.bssPerm off hoff),
   fun off hoff => hf.2.2 _ (h.bssMeta off hoff)⟩

private theorem sealHwxWithTarget_target {t : TaskStream.Target} {vh : VerifiedHwx}
    (h : sealHwxWithTarget t vh.hwx vh.sections = .ok vh) : vh.info.target = t := by
  unfold sealHwxWithTarget at h
  cases hs : sealHwx vh.hwx vh.sections with
  | error _ => simp [hs, bind, Except.bind] at h
  | ok v =>
    simp only [hs, bind, Except.bind] at h
    by_cases hne : (v.info.target != t) = true
    · simp [hne] at h
    · simp only [hne, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h; cases h1 : v.info.target <;> cases h2 : t <;> first | rfl | (rw [h1, h2] at hne; exact absurd hne (by decide))

private theorem foldl_count_output_eq_filter_len (xs : List ValidatedSurface) (acc : Nat) :
    xs.foldl (fun n sf => if sf.direction == .output then n + 1 else n) acc =
      acc + (xs.filter (·.direction == .output)).length := by
  induction xs generalizing acc with
  | nil => simp
  | cons sf rest ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases (sf.direction == .output)
    · simpa using ih acc
    · simp only [↓reduceIte, List.length_cons]; rw [ih (acc + 1)]; omega

private theorem srvPhase0Fetches {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m) :
    OnnxPhase0InitFetches m := fun k hk => by
  match k with | 0|1|2|3|4|5|6|7|8 => exact fetch_serverStart_eq hmem (by decide) rfl | _ + 9 => omega

theorem srvOpenAneFetches {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m) :
    ServerOpenAneFdFetches m 9 10#5 0x98#64 0x3c4#64 := fun k hk => by
  match k with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14 => exact fetch_serverStart_eq hmem (by decide) rfl | _ + 15 => omega

private theorem srvPopulateFetches {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m) :
    OnnxPopulateLoadArgsFetches m 30 := fun k hk => by
  match k with | 0|1|2|3|4|5|6|7 => exact fetch_serverStart_eq hmem (by decide) rfl | _ + 8 => omega

private theorem srvIoctlLoadFetches {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m) :
    ServerIoctlH16LoadExtFetches m 38 10#5 26#5 32#12 0x35c#64 0xffffffffffffff68#64 := fun k hk => by
  match k with | 0|1|2|3|4|5|6|7|8|9 => exact fetch_serverStart_eq hmem (by decide) rfl | _ + 10 => omega

-- ============================================================================
-- 2. Inline `zero_load_args` (`pcAt 26 → 30`), `PreMmapInv`, Load Loop, & Phase 0
-- ============================================================================

private theorem srvZeroLoadArgsLoop {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} (rem : Nat) (hremPos : 0 < rem) :
    ∀ {off : Nat} {s : VaneState} {tr : List VaneEffect},
      off + 8 * rem ≤ P.L.seg1MemSz → s.cpu.status = .Running → s.cpu.pc = pcAt 26 →
      ServerMemOk P ctx s.cpu.mem → s.cpu.readReg64 Reg.x9 = srvBssAddr P.L off →
      s.cpu.readReg64 Reg.x11 = BitVec.ofNat 64 rem →
      (∀ s', s'.cpu.status = .Running → s'.cpu.pc = pcAt 30 →
        MemFramePreserved s.cpu.mem s'.cpu.mem → s'.cpu.os = s.cpu.os → s'.dev = s.dev →
        (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 11#5 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        (∀ k < 8 * rem, s'.cpu.mem.read8 (srvBssAddr P.L off + BitVec.ofNat 64 k) = 0#8) →
        (∀ a, (∀ k < 8 * rem, a ≠ srvBssAddr P.L off + BitVec.ofNat 64 k) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  intro off s tr hbound hrun hpc hmem hx9 hx11 hcont
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  let Pre : Nat → BitVec 64 → VaneState → Prop
    | 0, _, st => st.cpu.status = .Running ∧ st.cpu.pc = pcAt 30 ∧ ServerMemOk P ctx st.cpu.mem
    | k + 1, dst, st => st.cpu.status = .Running ∧ st.cpu.pc = pcAt 26 ∧ ServerMemOk P ctx st.cpu.mem ∧
        st.cpu.readReg64 .x9 = dst ∧ st.cpu.readReg64 .x11 = BitVec.ofNat 64 (k + 1)
  let Post := fun s0 s1 : VaneState =>
    s1.cpu.status = .Running ∧ s1.cpu.pc = pcAt 30 ∧ MemFramePreserved s0.cpu.mem s1.cpu.mem ∧
    s1.cpu.os = s0.cpu.os ∧ (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 11#5 → s1.cpu.readReg64 (.gpr r) = s0.cpu.readReg64 (.gpr r))
  let StepPost := fun k dst (s0 s1 : VaneState) =>
    Pre k (dst + 8#64) s1 ∧ MemFramePreserved s0.cpu.mem s1.cpu.mem ∧ s1.cpu.os = s0.cpu.os ∧
    (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 11#5 → s1.cpu.readReg64 (.gpr r) = s0.cpu.readReg64 (.gpr r))
  refine vaneSep_memzero8_raw_loop Pre Post StepPost ?_ ?_ (fun _ _ _ _ _ h => h.1)
    (fun _ _ _ _ _ _ hsp hp => ⟨hp.1, hp.2.1, hsp.2.1.trans hp.2.2.1, hp.2.2.2.1.trans hsp.2.2.1,
      fun r h9 h11 => (hp.2.2.2.2 r h9 h11).trans (hsp.2.2.2 r h9 h11)⟩)
    (q := rem) (by omega) (by cases rem with | zero => omega | succ r => exact ⟨hrun, hpc, hmem, hx9, hx11⟩)
    (hmem.canWrite_bss (by omega)) ?_
  · intro _ st _ _ ⟨hr, hp, _⟩ hnext; exact hnext st ⟨hr, hp, MemFramePreserved.refl _, rfl, fun _ _ _ => rfl⟩ rfl rfl
  · intro _ st _ k dst hlt ⟨hrun', hpc', hmem', hx9', hx11'⟩ hcw hnext
    have hf1 := memFramePreserved_write64 (m := st.cpu.mem) (addr := dst) 0#64 hcw
    have hmem1 := srvMemOk_of_frame hmem' hf1
    refine ss_str64 26 .xzr .x9 0#64 dst 0#64 hrun' hpc' hmem' (by rw [hx9', BitVec.add_zero]) rfl hcw ?_
    refine ss_addImm 27 .x9 .x9 8#12 false (dst + 8#64) hrun' rfl hmem1 (by simp [hx9']) ?_
    refine ss_subImm 28 .x11 .x11 1#12 false (BitVec.ofNat 64 k) hrun' rfl hmem1
      (by simp [readReg64_writeReg64_gpr, hx11']; exact bv64_sub_ofNat (a := k + 1) (b := 1) (by omega) (by omega)) ?_
    have hreg : ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 11#5 →
        (((((st.cpu.setMem (st.cpu.mem.write64 dst 0#64)).setPC (pcAt 27)).writeReg64 .x9 (dst + 8#64)).setPC (pcAt 28)).writeReg64 .x11 (BitVec.ofNat 64 k)).readReg64 (.gpr r) = st.cpu.readReg64 (.gpr r) := fun r h9 h11 => by
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9, beq_false_of_ne h11]
    cases k with
    | zero =>
      refine ss_cbnz_false 29 .x11 0xfffffffffffffff4#64 hrun' rfl hmem1 (by simp [readReg64_writeReg64_gpr]) ?_
      exact hnext _ ⟨⟨hrun', rfl, hmem1⟩, hf1, rfl, hreg⟩ rfl rfl
    | succ k' =>
      refine ss_cbnz_true 29 26 .x11 0xfffffffffffffff4#64 hrun' rfl hmem1
        (by simp [readReg64_writeReg64_gpr]; exact bv64_ofNat_ne (a := k' + 1) (b := 0) (by omega) (by omega) (by omega)) ?_
      exact hnext _ ⟨⟨hrun', rfl, hmem1, by simp [readReg64_writeReg64_gpr], by simp [readReg64_writeReg64_gpr]⟩, hf1, rfl, hreg⟩ rfl rfl
  · intro s' ⟨hrun', hpc', hf', hos', hreg'⟩ hdev' hzero' hout'
    exact hcont s' hrun' hpc' hf' hos' hdev' hreg' hzero' hout'

/-- Pre-`mmap` startup invariant after loading `loaded ≤ P.L.numSlots` slots. -/
structure PreMmapInv {chain buf srv} (P : CompiledServerPlan chain buf srv)
    (ctx : ServerLoadedCtx P) (s : VaneState) (tr : List VaneEffect) (loaded : Nat) (shm : ShmSlotState) : Prop where
  running : s.cpu.status = .Running
  memOk : ServerMemOk P ctx s.cpu.mem
  permEq : ∀ a, s.cpu.mem.perm a = ctx.s0.mem.perm a
  loadedLe : loaded ≤ P.L.numSlots
  x19 : s.cpu.readReg64 Reg.x19 = BitVec.ofNat 64 CFG_VADDR
  x20 : s.cpu.readReg64 Reg.x20 = srvBssAddr P.L P.L.slotFdsBssOff
  x21 : s.cpu.readReg64 Reg.x21 = BitVec.ofNat 64 loaded
  x23 : s.cpu.readReg64 Reg.x23 = srvBssAddr P.L P.L.loadArgsBssOff
  x24 : s.cpu.readReg64 Reg.x24 = BitVec.ofNat 64 P.L.numSlots
  x25 : s.cpu.readReg64 Reg.x25 = BitVec.ofNat 64 P.L.numSlots
  x26 : s.cpu.readReg64 Reg.x26 = rodataAddr (P.L.slotTableOff + 32 * loaded)
  x28 : s.cpu.readReg64 Reg.x28 = 0#64
  traceNil : s.cpu.os.trace = []
  stdinPos0 : s.cpu.os.fs.stdinPos = 0
  stdioClosed0 : s.cpu.os.fs.stdioClosed = 0#3
  stdinQueueNil : s.cpu.os.fs.stdinQueue = []
  fd0 : ∃ d0, s.cpu.os.fs.fds 0#64 = some d0 ∧ d0.kind = .stdio ∧ d0.accMode.canRead = true
  fd1 : ∃ d1, s.cpu.os.fs.fds 1#64 = some d1 ∧ d1.kind = .stdio ∧ d1.accMode.canWrite = true
  fd3 : ∃ d3, s.cpu.os.fs.fds 3#64 = some d3 ∧ d3.kind = .custom SHM_SLOT_TAG
  aneOpen : ∀ j < loaded, isAneFd s.cpu.os (BitVec.ofNat 64 (4 + j)) = true
  fdsFree : ∀ n, 4 + loaded ≤ n → n < AsmCore.FsState.maxOpenFds → s.cpu.os.fs.fds (BitVec.ofNat 64 n) = none
  slotFdsMem : ∀ j < loaded, s.cpu.mem.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) = BitVec.ofNat 64 (4 + j)
  inBssZero : ∀ off, P.L.inBaseBssOff ≤ off → off < P.L.seg1MemSz → s.cpu.mem.read8 (srvBssAddr P.L off) = 0#8
  aneSlots : ∀ j (hj : j < loaded),
    let vh := chain.stageHwx[j]'(P.L.numSlots_eq ▸ Nat.lt_of_lt_of_le hj loadedLe)
    ∃ prog : AneLoadedProg,
      s.dev.ane.slots (BitVec.ofNat 64 (4 + j)) = some (some prog) ∧
      prog.hwx = vh.hwx ∧ prog.info = vh.info ∧ prog.sections = vh.sections ∧
      verifyHwxTasksWithFootprints prog.hwx prog.info true = .ok (prog.summary, prog.fps)
  slotsNoneOut : ∀ fd, (∀ j < loaded, fd ≠ BitVec.ofNat 64 (4 + j)) → s.dev.ane.slots fd = none
  dmabufsNone : s.dev.ane.dmabufs = (fun _ => none)
  fencesNone : s.dev.ane.fences = (fun _ => none)
  shmEq : s.dev.ane.shm = some shm
  weightsNone : s.dev.ane.weights = none
  deviceFaultNone : s.dev.ane.deviceFault = none
  loadsTotalEq : s.dev.ane.loadsTotal = loaded
  openCnt : aneOpenCount tr = loaded
  loadCnt : aneLoadCount tr = loaded
  closeCnt : aneCloseCount tr = 0
  execCnt : accelExecCount tr = 0

/-- Phase 1 load loop (`load_loop`, `pcAt 9 → 48`): opens `/dev/accel/accel0` and calls
    `IOCTL_ANE_H16_LOAD_EXT` for all remaining `rem` program slots. -/
theorem srvLoadLoop_run {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P} {shm : ShmSlotState}
    {done : VaneState → List VaneEffect → Prop}
    (hTarget : P.vc.prog.graph.target = target ∧ P.vc.part.target = target) (rem : Nat) :
    ∀ {loaded : Nat} {s : VaneState} {tr : List VaneEffect},
      loaded + rem = P.L.numSlots → s.cpu.pc = pcAt 9 → PreMmapInv P ctx s tr loaded shm →
      (∀ s' tr', PreMmapInv P ctx s' tr' P.L.numSlots shm → s'.cpu.pc = pcAt 48 →
        VaneServerStepReachesTrace target done s' tr') →
      VaneServerStepReachesTrace target done s tr := by
  have hB := srvBss_bounds P; have hSlotsLe := P.L.numSlots_le; unfold MAX_SERVER_PROGRAM_SLOTS at hSlotsLe
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hSeg0Len : srv.elfBytes.length = P.L.seg0Len := by rw [P.L.elfBytes_eq, baBytes_length, P.L.buf_size]
  have hSeg1 : SEG0_VADDR + P.L.seg0Len ≤ P.L.seg1Vaddr := by rw [P.L.seg1Vaddr_eq]; exact alignUp_ge _ _
  induction rem with
  | zero =>
    intro loaded s tr hsum hpc hinv hcont
    have hEq : loaded = P.L.numSlots := by omega
    subst hEq
    refine serverOpenAneFd_done_core (pcBase := 9) (pcExit := 48) (fdReg := 10#5) (offExit := 0x98#64) (offErr := 0x3c4#64)
      hinv.running hpc (srvOpenAneFetches hinv.memOk) (by unfold pcAt; decide) hinv.x21 hinv.x24 ?_
    intro s' hrun' hpc' hmem' hos' hdev' hreg'
    exact hcont s' tr { hinv with
      running := hrun', memOk := hmem' ▸ hinv.memOk, permEq := fun a => by rw [hmem']; exact hinv.permEq a,
      x19 := (hreg' 19#5).trans hinv.x19, x20 := (hreg' 20#5).trans hinv.x20, x21 := (hreg' 21#5).trans hinv.x21,
      x23 := (hreg' 23#5).trans hinv.x23, x24 := (hreg' 24#5).trans hinv.x24, x25 := (hreg' 25#5).trans hinv.x25,
      x26 := (hreg' 26#5).trans hinv.x26, x28 := (hreg' 28#5).trans hinv.x28,
      traceNil := hos' ▸ hinv.traceNil, stdinPos0 := hos' ▸ hinv.stdinPos0, stdioClosed0 := hos' ▸ hinv.stdioClosed0,
      stdinQueueNil := hos' ▸ hinv.stdinQueueNil, fd0 := hos' ▸ hinv.fd0, fd1 := hos' ▸ hinv.fd1, fd3 := hos' ▸ hinv.fd3,
      aneOpen := fun j hj => hos' ▸ hinv.aneOpen j hj, fdsFree := fun n h1 h2 => hos' ▸ hinv.fdsFree n h1 h2,
      slotFdsMem := fun j hj => hmem' ▸ hinv.slotFdsMem j hj, inBssZero := fun o h1 h2 => hmem' ▸ hinv.inBssZero o h1 h2,
      aneSlots := fun j hj => hdev' ▸ hinv.aneSlots j hj, slotsNoneOut := fun fd hf => hdev' ▸ hinv.slotsNoneOut fd hf,
      dmabufsNone := hdev' ▸ hinv.dmabufsNone, fencesNone := hdev' ▸ hinv.fencesNone, shmEq := hdev' ▸ hinv.shmEq,
      weightsNone := hdev' ▸ hinv.weightsNone, deviceFaultNone := hdev' ▸ hinv.deviceFaultNone,
      loadsTotalEq := hdev' ▸ hinv.loadsTotalEq } hpc'
  | succ rem' ih =>
    intro k s tr hsum hpc hinv hcont
    have hk : k < P.L.numSlots := by omega
    have hkS : k < P.L.slots.length := P.L.slots_len.symm ▸ hk
    have hkH : k < chain.stageHwx.size := P.L.numSlots_eq ▸ hk
    let lay := P.L.slots[k]'hkS; let vh := chain.stageHwx[k]'hkH
    have hBlobs := P.L.slot_blobs_at k hkS hkH
    rcases P.stage_plan k hk with ⟨hSurfLo, hSurfHi, hHwxPos, hHwxMax, hGenV, hOpV, hProcV, hTpropV, _⟩
    have hSeal := chain.stageHwxSealed k hkH
    rcases sealHwxWithTarget_parts hSeal with ⟨hValHwx, ⟨fps, hVerFps⟩, hValSecs⟩
    have hVhTgt : vh.info.target = target :=
      (sealHwxWithTarget_target hSeal).trans ((by rw [P.kind_eq]; rfl : chain.kind.target = P.vc.prog.graph.target).trans hTarget.1)
    have hOut1 : vh.info.surfaces.toList.foldl (fun n sf => if sf.direction == .output then n + 1 else n) 0 = 1 := by
      rcases srvStage_single_output_surface P hk with ⟨_, hFilt, _⟩
      have h1 : (vh.info.surfaces.toList.filter (·.direction == .output)).length = (vh.info.surfaces.filter (·.direction == .output)).size := by
        rw [← Array.toList_filter, Array.length_toList]
      rw [foldl_count_output_eq_filter_len, Nat.zero_add, h1, hFilt]; rfl
    refine onnxLoadSlot_core (elfBytes := srv.elfBytes) (pcPop := 30) (k := k) (numSlots := P.L.numSlots)
      (slotTableOff := P.L.slotTableOff) (devPathOff := P.L.devPathOff)
      (offExit := 0x98#64) (offErrOpen := 0x3c4#64) (offErrIoctl := 0x35c#64) (offBack := 0xffffffffffffff68#64)
      (slotFdsBase := srvBssAddr P.L P.L.slotFdsBssOff) (loadArgsAddr := srvBssAddr P.L P.L.loadArgsBssOff)
      (lay := lay) (vh := vh) hk (by omega) (by unfold pcAt; decide) hinv.running hpc
      (fun m' hf => let hm := srvMemOk_of_frame hinv.memOk hf; ⟨srvOpenAneFetches hm, srvPopulateFetches hm, srvIoctlLoadFetches hm⟩)
      hinv.x19 hinv.x20 hinv.x21 hinv.x23 hinv.x24 hinv.x26
      (by simpa [rodataAddr] using srvCfg_read64_at hinv.memOk 0 (SEG0_VADDR + P.L.devPathOff))
      (srvRodata_readCString_devPath hinv.memOk) hinv.deviceFaultNone hinv.stdioClosed0
      (by rcases hinv.fd3 with ⟨d3, h, _⟩; exact ⟨d3, h⟩) hinv.aneOpen hinv.fdsFree
      (fun j hj => by rw [srvBssAddr_add]; exact hinv.slotFdsMem j hj) hinv.slotsNoneOut
      (by rw [srvBssAddr_add]; exact hinv.memOk.canWrite_bss (by omega))
      (srvBss_userRangeOk P.L (by unfold H16_LOAD_EXT_ARGS_SIZE; omega))
      (hinv.memOk.canRead_bss (by unfold H16_LOAD_EXT_ARGS_SIZE; omega))
      (hinv.memOk.canWrite_bss (by unfold H16_LOAD_EXT_ARGS_SIZE; omega))
      (fun j hj b hb c hc => by
        rw [srvBssAddr_add, srvBssAddr_add, srvBssAddr_add]
        exact bv64_ofNat_ne (by omega) (by omega) (by omega))
      (fun m' hf off bs h => let t := srv_seg0_bytesAt_mem (srvMemOk_of_frame hinv.memOk hf) h; ⟨t.1, t.2.1⟩)
      (fun off len hfit => srvRodata_userRangeOk P.L (by rw [← hSeg0Len]; exact hfit))
      (P.L.slotTable_at k hkS) hBlobs
      (by have h := hBlobs.2.2.2.2.2.1.1; rw [hSeg0Len, baBytes_length] at h; dsimp only [vh] at h ⊢; omega)
      hHwxPos hHwxMax hGenV hOpV hProcV hTpropV (fun _ hv => Nat.lt_of_le_of_lt hv.2.1 maxSectionSize_lt_2_32)
      hValHwx hVerFps hValSecs
      hVhTgt
      (by
        rw [hinv.loadsTotalEq]
        cases ht : target with
        | h16 =>
          have h1 := P.h16_single_stage (hTarget.2.trans ht)
          have hk0 : k = 0 := by omega
          rw [hk0]; rfl
        | h17 => rfl)
      hSurfLo (by unfold ANE_MAX_SURFACES; omega) hOut1
      (fun sB hB_run hB_pc hfB hB_x23 hNextZ => by
        have hB_mem := srvMemOk_of_frame hinv.memOk hfB
        refine ss_movReg 24 .x9 .x23 (srvBssAddr P.L P.L.loadArgsBssOff) hB_run hB_pc hB_mem hB_x23 ?_
        refine ss_movz 25 .x11 31#16 0 31#64 hB_run rfl hB_mem ?_
        apply srv_with_state; intro sPreZ hsPreZ
        have hPreZ_mem : sPreZ.cpu.mem = sB.cpu.mem := by rw [hsPreZ]; rfl
        refine srvZeroLoadArgsLoop 31 (by omega) (off := P.L.loadArgsBssOff) (s := sPreZ) (by omega)
          (by rw [hsPreZ]; exact hB_run) (by rw [hsPreZ]; rfl) (hPreZ_mem ▸ hB_mem)
          (by rw [hsPreZ]; simp [readReg64_writeReg64_gpr]) (by rw [hsPreZ]; simp [readReg64_writeReg64_gpr]) ?_
        intro sZ hZ_run hZ_pc hfZ hZ_os hZ_dev hZ_reg hZ_zero hZ_out
        exact hNextZ sZ hZ_run hZ_pc (hPreZ_mem ▸ hfZ) (by rw [hZ_os, hsPreZ]; rfl) (by rw [hZ_dev, hsPreZ])
          (fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hZ_reg, hsPreZ, readReg64_writeReg64_gpr])
          hZ_zero (fun a ha => (hZ_out a ha).trans (by rw [hPreZ_mem]))) ?_
    intro sEnd fps hEnd_run hEnd_pc hfAll hEnd_out ⟨hTr, hPos, hSc, hSq⟩ hFds0 hAneO hFdsF hSlotFds
      hVerFps hSlK hSlPrev hSlOut ⟨hDm, hFn, hShm, hWt, hFlt, hLt⟩ hEnd_x21 hEnd_x26 hEnd_reg
    exact ih (loaded := k + 1) (by omega) hEnd_pc {
      running := hEnd_run, memOk := srvMemOk_of_frame hinv.memOk hfAll
      permEq := fun a => (hfAll.2.1 a).trans (hinv.permEq a), loadedLe := by omega
      x19 := (hEnd_reg 19#5 (by simp)).trans hinv.x19, x20 := (hEnd_reg 20#5 (by simp)).trans hinv.x20
      x21 := hEnd_x21, x23 := (hEnd_reg 23#5 (by simp)).trans hinv.x23
      x24 := (hEnd_reg 24#5 (by simp)).trans hinv.x24, x25 := (hEnd_reg 25#5 (by simp)).trans hinv.x25
      x26 := hEnd_x26, x28 := (hEnd_reg 28#5 (by simp)).trans hinv.x28
      traceNil := hTr.trans hinv.traceNil, stdinPos0 := hPos.trans hinv.stdinPos0
      stdioClosed0 := hSc.trans hinv.stdioClosed0, stdinQueueNil := hSq.trans hinv.stdinQueueNil
      fd0 := by rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, hFds0 0 (by omega)]; exact hinv.fd0
      fd1 := by rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, hFds0 1 (by omega)]; exact hinv.fd1
      fd3 := by rw [show (3#64 : BitVec 64) = BitVec.ofNat 64 3 from rfl, hFds0 3 (by omega)]; exact hinv.fd3
      aneOpen := hAneO, fdsFree := hFdsF
      slotFdsMem := fun j hj => by rw [← srvBssAddr_add]; exact hSlotFds j hj
      inBssZero := fun off ho1 ho2 => by
        rw [hEnd_out _
          (fun b hb => by rw [srvBssAddr_add, srvBssAddr_add]; exact bv64_ofNat_ne (by omega) (by omega) (by omega))
          (fun c hc => by rw [srvBssAddr_add]; exact bv64_ofNat_ne (by omega) (by omega) (by omega))]
        exact hinv.inBssZero off ho1 ho2
      aneSlots := fun j hj => by
        by_cases hje : j = k
        · subst hje; exact ⟨_, hSlK, rfl, rfl, rfl, hVerFps⟩
        · rw [hSlPrev j (by omega)]; exact hinv.aneSlots j (by omega)
      slotsNoneOut := hSlOut, dmabufsNone := hDm.trans hinv.dmabufsNone, fencesNone := hFn.trans hinv.fencesNone
      shmEq := hShm.trans hinv.shmEq, weightsNone := hWt.trans hinv.weightsNone
      deviceFaultNone := hFlt.trans hinv.deviceFaultNone, loadsTotalEq := by rw [hLt, hinv.loadsTotalEq]
      openCnt := by rw [aneOpenCount_append, aneOpenCount_append, hinv.openCnt]; rfl
      loadCnt := by rw [aneLoadCount_append, aneLoadCount_append, hinv.loadCnt]; simp [aneLoadCount]
      closeCnt := by rw [aneCloseCount_append, aneCloseCount_append, hinv.closeCnt]; rfl
      execCnt := by rw [accelExecCount_append, accelExecCount_append, hinv.execCnt]; rfl
    } hcont

/-- Phase 0 config loads (`pcAt 0 → 9`). -/
theorem srv_startup_open_run {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {s0 : VaneState}
    (hrun : s0.cpu.status = .Running) (hpc : s0.cpu.pc = BitVec.ofNat 64 ENTRY_VADDR)
    (hmem : ServerMemOk P ctx s0.cpu.mem)
    (hcont : ∀ s1,
      s1.cpu.status = .Running → s1.cpu.pc = pcAt 9 → s1.cpu.mem = s0.cpu.mem →
      s1.cpu.os = s0.cpu.os → s1.dev = s0.dev →
      s1.cpu.readReg64 Reg.x19 = BitVec.ofNat 64 CFG_VADDR →
      s1.cpu.readReg64 Reg.x20 = srvBssAddr P.L P.L.slotFdsBssOff →
      s1.cpu.readReg64 Reg.x21 = 0#64 →
      s1.cpu.readReg64 Reg.x23 = srvBssAddr P.L P.L.loadArgsBssOff →
      s1.cpu.readReg64 Reg.x24 = BitVec.ofNat 64 P.L.numSlots →
      s1.cpu.readReg64 Reg.x25 = BitVec.ofNat 64 P.L.numSlots →
      s1.cpu.readReg64 Reg.x26 = rodataAddr P.L.slotTableOff →
      s1.cpu.readReg64 Reg.x28 = 0#64 →
      VaneServerStepReachesTrace target done s1 []) :
    VaneServerStepReachesTrace target done s0 [] :=
  onnxPhase0Init_core hrun hpc (srvPhase0Fetches hmem)
    (srvCfg_read64_at hmem 12 (P.L.seg1Vaddr + P.L.slotFdsBssOff))
    (srvCfg_read64_at hmem 13 (P.L.seg1Vaddr + P.L.loadArgsBssOff))
    (srvCfg_read64_at hmem 1 P.L.numSlots)
    (let h3 := srvCfg_read64_at hmem 3 P.L.steps.length; ⟨P.steps_len ▸ h3.1, h3.2⟩)
    (srvCfg_read64_at hmem 2 (SEG0_VADDR + P.L.slotTableOff)) hcont

end Vane.Proofs.Elf.ServerLoadLoop
