module

public import Vane.Proofs.Elf.Spatial.Loader
import Vane.Proofs.Elf.Spatial.Leaf
public import Vane.Proofs.Elf.Core.LoadLoopComb
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.Server.LoadLoop
import all Vane.Proofs.Elf.Spatial.Loader

public section

/-!
# Spatially Tiled `VaneServer` Startup Load Loop (`Vane.Proofs.Elf.SpatialServerLoad`)

Proves:
1. Phase 0 config loads (`sp_startup_open_run`, `pcAt 0 → 9`), delegating to
   `Vane.Proofs.Elf.Core.LoadLoopComb.onnxPhase0Init_core`.
2. `SpPreMmapInv` loop invariant and `sp_load_loop_run` (`load_loop`, `pcAt 9 → 45`), delegating
   the loop iteration to `Vane.Proofs.Elf.Core.LoadLoopComb.onnxLoadSlot_core` and `zero_load_args`
   to `sp_memzero8_spec`.
-/

namespace Vane.Proofs.Elf.SpatialServerLoad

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
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerLoadLoop
open Vane.Proofs.Elf.SpatialServerDecode
open Vane.Proofs.Elf.SpatialServerLayout
open Vane.Proofs.Elf.SpatialServerLoader
open Vane.Proofs.Elf.SpatialServerLeaf

private theorem spRodata_userRangeOk {chain buf srv} (L : SpatialServerLayout chain buf srv)
    {off len : Nat} (hfit : off + len ≤ L.seg0Len) : userRangeOk (rodataAddr off) len = true := by
  have hMax := L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hSeg1 : SEG0_VADDR + L.seg0Len ≤ L.seg1Vaddr := by rw [L.seg1Vaddr_eq]; exact alignUp_ge _ _
  have hSeg0 : SEG0_VADDR = 0x400000 := rfl
  unfold userRangeOk rodataAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega

private theorem spBss_userRangeOk {chain buf srv} (L : SpatialServerLayout chain buf srv)
    {off len : Nat} (hfit : off + len ≤ L.seg1MemSz) : userRangeOk (spBssAddr L off) len = true := by
  have hMax := L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hSeg1 : SEG0_VADDR + L.seg0Len ≤ L.seg1Vaddr := by rw [L.seg1Vaddr_eq]; exact alignUp_ge _ _
  have hSeg0 : SEG0_VADDR = 0x400000 := rfl
  unfold userRangeOk spBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp; omega

private theorem spMemOk_of_frame {chain vt buf srv} {P : SpatialServerPlan chain vt buf srv}
    {ctx : SpatialLoadedCtx P} {m m' : Arm64.Memory} (h : SpatialMemOk P ctx m) (hf : MemFramePreserved m m') :
    SpatialMemOk P ctx m' := h.of_perm_meta_frozen hf.1 hf.2.1 hf.2.2

private theorem spPhase0Fetches {m : Arm64.Memory} (hc : SpCodeLoaded m) : OnnxPhase0InitFetches m :=
  fun k hk => by match k with | 0|1|2|3|4|5|6|7|8 => exact hc.fetch _ (by decide) | _ + 9 => omega

theorem spOpenAneFetches {m : Arm64.Memory} (hc : SpCodeLoaded m) :
    ServerOpenAneFdFetches m 9 10#5 0x8c#64 0x370#64 :=
  fun k hk => by match k with | 0|1|2|3|4|5|6|7|8|9|10|11|12|13|14 => exact hc.fetch _ (by decide) | _ + 15 => omega

private theorem spPopulateFetches {m : Arm64.Memory} (hc : SpCodeLoaded m) : OnnxPopulateLoadArgsFetches m 27 :=
  fun k hk => by match k with | 0|1|2|3|4|5|6|7 => exact hc.fetch _ (by decide) | _ + 8 => omega

private theorem spIoctlLoadFetches {m : Arm64.Memory} (hc : SpCodeLoaded m) :
    ServerIoctlH16LoadExtFetches m 35 10#5 26#5 32#12 0x314#64 0xffffffffffffff74#64 :=
  fun k hk => by match k with | 0|1|2|3|4|5|6|7|8|9 => exact hc.fetch _ (by decide) | _ + 10 => omega

/-- Pre-`mmap` startup invariant for the spatially-tiled server after loading `loaded ≤ numSlots` slots. -/
structure SpPreMmapInv {chain vt buf srv} (P : SpatialServerPlan chain vt buf srv)
    (ctx : SpatialLoadedCtx P) (s : VaneState) (tr : List VaneEffect) (loaded : Nat) (shm : ShmSlotState) : Prop where
  running : s.cpu.status = .Running
  memOk : SpatialMemOk P ctx s.cpu.mem
  permEq : ∀ a, s.cpu.mem.perm a = ctx.s0.mem.perm a
  loadedLe : loaded ≤ P.L.numSlots
  x19 : s.cpu.readReg64 Reg.x19 = BitVec.ofNat 64 CFG_VADDR
  x20 : s.cpu.readReg64 Reg.x20 = spBssAddr P.L P.L.slotFdsBssOff
  x21 : s.cpu.readReg64 Reg.x21 = BitVec.ofNat 64 loaded
  x23 : s.cpu.readReg64 Reg.x23 = spBssAddr P.L P.L.loadArgsBssOff
  x24 : s.cpu.readReg64 Reg.x24 = BitVec.ofNat 64 P.L.numSlots
  x25 : s.cpu.readReg64 Reg.x25 = BitVec.ofNat 64 P.L.tileSteps.length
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
  slotFdsMem : ∀ j < loaded, s.cpu.mem.read64 (spBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) = BitVec.ofNat 64 (4 + j)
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

/-- Phase 0 config loads (`pcAt 0 → 9`). -/
theorem sp_startup_open_run {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {s0 : VaneState}
    (hrun : s0.cpu.status = .Running) (hpc : s0.cpu.pc = BitVec.ofNat 64 ENTRY_VADDR)
    (hmem : SpatialMemOk P ctx s0.cpu.mem)
    (hcont : ∀ s1,
      s1.cpu.status = .Running → s1.cpu.pc = pcAt 9 → s1.cpu.mem = s0.cpu.mem →
      s1.cpu.os = s0.cpu.os → s1.dev = s0.dev →
      s1.cpu.readReg64 Reg.x19 = BitVec.ofNat 64 CFG_VADDR →
      s1.cpu.readReg64 Reg.x20 = spBssAddr P.L P.L.slotFdsBssOff →
      s1.cpu.readReg64 Reg.x21 = 0#64 →
      s1.cpu.readReg64 Reg.x23 = spBssAddr P.L P.L.loadArgsBssOff →
      s1.cpu.readReg64 Reg.x24 = BitVec.ofNat 64 P.L.numSlots →
      s1.cpu.readReg64 Reg.x25 = BitVec.ofNat 64 P.L.tileSteps.length →
      s1.cpu.readReg64 Reg.x26 = rodataAddr P.L.slotTableOff →
      s1.cpu.readReg64 Reg.x28 = 0#64 →
      VaneServerStepReachesTrace target done s1 []) :
    VaneServerStepReachesTrace target done s0 [] :=
  onnxPhase0Init_core hrun hpc (spPhase0Fetches hmem.codeLoaded)
    (spCfg_read64_at hmem 12 (P.L.seg1Vaddr + P.L.slotFdsBssOff))
    (spCfg_read64_at hmem 13 (P.L.seg1Vaddr + P.L.loadArgsBssOff))
    (spCfg_read64_at hmem 1 P.L.numSlots)
    (spCfg_read64_at hmem 3 P.L.tileSteps.length)
    (spCfg_read64_at hmem 2 (SEG0_VADDR + P.L.slotTableOff)) hcont

/-- Phase 1 load loop (`load_loop`, `pcAt 9 → 45`): opens `/dev/accel/accel0` and calls
    `IOCTL_ANE_H16_LOAD_EXT` for all remaining `rem` tile program slots. -/
theorem sp_load_loop_run {target : TaskStream.Target} {chain vt buf srv}
    {P : SpatialServerPlan chain vt buf srv} {ctx : SpatialLoadedCtx P} {shm : ShmSlotState}
    {done : VaneState → List VaneEffect → Prop} (hTarget : vt.tiled.target = target) (rem : Nat) :
    ∀ {loaded : Nat} {s : VaneState} {tr : List VaneEffect},
      loaded + rem = P.L.numSlots → s.cpu.pc = pcAt 9 → SpPreMmapInv P ctx s tr loaded shm →
      (∀ s' tr', SpPreMmapInv P ctx s' tr' P.L.numSlots shm → s'.cpu.pc = pcAt 45 →
        VaneServerStepReachesTrace target done s' tr') →
      VaneServerStepReachesTrace target done s tr := by
  have hB := spBss_bounds P; have hSlotsLe := P.L.numSlots_le; unfold SPATIAL_MAX_SERVER_SLOTS at hSlotsLe
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hSeg0Len : srv.elfBytes.length = P.L.seg0Len := by rw [P.L.elfBytes_eq, baBytes_length, P.L.buf_size]
  have hSeg1 : SEG0_VADDR + P.L.seg0Len ≤ P.L.seg1Vaddr := by rw [P.L.seg1Vaddr_eq]; exact alignUp_ge _ _
  induction rem with
  | zero =>
    intro loaded s tr hsum hpc hinv hcont
    have hEq : loaded = P.L.numSlots := by omega
    subst hEq
    refine serverOpenAneFd_done_core (pcBase := 9) (pcExit := 45) (fdReg := 10#5) (offExit := 0x8c#64) (offErr := 0x370#64)
      hinv.running hpc (spOpenAneFetches hinv.memOk.codeLoaded) (by unfold pcAt; decide) hinv.x21 hinv.x24 ?_
    intro s' hrun' hpc' hmem' hos' hdev' hreg'
    exact hcont s' tr { hinv with
      running := hrun', memOk := hmem' ▸ hinv.memOk, permEq := fun a => by rw [hmem']; exact hinv.permEq a,
      x19 := (hreg' 19#5).trans hinv.x19, x20 := (hreg' 20#5).trans hinv.x20, x21 := (hreg' 21#5).trans hinv.x21,
      x23 := (hreg' 23#5).trans hinv.x23, x24 := (hreg' 24#5).trans hinv.x24, x25 := (hreg' 25#5).trans hinv.x25,
      x26 := (hreg' 26#5).trans hinv.x26, x28 := (hreg' 28#5).trans hinv.x28,
      traceNil := hos' ▸ hinv.traceNil, stdinPos0 := hos' ▸ hinv.stdinPos0, stdioClosed0 := hos' ▸ hinv.stdioClosed0,
      stdinQueueNil := hos' ▸ hinv.stdinQueueNil, fd0 := hos' ▸ hinv.fd0, fd1 := hos' ▸ hinv.fd1, fd3 := hos' ▸ hinv.fd3,
      aneOpen := fun j hj => hos' ▸ hinv.aneOpen j hj, fdsFree := fun n h1 h2 => hos' ▸ hinv.fdsFree n h1 h2,
      slotFdsMem := fun j hj => hmem' ▸ hinv.slotFdsMem j hj,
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
    rcases (P.prog_valid k hk).1 with
      ⟨hVhTgt0, hHwxPos, hHwxMax, _, _, _, _, hSurfSz2, hGenV, hOpV, hProcV, hTpropV,
       _, _, _, _, _, _, _, _, _, _, _, _, s0, s1, hs0, hs1, hDirs⟩
    have hOut1 : vh.info.surfaces.toList.foldl (fun n sf => if sf.direction == .output then n + 1 else n) 0 = 1 := by
      have hlen : vh.info.surfaces.toList.length = 2 := by rw [Array.length_toList]; exact hSurfSz2
      have hSurfList : vh.info.surfaces.toList = [s0, s1] := by
        match hl : vh.info.surfaces.toList with
        | [a, b] =>
          have ha : vh.info.surfaces[0]? = some a := by rw [Array.getElem?_eq_getElem (by dsimp only [vh]; omega), ← Array.getElem_toList]; simp [hl]
          have hb : vh.info.surfaces[1]? = some b := by rw [Array.getElem?_eq_getElem (by dsimp only [vh]; omega), ← Array.getElem_toList]; simp [hl]
          rw [hs0] at ha; rw [hs1] at hb; cases ha; cases hb; rfl
        | [] | [_] | _ :: _ :: _ :: _ => simp [hl] at hlen
      rw [hSurfList]; rcases hDirs with ⟨_, hd0, hd1, _⟩ | ⟨_, hd0, hd1, _⟩ <;> simp [hd0, hd1] <;> decide
    rcases sealHwxWithTarget_parts (chain.stageHwxSealed k hkH) with ⟨hValHwx, ⟨fps, hVerFps⟩, hValSecs⟩
    refine onnxLoadSlot_core (elfBytes := srv.elfBytes) (pcPop := 27) (k := k) (numSlots := P.L.numSlots)
      (slotTableOff := P.L.slotTableOff) (devPathOff := P.L.devPathOff)
      (offExit := 0x8c#64) (offErrOpen := 0x370#64) (offErrIoctl := 0x314#64) (offBack := 0xffffffffffffff74#64)
      (slotFdsBase := spBssAddr P.L P.L.slotFdsBssOff) (loadArgsAddr := spBssAddr P.L P.L.loadArgsBssOff)
      (lay := lay) (vh := vh) hk (by omega) (by unfold pcAt; decide) hinv.running hpc
      (fun m' hf => let hc := hinv.memOk.codeLoaded.of_keepsFrozen hf.1; ⟨spOpenAneFetches hc, spPopulateFetches hc, spIoctlLoadFetches hc⟩)
      hinv.x19 hinv.x20 hinv.x21 hinv.x23 hinv.x24 hinv.x26
      (by simpa [rodataAddr] using spCfg_read64_at hinv.memOk 0 (SEG0_VADDR + P.L.devPathOff))
      (spRodata_readCString_devPath hinv.memOk) hinv.deviceFaultNone hinv.stdioClosed0
      (by rcases hinv.fd3 with ⟨d3, h, _⟩; exact ⟨d3, h⟩) hinv.aneOpen hinv.fdsFree
      (fun j hj => by rw [spBssAddr_add]; exact hinv.slotFdsMem j hj) hinv.slotsNoneOut
      (by rw [spBssAddr_add]; exact hinv.memOk.canWrite_bss (by omega))
      (spBss_userRangeOk P.L (by unfold H16_LOAD_EXT_ARGS_SIZE; omega))
      (hinv.memOk.canRead_bss (by unfold H16_LOAD_EXT_ARGS_SIZE; omega))
      (hinv.memOk.canWrite_bss (by unfold H16_LOAD_EXT_ARGS_SIZE; omega))
      (fun j hj b hb c hc => by
        rw [spBssAddr_add, spBssAddr_add, spBssAddr_add]
        exact bv64_ofNat_ne (by omega) (by omega) (by omega))
      (fun m' hf off bs h => let t := sp_seg0_bytesAt_mem (spMemOk_of_frame hinv.memOk hf) h; ⟨t.1, t.2.1⟩)
      (fun off len hfit => spRodata_userRangeOk P.L (by rw [← hSeg0Len]; exact hfit))
      (P.L.slotTable_at k hkS) hBlobs
      (by have h := hBlobs.2.2.2.2.2.1.1; rw [hSeg0Len, baBytes_length] at h; dsimp only [vh] at h ⊢; omega)
      hHwxPos hHwxMax hGenV hOpV hProcV hTpropV (fun _ hv => Nat.lt_of_le_of_lt hv.2.1 maxSectionSize_lt_2_32)
      hValHwx hVerFps hValSecs
      (hVhTgt0.trans hTarget)
      (by
        rw [hinv.loadsTotalEq]
        cases ht : target with
        | h16 =>
          have h1 := P.h16_single_prog (hTarget.trans ht)
          have hk0 : k = 0 := by omega
          rw [hk0]; rfl
        | h17 => rfl)
      (by dsimp only [vh]; omega) (by dsimp only [vh]; unfold ANE_MAX_SURFACES; omega) hOut1
      (fun sB hB_run hB_pc hfB hB_x23 hNextZ => by
        have hB_mem := spMemOk_of_frame hinv.memOk hfB
        refine sp_movReg 24 .x0 .x23 (spBssAddr P.L P.L.loadArgsBssOff) hB_run hB_pc hB_mem.codeLoaded hB_x23 ?_
        refine sp_movz 25 .x1 248#16 0 248#64 hB_run rfl hB_mem.codeLoaded ?_
        refine sp_bl 26 257 0x39c#64 hB_run rfl hB_mem.codeLoaded ?_
        apply srv_with_state; intro sPreZ hsPreZ
        have hPreZ_mem : sPreZ.cpu.mem = sB.cpu.mem := by rw [hsPreZ]; rfl
        refine sp_memzero8_spec 31 (dst := spBssAddr P.L P.L.loadArgsBssOff) (retPc := pcAt 27) (by omega)
          (by rw [hsPreZ]; exact hB_run) (by rw [hsPreZ]; rfl) (hPreZ_mem ▸ hB_mem.codeLoaded)
          (by rw [hsPreZ]; simp [readReg64_writeReg64_gpr]) (by rw [hsPreZ]; simp [readReg64_writeReg64_gpr])
          (by rw [hsPreZ]; simp [readReg64_writeReg64_gpr]) (by rw [hPreZ_mem]; exact hB_mem.canWrite_bss (by omega)) ?_
        intro sZ hZ_run hZ_pc hfZ hZ_zero hZ_out hZ_os hZ_dev hZ_reg
        exact hNextZ sZ hZ_run hZ_pc (hPreZ_mem ▸ hfZ) (by rw [hZ_os, hsPreZ]; rfl) (by rw [hZ_dev, hsPreZ])
          (fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hZ_reg, hsPreZ, readReg64_writeReg64_gpr])
          hZ_zero (fun a ha => (hZ_out a ha).trans (by rw [hPreZ_mem]))) ?_
    intro sEnd fps hEnd_run hEnd_pc hfAll _ ⟨hTr, hPos, hSc, hSq⟩ hFds0 hAneO hFdsF hSlotFds
      hVerFps hSlK hSlPrev hSlOut ⟨hDm, hFn, hShm, hWt, hFlt, hLt⟩ hEnd_x21 hEnd_x26 hEnd_reg
    exact ih (loaded := k + 1) (by omega) hEnd_pc {
      running := hEnd_run, memOk := spMemOk_of_frame hinv.memOk hfAll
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
      slotFdsMem := fun j hj => by rw [← spBssAddr_add]; exact hSlotFds j hj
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

end Vane.Proofs.Elf.SpatialServerLoad
