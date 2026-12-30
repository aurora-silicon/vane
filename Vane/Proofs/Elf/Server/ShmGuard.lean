module

import all Vane.Proofs.Elf.Server.Loader
import Vane.Proofs.Elf.ServerStepComb
public import Vane.Proofs.Elf.Server.Inv
public import Vane.Proofs.Elf.Core.GuardBridge
import all Vane.Proofs.Elf.Core.GuardBridge
import Vane.Proofs.Elf.Core.VaneSep.Hoare

/-!
# `VaneServer` SHM↔BSS Bulk Copy & Two-Pass FP16 Guard Proofs (`Vane.Proofs.Elf.ServerShmGuard`)

Proves:
1. Alignment & geometry helpers (`srvTotalInputBytes_mod64`, `srvTotalOutputBytes_mod64`,
   `srvOutBase_bounds`, `srvShmLayout_fields`).
2. Shared 8-byte copy loop (`SrvCopy8Site`, `srv_copy8_loop_run`) parameterized over all four
   7-instruction 8-byte copy sites in `serverStartAsmItems`, refactored onto `Core.VaneSep`
   (`VaneSpec.natLoop` + `holds_write64_frame` / `holds_write64_rawUninit_frame` + `ipm`):
   - `shm_in_copy_loop` (`pcAt 141 → 148`)
   - `step_copy_inner` (`pcAt 158 → 165`)
   - `out_copy_inner` (`pcAt 192 → 199`)
   - `shm_out_copy_loop` (`pcAt 212 → 219`)
3. `shm_in_copy_run` (`pcAt 138 → 148`), focusing `.bss` and `SHM_SLOT` via `ipm` `ptsTo_slice` /
   `ptsTo_slice_ro` to preserve `ServerExecInv`, `SrvPackedGapsZero`, and `SHM_SLOT` automatically.
4. `shm_out_copy_run` (`pcAt 202 → 219`), focusing active ping-pong `SHM_SLOT` via `ipm` `ptsTo_slice`
   to prove `.bss` preservation and `otherShmSlotsUnchanged` (ping-pong slot isolation) by framing.
5. Two-pass FP16 input-domain guard (`check_nan_loop_run` at `113`, `check_nenorm_loop_run` at `128`,
   and `srv_fp16_guard_run` at `107`), reusing `Vane.Proofs.Elf.GuardBridge`.
-/

namespace Vane.Proofs.Elf.ServerShmGuard

open AsmCore
open Arm64
open Vane.Backend.Partition
open Vane.UnifiedChain
open Vane.Elf
open Vane.Elf.AArch64
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Decode
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Loader
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.GuardBridge
open Vane.Proofs.Elf.ServerDecode
open Vane.Proofs.Elf.ServerLayout
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.Core.VaneSep

public section

-- ============================================================================
-- 1. Alignment, Geometry, and Memory Helpers
-- ============================================================================

theorem srvTotalInputBytes_mod64 {chain buf srv} (P : CompiledServerPlan chain buf srv) :
    P.L.totalInputBytes % 64 = 0 := by
  rw [P.totalInputBytes_eq]
  have hall : ∀ (k : Nat), k ≤ P.inLayout.length → ((P.inLayout.take k).map Prod.snd).sum % 64 = 0 := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k' ih =>
      intro hk
      rw [List.take_succ_eq_append_getElem (by omega), List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton]
      have hk' : k' < P.vc.part.inputs.size := P.inLayout_len ▸ (by omega)
      have h64 := (P.inLayout_spec k' hk').2.2.1
      have hprev := ih (by omega)
      omega
  simpa using hall P.inLayout.length (Nat.le_refl _)

private theorem gatherOutputsMatched_mod64 {stages : Array CompiledStage} {stageOutBss : List (Nat × Nat)}
    {dstBase acc : Nat} {outs : List ChainOutputRef} {cps : List ElfCopyOp} {tot : Nat}
    (hm : GatherOutputsMatched stages stageOutBss dstBase acc outs cps tot)
    (hacc : acc % 64 = 0) : tot % 64 = 0 := by
  induction outs generalizing acc cps with
  | nil => cases cps with | nil => rw [← hm]; exact hacc | cons _ _ => exact False.elim hm
  | cons o rest ih =>
    cases cps with
    | nil => exact False.elim hm
    | cons cp restCps => rcases hm with ⟨_, _, _, _, _, h64, _, _, hrec⟩; exact ih hrec (by omega)

theorem srvTotalOutputBytes_mod64 {chain buf srv} (P : CompiledServerPlan chain buf srv) :
    P.L.totalOutputBytes % 64 = 0 := by
  cases P.out_plan with
  | single _ _ _ _ _ _ _ _ hSzMod _ _ hTot _ => rw [hTot]; exact hSzMod
  | gather _ _ hMatch => exact gatherOutputsMatched_mod64 hMatch (show (0 : Nat) % 64 = 0 by decide)

theorem srvOutBase_bounds {chain buf srv} (P : CompiledServerPlan chain buf srv) :
    P.L.outBaseBssOff + P.L.totalOutputBytes ≤ P.L.seg1MemSz := by
  have hB := srvBss_bounds P
  cases P.out_plan with
  | single o _ _ hs hb ho _ _ _ hFit hBase hTot _ =>
    have hi : o.stageIdx < P.L.numSlots := P.stages_size ▸ hs
    have hst := (srvStageBounds_mono P).1 o.stageIdx hi
    rw [hBase, hTot]
    have hsp : (P.stageOutBss[o.stageIdx]'hb) = (P.stageOutBss[o.stageIdx]'(P.stageOutBss_len ▸ hi)) := rfl
    rw [hsp] at hFit ⊢; omega
  | gather _ hBss _ => omega

theorem srvShmLayout_fields {chain buf srv} (P : CompiledServerPlan chain buf srv) :
    P.L.shmLayout.numSlots = 2 ∧ P.L.shmLayout.inOffset = 0 ∧
    P.L.shmLayout.inBytes = P.L.totalInputBytes ∧ P.L.shmLayout.outBytes = P.L.totalOutputBytes := by
  rw [P.shmLayout_mk]; unfold mkShmSlotLayout SERVER_NUM_SHM_SLOTS; exact ⟨rfl, rfl, rfl, rfl⟩

private theorem canRead_add_split {m : Arm64.Memory} {a : BitVec 64} {n1 n2 : Nat}
    (h : m.canRead a (n1 + n2) = true) :
    m.canRead a n1 = true ∧ m.canRead (a + BitVec.ofNat 64 n1) n2 = true :=
  vaneSep_canRead_split_add h

theorem shm_bss_addr_ne {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {m : Arm64.Memory} {shmBase : BitVec 64}
    (hshm : ShmMappedOk P m shmBase P.L.shmLayout.totalSize)
    {shmOff bssOff : Nat} (hso : shmOff < P.L.shmLayout.totalSize) (hbo : bssOff < P.L.seg1MemSz) :
    shmBase + BitVec.ofNat 64 shmOff ≠ srvBssAddr P.L bssOff := by
  have hLim := hshm.vaLimit; have hMax := P.L.userEnd_le
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  intro heq
  have ht := congrArg BitVec.toNat heq
  unfold srvBssAddr at ht
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at ht
  rcases hshm.disjBss with h1 | h2 <;> omega

-- ============================================================================
-- 2. Shared 8-Byte Copy Loop (`SrvCopy8Site`, `srv_copy8_loop_run`)
-- ============================================================================

/-- Instruction-site witness for the shared 7-instruction 8-byte copy loop (`base .. base + 6`,
    exiting to `base + 7`): `cbz x13, +7; ldr x14, [x12]; str x14, [x11]; add x11, 8; add x12, 8; sub x13, 8; b -6`. -/
structure SrvCopy8Site where
  base : Nat
  h6 : base + 6 < 278
  h0 : asmInstrToArm64 (serverStartInstrAt base) = .cbz .W64 false .x13 0x1c#64
  h1 : asmInstrToArm64 (serverStartInstrAt (base + 1)) = .ldr .W64 .W64 false .x14 (.Offset .x12 0#64)
  h2 : asmInstrToArm64 (serverStartInstrAt (base + 2)) = .str .W64 .x14 (.Offset .x11 0#64)
  h3 : asmInstrToArm64 (serverStartInstrAt (base + 3)) = .addSubImm .W64 .ADD .x11 .x11 8#12 false
  h4 : asmInstrToArm64 (serverStartInstrAt (base + 4)) = .addSubImm .W64 .ADD .x12 .x12 8#12 false
  h5 : asmInstrToArm64 (serverStartInstrAt (base + 5)) = .addSubImm .W64 .SUB .x13 .x13 8#12 false
  h6i : asmInstrToArm64 (serverStartInstrAt (base + 6)) = .b 0xffffffffffffffe8#64

def srvCopy8Site_shmIn : SrvCopy8Site :=
  { base := 141, h6 := by decide, h0 := rfl, h1 := rfl, h2 := rfl, h3 := rfl, h4 := rfl, h5 := rfl, h6i := rfl }

def srvCopy8Site_stepCopy : SrvCopy8Site :=
  { base := 158, h6 := by decide, h0 := rfl, h1 := rfl, h2 := rfl, h3 := rfl, h4 := rfl, h5 := rfl, h6i := rfl }

def srvCopy8Site_outCopy : SrvCopy8Site :=
  { base := 192, h6 := by decide, h0 := rfl, h1 := rfl, h2 := rfl, h3 := rfl, h4 := rfl, h5 := rfl, h6i := rfl }

def srvCopy8Site_shmOut : SrvCopy8Site :=
  { base := 212, h6 := by decide, h0 := rfl, h1 := rfl, h2 := rfl, h3 := rfl, h4 := rfl, h5 := rfl, h6i := rfl }

private theorem pcAt_copy8_back (b : Nat) :
    pcAt (b + 6) + 0xffffffffffffffe8#64 = pcAt b := by
  have h1 : pcAt (b + 6) = pcAt b + 24#64 := by
    unfold pcAt; rw [bv64_add_ofNat]; congr 1
  rw [h1, BitVec.add_assoc, show (24#64 : BitVec 64) + 0xffffffffffffffe8#64 = 0#64 by decide, BitVec.add_zero]

private theorem bv64_mul8_succ_ne_zero {q' : Nat} (hq : 8 * (q' + 1) < 2 ^ 64) :
    BitVec.ofNat 64 (8 * (q' + 1)) ≠ 0#64 := by
  intro heq
  have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq] at ht
  simp at ht

private theorem srv_copy8_step_part1 {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    (site : SrvCopy8Site) (q' : Nat)
    {s : VaneState} {tr : List VaneEffect} {dst src : BitVec 64}
    (hqlt : 8 * (q' + 1) < 2 ^ 64)
    (hrun : s.cpu.status = .Running)
    (hmemOk : ServerMemOk P ctx s.cpu.mem)
    (hpc : s.cpu.pc = pcAt site.base)
    (hx11 : s.cpu.readReg64 Reg.x11 = dst)
    (hx12 : s.cpu.readReg64 Reg.x12 = src)
    (hx13 : s.cpu.readReg64 Reg.x13 = BitVec.ofNat 64 (8 * (q' + 1)))
    (hr8 : s.cpu.mem.canRead src 8 = true)
    (hw8 : s.cpu.mem.canWrite dst 8 = true)
    (hnext : ∀ sM,
      sM.cpu.status = .Running →
      sM.cpu.pc = pcAt (site.base + 3) →
      sM.cpu.mem = s.cpu.mem.write64 dst (s.cpu.mem.read64 src) →
      sM.cpu.os = s.cpu.os →
      sM.dev = s.dev →
      (∀ r : BitVec 5, r ≠ 14#5 → sM.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done sM tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hSite6 := site.h6
  refine ss_cbz_false site.base .x13 0x1c#64 hrun hpc hmemOk
    (by rw [hx13]; exact bv64_mul8_succ_ne_zero hqlt) ?_ (hidx := by omega) (heq := site.h0)
  refine ss_ldr64 (site.base + 1) .x14 .x12 0#64 src (s.cpu.mem.read64 src)
    hrun rfl hmemOk (by rw [setPC_readReg64, hx12, BitVec.add_zero]) hr8 rfl ?_ (hidx := by omega) (heq := site.h1)
  refine ss_str64 (site.base + 2) .x14 .x11 0#64 dst (s.cpu.mem.read64 src)
    hrun rfl hmemOk (by simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (11#5 == 31#5) = false by decide,
      show (11#5 == 14#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hx11]; exact BitVec.add_zero _)
    (by simp [readReg64_writeReg64_gpr]) hw8 ?_ (hidx := by omega) (heq := site.h2)
  apply srv_with_state; intro sM hsM
  exact hnext sM (by rw [hsM]; exact hrun) (by rw [hsM]; rfl) (by rw [hsM]; rfl)
    (by rw [hsM]; rfl) (by rw [hsM]) fun r h14 => by
      rw [hsM]; by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h14]

private theorem srv_copy8_step {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {shmBase : BitVec 64}
    (site : SrvCopy8Site) (q' : Nat)
    {s : VaneState} {tr : List VaneEffect} {dst src : BitVec 64}
    (hqlt : 8 * (q' + 1) < 2 ^ 64)
    (hrun : s.cpu.status = .Running)
    (hmemOk : ServerMemOk P ctx s.cpu.mem)
    (hshm : ShmMappedOk P s.cpu.mem shmBase P.L.shmLayout.totalSize)
    (hpc : s.cpu.pc = pcAt site.base)
    (hx11 : s.cpu.readReg64 Reg.x11 = dst)
    (hx12 : s.cpu.readReg64 Reg.x12 = src)
    (hx13 : s.cpu.readReg64 Reg.x13 = BitVec.ofNat 64 (8 * (q' + 1)))
    (hr8 : s.cpu.mem.canRead src 8 = true)
    (hw8 : s.cpu.mem.canWrite dst 8 = true)
    (hnext : ∀ s1,
      s1.cpu.status = .Running →
      ServerMemOk P ctx s1.cpu.mem →
      ShmMappedOk P s1.cpu.mem shmBase P.L.shmLayout.totalSize →
      s1.cpu.pc = pcAt site.base →
      s1.cpu.mem = s.cpu.mem.write64 dst (s.cpu.mem.read64 src) →
      s1.cpu.os = s.cpu.os →
      s1.dev = s.dev →
      s1.cpu.readReg64 Reg.x11 = dst + 8#64 →
      s1.cpu.readReg64 Reg.x12 = src + 8#64 →
      s1.cpu.readReg64 Reg.x13 = BitVec.ofNat 64 (8 * q') →
      (∀ r : BitVec 5, r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s1 tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hSite6 := site.h6
  have hmem1 : ServerMemOk P ctx (s.cpu.mem.write64 dst (s.cpu.mem.read64 src)) :=
    hmemOk.write64 _ hw8
  refine srv_copy8_step_part1 site q' hqlt hrun hmemOk hpc hx11 hx12 hx13 hr8 hw8 ?_
  intro sM hM_run hM_pc hM_memEq hM_os hM_dev hM_reg
  have hM_mem : ServerMemOk P ctx sM.cpu.mem := by rw [hM_memEq]; exact hmem1
  refine ss_addImm (site.base + 3) .x11 .x11 8#12 false (dst + 8#64)
    hM_run hM_pc hM_mem (by rw [hM_reg 11#5 (by decide), hx11]; rfl) ?_
    (hidx := by omega) (heq := site.h3)
  refine ss_addImm (site.base + 4) .x12 .x12 8#12 false (src + 8#64)
    hM_run rfl hM_mem (by simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (12#5 == 31#5) = false by decide,
      show (12#5 == 11#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hM_reg 12#5 (by decide), hx12]; rfl) ?_
    (hidx := by omega) (heq := site.h4)
  refine ss_subImm (site.base + 5) .x13 .x13 8#12 false (BitVec.ofNat 64 (8 * q'))
    hM_run rfl hM_mem (by
      simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (13#5 == 12#5) = false by decide,
        show (13#5 == 11#5) = false by decide, Bool.false_eq_true, ↓reduceIte,
        hM_reg 13#5 (by decide), hx13]
      change BitVec.ofNat 64 (8 * (q' + 1)) - BitVec.ofNat 64 8 = BitVec.ofNat 64 (8 * q')
      rw [bv64_sub_ofNat (by omega) (by omega)]; congr 1) ?_
    (hidx := by omega) (heq := site.h5)
  refine ss_b (site.base + 6) site.base 0xffffffffffffffe8#64 hM_run rfl hM_mem ?_
    (hidx := by omega) (heq := site.h6i) (hdst := pcAt_copy8_back site.base)
  apply srv_with_state; intro s1 hs1
  have h1_memEq : s1.cpu.mem = s.cpu.mem.write64 dst (s.cpu.mem.read64 src) := by rw [hs1]; exact hM_memEq
  have h1_reg : ∀ r : BitVec 5, r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h11 h12 h13 h14 => by
    rw [hs1]; by_cases h31 : r = 31#5; · subst h31; rfl
    · simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
        beq_false_of_ne h11, beq_false_of_ne h12, beq_false_of_ne h13, Bool.false_eq_true, ↓reduceIte]
      exact hM_reg r h14
  exact hnext s1 (by rw [hs1]; exact hM_run) (by rw [h1_memEq]; exact hmem1)
    (by rw [h1_memEq]; exact hshm.write64 _) (by rw [hs1]; rfl) h1_memEq
    (by rw [hs1]; exact hM_os) (by rw [hs1]; exact hM_dev)
    (by rw [hs1]; simp [readReg64_writeReg64_gpr])
    (by rw [hs1]; simp [readReg64_writeReg64_gpr])
    (by rw [hs1]; simp [readReg64_writeReg64_gpr])
    h1_reg

private theorem serverExecInv_of_copy8 {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {s s' : VaneState} {loaded : Nat} {shmBase : BitVec 64}
    (hinv : ServerExecInv P ctx s loaded shmBase)
    (hrun' : s'.cpu.status = .Running)
    (hmemOk' : ServerMemOk P ctx s'.cpu.mem)
    (hshm' : ShmMappedOk P s'.cpu.mem shmBase P.L.shmLayout.totalSize)
    (hos' : s'.cpu.os = s.cpu.os)
    (hdev' : s'.dev = s.dev)
    (hreg' : ∀ r : BitVec 5, r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
      s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hfds' : ∀ j < loaded,
      s'.cpu.mem.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) = BitVec.ofNat 64 (4 + j)) :
    ServerExecInv P ctx s' loaded shmBase := {
  running := hrun'
  memOk := hmemOk'
  shmMapped := hshm'
  shmState := by rw [hdev']; exact hinv.shmState
  loadedLe := hinv.loadedLe
  x19_eq := (hreg' 19#5 (by decide) (by decide) (by decide) (by decide)).trans hinv.x19_eq
  x20_eq := (hreg' 20#5 (by decide) (by decide) (by decide) (by decide)).trans hinv.x20_eq
  x21_eq := (hreg' 21#5 (by decide) (by decide) (by decide) (by decide)).trans hinv.x21_eq
  x23_eq := (hreg' 23#5 (by decide) (by decide) (by decide) (by decide)).trans hinv.x23_eq
  x24_eq := (hreg' 24#5 (by decide) (by decide) (by decide) (by decide)).trans hinv.x24_eq
  x25_eq := (hreg' 25#5 (by decide) (by decide) (by decide) (by decide)).trans hinv.x25_eq
  x28_eq := (hreg' 28#5 (by decide) (by decide) (by decide) (by decide)).trans hinv.x28_eq
  stdioClosed0 := by rw [hos']; exact hinv.stdioClosed0
  stdinQueueNil := by rw [hos']; exact hinv.stdinQueueNil
  fd0 := by rw [hos']; exact hinv.fd0
  fd1 := by rw [hos']; exact hinv.fd1
  fd3 := by rw [hos']; exact hinv.fd3
  aneOpen := by rw [hos']; exact hinv.aneOpen
  fdsFree := by rw [hos']; exact hinv.fdsFree
  slotFdsMem := hfds'
  aneSlots := by rw [hdev']; exact hinv.aneSlots
  dmabufsNone := by rw [hdev']; exact hinv.dmabufsNone
  fencesNone := by rw [hdev']; exact hinv.fencesNone
  weightsNone := by rw [hdev']; exact hinv.weightsNone
  deviceFaultNone := by rw [hdev']; exact hinv.deviceFaultNone
  loadsTotalEq := by rw [hdev']; exact hinv.loadsTotalEq
}

end

private abbrev SrvCopy8Pre {chain buf srv} (P : CompiledServerPlan chain buf srv)
    (ctx : ServerLoadedCtx P) (shmBase : BitVec 64) (site : SrvCopy8Site)
    (k : Nat) (dst src : BitVec 64) (s : VaneState) : Prop :=
  s.cpu.status = .Running ∧ ServerMemOk P ctx s.cpu.mem ∧
  ShmMappedOk P s.cpu.mem shmBase P.L.shmLayout.totalSize ∧
  s.cpu.pc = pcAt site.base ∧
  s.cpu.readReg64 Reg.x11 = dst ∧ s.cpu.readReg64 Reg.x12 = src ∧
  s.cpu.readReg64 Reg.x13 = BitVec.ofNat 64 (8 * k)

private abbrev SrvCopy8Post {chain buf srv} (P : CompiledServerPlan chain buf srv)
    (ctx : ServerLoadedCtx P) (shmBase : BitVec 64) (site : SrvCopy8Site)
    (s s' : VaneState) : Prop :=
  s'.cpu.status = .Running ∧ ServerMemOk P ctx s'.cpu.mem ∧
  ShmMappedOk P s'.cpu.mem shmBase P.L.shmLayout.totalSize ∧
  s'.cpu.pc = pcAt (site.base + 7) ∧ s'.cpu.os = s.cpu.os ∧ s'.dev = s.dev ∧
  ∀ r : BitVec 5, r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
    s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)

private abbrev SrvCopy8StepPost {chain buf srv} (P : CompiledServerPlan chain buf srv)
    (ctx : ServerLoadedCtx P) (shmBase : BitVec 64) (site : SrvCopy8Site)
    (k : Nat) (dst src : BitVec 64) (s s1 : VaneState) : Prop :=
  SrvCopy8Pre P ctx shmBase site k (dst + 8#64) (src + 8#64) s1 ∧
  s1.cpu.os = s.cpu.os ∧ s1.dev = s.dev ∧
  ∀ r : BitVec 5, r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
    s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)

private theorem srv_copy8_base {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {shmBase : BitVec 64} (site : SrvCopy8Site)
    (done : VaneState → List VaneEffect → Prop) (s : VaneState) (tr : List VaneEffect)
    (dst src : BitVec 64) (hpre : SrvCopy8Pre P ctx shmBase site 0 dst src s)
    (hcont : ∀ s', SrvCopy8Post P ctx shmBase site s s' → s'.cpu.mem = s.cpu.mem → s'.dev = s.dev →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hSite6 := site.h6
  rcases hpre with ⟨hrun, hmemOk, hshm, hpc, _, _, hx13⟩
  have hpcT : pcAt site.base + 0x1c#64 = pcAt (site.base + 7) := by
    unfold pcAt; apply BitVec.eq_of_toNat_eq; simp; omega
  refine ss_cbz_true site.base (site.base + 7) .x13 0x1c#64 hrun hpc hmemOk
    (by simpa using hx13) ?_ (hidx := by omega) (heq := site.h0) (hdst := hpcT)
  exact hcont _ ⟨hrun, hmemOk, hshm, rfl, rfl, rfl, fun _ _ _ _ _ => rfl⟩ rfl rfl

private theorem srv_copy8_iter {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {shmBase : BitVec 64} (site : SrvCopy8Site)
    (done : VaneState → List VaneEffect → Prop) (s : VaneState) (tr : List VaneEffect)
    (k : Nat) (dst src : BitVec 64) (hqLt : 8 * (k + 1) < 2 ^ 64)
    (hpre : SrvCopy8Pre P ctx shmBase site (k + 1) dst src s)
    (hcr8 : s.cpu.mem.canRead src 8 = true) (hcw8 : s.cpu.mem.canWrite dst 8 = true)
    (hcont : ∀ s1, SrvCopy8StepPost P ctx shmBase site k dst src s s1 →
      s1.cpu.mem = s.cpu.mem.write64 dst (s.cpu.mem.read64 src) → s1.dev = s.dev →
      VaneServerStepReachesTrace target done s1 tr) :
    VaneServerStepReachesTrace target done s tr := by
  rcases hpre with ⟨hrun, hmemOk, hshm, hpc, hx11, hx12, hx13⟩
  refine srv_copy8_step site k hqLt hrun hmemOk hshm hpc hx11 hx12 hx13 hcr8 hcw8 ?_
  intro s1 h1_run h1_mem h1_shm h1_pc h1_memEq h1_os h1_dev h1_x11 h1_x12 h1_x13 h1_reg
  exact hcont s1 ⟨⟨h1_run, h1_mem, h1_shm, h1_pc, h1_x11, h1_x12, h1_x13⟩, h1_os, h1_dev, h1_reg⟩
    h1_memEq h1_dev

private theorem srv_copy8_post_trans {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {shmBase : BitVec 64} {site : SrvCopy8Site}
    {k : Nat} {dst src : BitVec 64} {s s1 s2 : VaneState}
    (hsp : SrvCopy8StepPost P ctx shmBase site k dst src s s1)
    (hp : SrvCopy8Post P ctx shmBase site s1 s2) :
    SrvCopy8Post P ctx shmBase site s s2 :=
  ⟨hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1.trans hsp.2.1, hp.2.2.2.2.2.1.trans hsp.2.2.1,
   fun r h11 h12 h13 h14 => (hp.2.2.2.2.2.2 r h11 h12 h13 h14).trans (hsp.2.2.2 r h11 h12 h13 h14)⟩

public section

/-- Universal symbolic execution of any 8-byte copy loop site (`shm_in`, `step_copy_inner`,
    `out_copy_inner`, `shm_out`) over `q` 8-byte words (`8 * q` bytes). -/
theorem srv_copy8_loop_run {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {loaded : Nat} {shmBase : BitVec 64}
    (site : SrvCopy8Site) (q : Nat)
    {s : VaneState} {tr : List VaneEffect} {dst src : BitVec 64}
    (hqlt : 8 * q < 2 ^ 64)
    (hinv : ServerExecInv P ctx s loaded shmBase)
    (hpc : s.cpu.pc = pcAt site.base)
    (hx11 : s.cpu.readReg64 Reg.x11 = dst)
    (hx12 : s.cpu.readReg64 Reg.x12 = src)
    (hx13 : s.cpu.readReg64 Reg.x13 = BitVec.ofNat 64 (8 * q))
    (hread : s.cpu.mem.canRead src (8 * q) = true)
    (hwrite : s.cpu.mem.canWrite dst (8 * q) = true)
    (hdisj : ∀ i < 8 * q, ∀ j < 8 * q, dst + BitVec.ofNat 64 i ≠ src + BitVec.ofNat 64 j)
    (hdisjFds : ∀ k < 8 * q, ∀ i < loaded, ∀ b < 8,
      dst + BitVec.ofNat 64 k ≠ srvBssAddr P.L (P.L.slotFdsBssOff + 8 * i) + BitVec.ofNat 64 b)
    (hcont : ∀ s',
      ServerExecInv P ctx s' loaded shmBase →
      s'.cpu.pc = pcAt (site.base + 7) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      (∀ k < 8 * q, s'.cpu.mem.read8 (dst + BitVec.ofNat 64 k) = s.cpu.mem.read8 (src + BitVec.ofNat 64 k)) →
      (∀ a, (∀ k < 8 * q, a ≠ dst + BitVec.ofNat 64 k) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  refine vaneSep_copy8_raw_loop
    (SrvCopy8Pre P ctx shmBase site) (SrvCopy8Post P ctx shmBase site) (SrvCopy8StepPost P ctx shmBase site)
    (srv_copy8_base site) (srv_copy8_iter site)
    (fun _ _ _ _ _ _ hsp => hsp.1) (fun _ _ _ _ _ _ _ hsp hp => srv_copy8_post_trans hsp hp)
    hqlt ⟨hinv.running, hinv.memOk, hinv.shmMapped, hpc, hx11, hx12, hx13⟩ hwrite hread hdisj
    fun s' ⟨hrun', hmemOk', hshm', hpc', hos', hdev', hreg'⟩ _ hcopied hother => ?_
  have hfds' : ∀ j < loaded,
      s'.cpu.mem.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) = BitVec.ofNat 64 (4 + j) :=
    fun j hj => by
      rw [← hinv.slotFdsMem j hj]
      apply read64_eq_of_read8; intro b hb
      exact hother _ fun k hk => (hdisjFds k hk j hj b hb).symm
  exact hcont s' (serverExecInv_of_copy8 hinv hrun' hmemOk' hshm' hos' hdev' hreg' hfds')
    hpc' hos' hdev' hreg' hcopied hother

-- ============================================================================
-- 3. `shm_in_copy` (`pcAt 138 → 148`) & `shm_out_copy` (`pcAt 202 → 219`)
-- ============================================================================

/-- `checks_done` (`pcAt 138`) → `shm_in_copy_done` (`pcAt 148`): copies `totalInputBytes` from
    `x15 = shmBase + shmSlotIdx * slotStride` into `.bss` `[inBase, inBase + totalInputBytes)`,
    focusing `.bss` and `SHM_SLOT` via `Core.VaneSep`'s `ipm` `ptsTo_slice` / `ptsTo_slice_ro`
    combinator so all outside `.bss` bytes, `slotFdsMem`, `SHM_SLOT`, and `s.dev` frame automatically. -/
theorem shm_in_copy_run {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {loaded : Nat} {shmBase : BitVec 64}
    {s : VaneState} {tr : List VaneEffect} {shmSlotIdx : Nat}
    (hslot : shmSlotIdx < 2)
    (hinv : ServerExecInv P ctx s loaded shmBase)
    (hgap : SrvPackedGapsZero P s.cpu.mem)
    (hpc : s.cpu.pc = pcAt 138)
    (hx15 : s.cpu.readReg64 Reg.x15 = shmBase + BitVec.ofNat 64 (shmSlotIdx * P.L.shmLayout.slotStride))
    (hcont : ∀ s',
      ServerExecInv P ctx s' loaded shmBase →
      SrvPackedGapsZero P s'.cpu.mem →
      s'.cpu.pc = pcAt 148 →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      s'.cpu.mem.readBytes (srvBssAddr P.L P.L.inBaseBssOff) P.L.totalInputBytes =
        s.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (shmSlotIdx * P.L.shmLayout.slotStride)) P.L.totalInputBytes →
      (∀ off < P.L.seg1MemSz, (off < P.L.inBaseBssOff ∨ P.L.inBaseBssOff + P.L.totalInputBytes ≤ off) →
        s'.cpu.mem.read8 (srvBssAddr P.L off) = s.cpu.mem.read8 (srvBssAddr P.L off)) →
      shmUnchanged s s' →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hMod64 := srvTotalInputBytes_mod64 P
  have hShmF := srvShmLayout_fields P
  have hWf := P.L.shmLayout_wf
  have hInFit : shmSlotIdx * P.L.shmLayout.slotStride + P.L.totalInputBytes ≤ P.L.shmLayout.totalSize := by
    have hInLe := hWf.2.2.2.2.1; have hTotGe := hWf.2.2.2.2.2.2.1
    have h1 : shmSlotIdx * P.L.shmLayout.slotStride + P.L.shmLayout.slotStride ≤ P.L.shmLayout.numSlots * P.L.shmLayout.slotStride := by
      have : shmSlotIdx + 1 ≤ P.L.shmLayout.numSlots := by omega
      calc shmSlotIdx * P.L.shmLayout.slotStride + P.L.shmLayout.slotStride
          = (shmSlotIdx + 1) * P.L.shmLayout.slotStride := by rw [Nat.add_mul, Nat.one_mul]
        _ ≤ P.L.shmLayout.numSlots * P.L.shmLayout.slotStride := Nat.mul_le_mul_right _ this
    omega
  have hcfg5 := srvCfg_read64_at hinv.memOk 5 (P.L.seg1Vaddr + P.L.inBaseBssOff)
  have hcfg6 := srvCfg_read64_at hinv.memOk 6 P.L.totalInputBytes
  refine ss_ldr64 138 .x11 .x19 0x28#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 5)) (srvBssAddr P.L P.L.inBaseBssOff)
    hinv.running hpc hinv.memOk (by rw [hinv.x19_eq]; unfold CFG_VADDR; decide)
    hcfg5.2 hcfg5.1 ?_
  refine ss_movReg 139 .x12 .x15 (shmBase + BitVec.ofNat 64 (shmSlotIdx * P.L.shmLayout.slotStride))
    hinv.running rfl hinv.memOk (by simp [readReg64_writeReg64_gpr, hx15]) ?_
  refine ss_ldr64 140 .x13 .x19 0x30#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 6)) (BitVec.ofNat 64 P.L.totalInputBytes)
    hinv.running rfl hinv.memOk
    (by simp [readReg64_writeReg64_gpr, hinv.x19_eq]; unfold CFG_VADDR; decide)
    hcfg6.2 hcfg6.1 ?_
  apply srv_with_state; intro sPre hsPre
  have hPre_inv : ServerExecInv P ctx sPre loaded shmBase :=
    serverExecInv_of_unchanged hinv (by rw [hsPre]; exact hinv.running) (by rw [hsPre]; rfl) (by rw [hsPre]; rfl)
      (by rw [hsPre]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsPre, readReg64_writeReg64_gpr])
  have hPre_mem : sPre.cpu.mem = s.cpu.mem := by rw [hsPre]; rfl
  have hPre_os : sPre.cpu.os = s.cpu.os := by rw [hsPre]; rfl
  have hPre_dev : sPre.dev = s.dev := by rw [hsPre]
  let q := P.L.totalInputBytes / 8
  have hqEq : 8 * q = P.L.totalInputBytes := by omega
  let bssBase : BitVec 64 := srvBssAddr P.L 0
  have hBssAdd : ∀ off : Nat, bssBase + BitVec.ofNat 64 off = srvBssAddr P.L off := fun off => by
    unfold bssBase; rw [srvBssAddr_add, Nat.zero_add]
  have hbssToNat : bssBase.toNat = P.L.seg1Vaddr := by
    unfold bssBase srvBssAddr; rw [Nat.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hLim := hinv.shmMapped.vaLimit; have hDisj := hinv.shmMapped.disjBss
  refine vaneSep_copy8_twoBuf_slice
    (SrvCopy8Pre P ctx shmBase srvCopy8Site_shmIn) (SrvCopy8Post P ctx shmBase srvCopy8Site_shmIn)
    (SrvCopy8StepPost P ctx shmBase srvCopy8Site_shmIn)
    (srv_copy8_base srvCopy8Site_shmIn) (srv_copy8_iter srvCopy8Site_shmIn)
    (fun _ _ _ _ _ _ hsp => hsp.1) (fun _ _ _ _ _ _ _ hsp hp => srv_copy8_post_trans hsp hp)
    (base1 := bssBase) (base2 := shmBase) (n1 := P.L.seg1MemSz) (n2 := P.L.shmLayout.totalSize)
    (dstOff := P.L.inBaseBssOff) (srcOff := shmSlotIdx * P.L.shmLayout.slotStride) (q := q)
    (by omega) hLim
    (by rw [hPre_mem]; simpa [bssBase, srvBssAddr] using hinv.memOk.canRead_bss (off := 0) (len := P.L.seg1MemSz) (by omega))
    (by rw [hPre_mem]; simpa [bssBase, srvBssAddr] using hinv.memOk.canWrite_bss (off := 0) (len := P.L.seg1MemSz) (by omega))
    (by rw [hPre_mem]; have h1 := hinv.shmMapped.canRead_shm (off := 0) (len := P.L.shmLayout.totalSize) (by omega); rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1)
    (by rw [hPre_mem]; have h1 := hinv.shmMapped.canWrite_shm (off := 0) (len := P.L.shmLayout.totalSize) (by omega); rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1)
    (by rcases hDisj with h1 | h2 <;> omega) (by omega) (by omega)
    ⟨hPre_inv.running, hPre_inv.memOk, hPre_inv.shmMapped, by rw [hsPre]; rfl,
     by rw [hsPre, hBssAdd]; simp [readReg64_writeReg64_gpr],
     by rw [hsPre]; simp [readReg64_writeReg64_gpr],
     by rw [hsPre, hqEq]; simp [readReg64_writeReg64_gpr]⟩
    fun s' ⟨hrun', hmemOk', hshm', hpc', hos', hdev', hreg'⟩ _ hInEq hBssOut hShmSame => ?_
  rw [hBssAdd, hqEq, hPre_mem] at hInEq
  have hBssOut' : ∀ off < P.L.seg1MemSz,
      (off < P.L.inBaseBssOff ∨ P.L.inBaseBssOff + P.L.totalInputBytes ≤ off) →
      s'.cpu.mem.read8 (srvBssAddr P.L off) = s.cpu.mem.read8 (srvBssAddr P.L off) := fun off hoff hout => by
    have h1 := hBssOut off hoff (by omega); rwa [hBssAdd off, hPre_mem] at h1
  have hLoadedLe : loaded ≤ P.L.numSlots := hinv.loadedLe
  have hfds' : ∀ j < loaded,
      s'.cpu.mem.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) = BitVec.ofNat 64 (4 + j) :=
    fun j hj => by
      rw [← hinv.slotFdsMem j hj]; apply read64_eq_of_read8; intro b hb
      rw [srvBssAddr_add]; exact hBssOut' (P.L.slotFdsBssOff + 8 * j + b) (by omega) (Or.inl (by omega))
  have hinv' : ServerExecInv P ctx s' loaded shmBase :=
    serverExecInv_of_copy8 hPre_inv hrun' hmemOk' hshm' hos' hdev' hreg' hfds'
  have hgap' : SrvPackedGapsZero P s'.cpu.mem :=
    srvPackedGapsZero_writeBelowInEnd P hgap fun off hlo hhi => hBssOut' off hhi (Or.inr hlo)
  have hShmUnch : shmUnchanged s s' := by
    apply shmUnchanged_of_readBytes hinv hinv'; intro k hk
    have h1 := hShmSame k hk; rwa [hPre_mem] at h1
  exact hcont s' hinv' hgap' hpc' (hos'.trans hPre_os) (hdev'.trans hPre_dev) hInEq hBssOut' hShmUnch

/-- `out_copy_done` (`pcAt 202`) → `shm_out_copy_done` (`pcAt 219`): reads `shmSlotIdx < 2` from
    `reqBuf[16..20]`, copies `totalOutputBytes` from `.bss` `outBase` into
    `shmBase + shmSlotIdx * slotStride + outOffset`, and proves `.bss` preservation, `ServerExecInv`,
    and `otherShmSlotsUnchanged` (disjoint ping-pong `SHM_SLOT` ownership) directly via `ipm` framing. -/
theorem shm_out_copy_run {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {loaded : Nat} {shmBase : BitVec 64}
    {s : VaneState} {tr : List VaneEffect} {shmSlotIdx : Nat}
    (hslot : shmSlotIdx < 2)
    (hinv : ServerExecInv P ctx s loaded shmBase)
    (hpc : s.cpu.pc = pcAt 202)
    (hslotMem : s.cpu.mem.read32 (srvBssAddr P.L (P.L.reqBufBssOff + 16)) = BitVec.ofNat 32 shmSlotIdx)
    (hcont : ∀ s',
      ServerExecInv P ctx s' loaded shmBase →
      s'.cpu.pc = pcAt 219 →
      s'.cpu.readReg64 Reg.x15 = srvBssAddr P.L P.L.reqBufBssOff →
      s'.cpu.readReg64 Reg.x9 = BitVec.ofNat 64 shmSlotIdx →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ off < P.L.seg1MemSz, s'.cpu.mem.read8 (srvBssAddr P.L off) = s.cpu.mem.read8 (srvBssAddr P.L off)) →
      readShmSlice s' P.L.shmLayout shmSlotIdx P.L.shmLayout.outOffset P.L.totalOutputBytes =
        some (s.cpu.mem.readBytes (srvBssAddr P.L P.L.outBaseBssOff) P.L.totalOutputBytes) →
      otherShmSlotsUnchanged s s' P.L.shmLayout shmSlotIdx →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hOutB := srvOutBase_bounds P; have hMod64 := srvTotalOutputBytes_mod64 P
  have hShmF := srvShmLayout_fields P; have hWf := P.L.shmLayout_wf
  have hTwoSlotsFit : 2 * P.L.shmLayout.slotStride ≤ P.L.shmLayout.totalSize := by
    have hTotGe := hWf.2.2.2.2.2.2.1; rw [hShmF.1] at hTotGe; omega
  have hOutLe : P.L.shmLayout.outOffset + P.L.totalOutputBytes ≤ P.L.shmLayout.slotStride := by
    have := hWf.2.2.2.2.2.1; omega
  have hcfg15 := srvCfg_read64_at hinv.memOk 15 (P.L.seg1Vaddr + P.L.reqBufBssOff)
  have hcfg16 := srvCfg_read64_at hinv.memOk 16 P.L.shmLayout.slotStride
  have hcfg17 := srvCfg_read64_at hinv.memOk 17 P.L.shmLayout.outOffset
  have hcfg7 := srvCfg_read64_at hinv.memOk 7 (P.L.seg1Vaddr + P.L.outBaseBssOff)
  have hcfg8 := srvCfg_read64_at hinv.memOk 8 P.L.totalOutputBytes
  have hSlotZE : (BitVec.ofNat 32 shmSlotIdx).zeroExtend 64 = BitVec.ofNat 64 shmSlotIdx := by
    apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat 32 shmSlotIdx).setWidth 64).toNat = (BitVec.ofNat 64 shmSlotIdx).toNat
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show shmSlotIdx < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show shmSlotIdx < 2 ^ 64 by omega)]
  refine ss_ldr64 202 .x15 .x19 0x78#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 15)) (srvBssAddr P.L P.L.reqBufBssOff)
    hinv.running hpc hinv.memOk (by rw [hinv.x19_eq]; unfold CFG_VADDR; decide)
    hcfg15.2 hcfg15.1 ?_
  refine ss_ldr32 203 .x9 .x15 0x10#64 (srvBssAddr P.L (P.L.reqBufBssOff + 16)) (BitVec.ofNat 32 shmSlotIdx)
    hinv.running rfl hinv.memOk (by simp [readReg64_writeReg64_gpr]; exact srvBssAddr_add P.L P.L.reqBufBssOff 16)
    (hinv.memOk.canRead_bss (by omega)) hslotMem ?_
  refine ss_movReg 204 .x11 .x28 shmBase hinv.running rfl hinv.memOk
    (by simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, readReg64_writeReg64_gpr, hinv.x28_eq]) ?_
  have hFrom208 : ∀ s208 : VaneState,
      ServerExecInv P ctx s208 loaded shmBase →
      s208.cpu.pc = pcAt 208 →
      s208.cpu.mem = s.cpu.mem →
      s208.cpu.os = s.cpu.os →
      s208.dev = s.dev →
      s208.cpu.readReg64 Reg.x15 = srvBssAddr P.L P.L.reqBufBssOff →
      s208.cpu.readReg64 Reg.x9 = BitVec.ofNat 64 shmSlotIdx →
      s208.cpu.readReg64 Reg.x11 = shmBase + BitVec.ofNat 64 (shmSlotIdx * P.L.shmLayout.slotStride) →
      VaneServerStepReachesTrace target done s208 tr := by
    intro s208 hinv208 hpc208 hmem208 hos208 hdev208 hx15_208 hx9_208 hx11_208
    refine ss_ldr64 208 .x10 .x19 0x88#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 17)) (BitVec.ofNat 64 P.L.shmLayout.outOffset)
      hinv208.running hpc208 hinv208.memOk (by rw [hinv208.x19_eq]; unfold CFG_VADDR; decide)
      (by rw [hmem208]; exact hcfg17.2) (by rw [hmem208]; exact hcfg17.1) ?_
    refine ss_addRegLsl 209 .x11 .x11 .x10 0 (shmBase + BitVec.ofNat 64 (shmSlotIdx * P.L.shmLayout.slotStride + P.L.shmLayout.outOffset))
      hinv208.running rfl hinv208.memOk
      (by simp [-BitVec.shiftLeft_zero, readReg64_writeReg64_gpr, hx11_208]; rw [BitVec.shiftLeft_zero, bv64_add_add_ofNat]) ?_
    refine ss_ldr64 210 .x12 .x19 0x38#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 7)) (srvBssAddr P.L P.L.outBaseBssOff)
      hinv208.running rfl hinv208.memOk
      (by simp [readReg64_writeReg64_gpr, hinv208.x19_eq]; unfold CFG_VADDR; decide)
      (by simpa [hmem208] using hcfg7.2) (by simpa [hmem208, srvBssAddr] using hcfg7.1) ?_
    refine ss_ldr64 211 .x13 .x19 0x40#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 8)) (BitVec.ofNat 64 P.L.totalOutputBytes)
      hinv208.running rfl hinv208.memOk
      (by simp [readReg64_writeReg64_gpr, hinv208.x19_eq]; unfold CFG_VADDR; decide)
      (by simpa [hmem208] using hcfg8.2) (by simpa [hmem208] using hcfg8.1) ?_
    apply srv_with_state; intro sPre hsPre
    have hPre_inv : ServerExecInv P ctx sPre loaded shmBase :=
      serverExecInv_of_unchanged hinv208 (by rw [hsPre]; exact hinv208.running) (by rw [hsPre]; rfl) (by rw [hsPre]; rfl)
        (by rw [hsPre]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsPre, readReg64_writeReg64_gpr])
    have hPre_mem : sPre.cpu.mem = s.cpu.mem := by rw [hsPre]; exact hmem208
    have hPre_os : sPre.cpu.os = s.cpu.os := by rw [hsPre]; exact hos208
    have hPre_dev : sPre.dev = s.dev := by rw [hsPre]; exact hdev208
    let q := P.L.totalOutputBytes / 8
    have hqEq : 8 * q = P.L.totalOutputBytes := by omega
    let bssBase : BitVec 64 := srvBssAddr P.L 0
    have hBssAdd : ∀ off : Nat, bssBase + BitVec.ofNat 64 off = srvBssAddr P.L off := fun off => by
      unfold bssBase; rw [srvBssAddr_add, Nat.zero_add]
    have hbssToNat : bssBase.toNat = P.L.seg1Vaddr := by
      unfold bssBase srvBssAddr; rw [Nat.add_zero, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hLim := hinv.shmMapped.vaLimit; have hDisj := hinv.shmMapped.disjBss
    refine vaneSep_copy8_pingpong_out
      (SrvCopy8Pre P ctx shmBase srvCopy8Site_shmOut) (SrvCopy8Post P ctx shmBase srvCopy8Site_shmOut)
      (SrvCopy8StepPost P ctx shmBase srvCopy8Site_shmOut)
      (srv_copy8_base srvCopy8Site_shmOut) (srv_copy8_iter srvCopy8Site_shmOut)
      (fun _ _ _ _ _ _ hsp => hsp.1) (fun _ _ _ _ _ _ _ hsp hp => srv_copy8_post_trans hsp hp)
      (bssBase := bssBase) (shmBase := shmBase) (bssLen := P.L.seg1MemSz) (shmLen := P.L.shmLayout.totalSize)
      (slotStride := P.L.shmLayout.slotStride) (srcOff := P.L.outBaseBssOff) (outOff := P.L.shmLayout.outOffset)
      (slotIdx := shmSlotIdx) (q := q)
      (by omega) hLim
      (by rw [hPre_mem]; simpa [bssBase, srvBssAddr] using hinv.memOk.canRead_bss (off := 0) (len := P.L.seg1MemSz) (by omega))
      (by rw [hPre_mem]; simpa [bssBase, srvBssAddr] using hinv.memOk.canWrite_bss (off := 0) (len := P.L.seg1MemSz) (by omega))
      (by rw [hPre_mem]; have h1 := hinv.shmMapped.canRead_shm (off := 0) (len := P.L.shmLayout.totalSize) (by omega); rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1)
      (by rw [hPre_mem]; have h1 := hinv.shmMapped.canWrite_shm (off := 0) (len := P.L.shmLayout.totalSize) (by omega); rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1)
      (by rcases hDisj with h1 | h2 <;> omega) hslot hTwoSlotsFit (by omega) (by omega)
      ⟨hPre_inv.running, hPre_inv.memOk, hPre_inv.shmMapped, by rw [hsPre]; rfl,
       by rw [hsPre]; simp [readReg64_writeReg64_gpr],
       by rw [hsPre, hBssAdd]; simp [readReg64_writeReg64_gpr],
       by rw [hsPre, hqEq]; simp [readReg64_writeReg64_gpr]⟩
      fun s' ⟨hrun', hmemOk', hshm', hpc', hos', hdev', hreg'⟩ _ hBssSame hOutBytes hOtherBytes => ?_
    have hBssSame' : ∀ off < P.L.seg1MemSz, s'.cpu.mem.read8 (srvBssAddr P.L off) = s.cpu.mem.read8 (srvBssAddr P.L off) := fun off hoff => by
      have h1 := hBssSame off hoff; rwa [hBssAdd off, hPre_mem] at h1
    have hLoadedLe : loaded ≤ P.L.numSlots := hinv.loadedLe
    have hfds' : ∀ j < loaded,
        s'.cpu.mem.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) = BitVec.ofNat 64 (4 + j) :=
      fun j hj => by
        rw [← hinv.slotFdsMem j hj]; apply read64_eq_of_read8; intro b hb
        rw [srvBssAddr_add]; exact hBssSame' (P.L.slotFdsBssOff + 8 * j + b) (by omega)
    have hinv' : ServerExecInv P ctx s' loaded shmBase :=
      serverExecInv_of_copy8 hPre_inv hrun' hmemOk' hshm' hos' hdev' hreg' hfds'
    have hOutSlice : readShmSlice s' P.L.shmLayout shmSlotIdx P.L.shmLayout.outOffset P.L.totalOutputBytes =
        some (s.cpu.mem.readBytes (srvBssAddr P.L P.L.outBaseBssOff) P.L.totalOutputBytes) := by
      rw [readShmSlice_mapped hinv' (by omega) (by omega)]; congr 1
      rwa [hqEq, hBssAdd, hPre_mem] at hOutBytes
    have hOtherSlots : otherShmSlotsUnchanged s s' P.L.shmLayout shmSlotIdx := by
      intro j hj hne; have hjEq : j = 1 - shmSlotIdx := by omega
      rw [readShmSlice_mapped hinv' hj (by omega), readShmSlice_mapped hinv hj (by omega), Nat.add_zero, hjEq]
      congr 1; rwa [hPre_mem] at hOtherBytes
    exact hcont s' hinv' hpc'
      ((hreg' 15#5 (by decide) (by decide) (by decide) (by decide)).trans (by rw [hsPre]; simp [readReg64_writeReg64_gpr, hx15_208]))
      ((hreg' 9#5 (by decide) (by decide) (by decide) (by decide)).trans (by rw [hsPre]; simp [readReg64_writeReg64_gpr, hx9_208]))
      (hos'.trans hPre_os) (hdev'.trans hPre_dev) hBssSame' hOutSlice hOtherSlots
  have hslot01 : shmSlotIdx = 0 ∨ shmSlotIdx = 1 := by omega
  rcases hslot01 with rfl | rfl
  · refine ss_cbz_true 205 208 .x9 0xc#64 hinv.running rfl hinv.memOk
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (9#5 == 31#5) = false by decide, show (9#5 == 11#5) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hSlotZE]) ?_
    apply srv_with_state; intro s208 hs208
    exact hFrom208 s208 (serverExecInv_of_unchanged hinv (by rw [hs208]; exact hinv.running) (by rw [hs208]; rfl) (by rw [hs208]; rfl)
        (by rw [hs208]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, hs208, readReg64_writeReg64_gpr]))
      (by rw [hs208]; rfl) (by rw [hs208]; rfl) (by rw [hs208]; rfl) (by rw [hs208])
      (by rw [hs208]; simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, readReg64_writeReg64_gpr])
      (by rw [hs208]; simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (9#5 == 31#5) = false by decide, show (9#5 == 11#5) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hSlotZE])
      (by rw [hs208]; simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (11#5 == 31#5) = false by decide, beq_self_eq_true, ↓reduceIte, Nat.zero_mul]; exact (BitVec.add_zero shmBase).symm)
  · refine ss_cbz_false 205 .x9 0xc#64 hinv.running rfl hinv.memOk
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (9#5 == 31#5) = false by decide, show (9#5 == 11#5) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hSlotZE]; decide) ?_
    refine ss_ldr64 206 .x10 .x19 0x80#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 16)) (BitVec.ofNat 64 P.L.shmLayout.slotStride)
      hinv.running rfl hinv.memOk (by simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, readReg64_writeReg64_gpr, hinv.x19_eq]; unfold CFG_VADDR; decide) hcfg16.2 hcfg16.1 ?_
    refine ss_addRegLsl 207 .x11 .x11 .x10 0 (shmBase + BitVec.ofNat 64 P.L.shmLayout.slotStride)
      hinv.running rfl hinv.memOk (by simp [-BitVec.shiftLeft_zero, -BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, readReg64_writeReg64_gpr]; rw [BitVec.shiftLeft_zero]) ?_
    apply srv_with_state; intro s208 hs208
    exact hFrom208 s208 (serverExecInv_of_unchanged hinv (by rw [hs208]; exact hinv.running) (by rw [hs208]; rfl) (by rw [hs208]; rfl)
        (by rw [hs208]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, hs208, readReg64_writeReg64_gpr]))
      (by rw [hs208]; rfl) (by rw [hs208]; rfl) (by rw [hs208]; rfl) (by rw [hs208])
      (by rw [hs208]; simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, readReg64_writeReg64_gpr])
      (by rw [hs208]; simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (9#5 == 31#5) = false by decide, show (9#5 == 11#5) = false by decide, show (9#5 == 10#5) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hSlotZE])
      (by rw [hs208]; simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, readReg64_writeReg64_gpr])

-- ============================================================================
-- 4. Two-Pass FP16 Input-Domain Guard Loops (`pcAt 107 .. 138`)
-- ============================================================================

/-- Pass 1 halfword scan (`check_nan_loop`, `pcAt 113`): scans `rem = 2 * k` remaining bytes
    starting at `inPtr + 2 * i`. Branches to `pcAt 226` (`err_fp16_nan`) on any NaN; otherwise
    exits to `pcAt 121` (`check_nenorm_start`) leaving `mem`, `os`, `dev`, and `x15` untouched. -/
theorem check_nan_loop_run {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {loaded : Nat} {shmBase inPtr : BitVec 64} {frameBytes : List (BitVec 8)}
    (k : Nat)
    {s : VaneState} {tr : List VaneEffect} {i : Nat}
    (hsum : 2 * i + 2 * k = P.L.totalInputBytes)
    (hinv : ServerExecInv P ctx s loaded shmBase)
    (hpc : s.cpu.pc = pcAt 113)
    (hx15 : s.cpu.readReg64 Reg.x15 = inPtr)
    (hx9 : s.cpu.readReg64 Reg.x9 = inPtr + BitVec.ofNat 64 (2 * i))
    (hx10 : s.cpu.readReg64 Reg.x10 = BitVec.ofNat 64 (2 * k))
    (hx12 : s.cpu.readReg64 Reg.x12 = 0x7fff#64)
    (hx13 : s.cpu.readReg64 Reg.x13 = 0x7c00#64)
    (hread : s.cpu.mem.canRead inPtr P.L.totalInputBytes = true)
    (hfb : s.cpu.mem.readBytes inPtr P.L.totalInputBytes = frameBytes)
    (hcont : ∀ s',
      ServerExecInv P ctx s' loaded shmBase →
      s'.cpu.mem = s.cpu.mem →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      s'.cpu.readReg64 Reg.x15 = inPtr →
      ((s'.cpu.pc = pcAt 121 ∧ ∀ j, i ≤ j → 2 * j + 1 < frameBytes.length → isF16NaN (readHalfwordLE frameBytes j) = false) ∨
       (s'.cpu.pc = pcAt 226 ∧ ¬(∀ j, i ≤ j → 2 * j + 1 < frameBytes.length → isF16NaN (readHalfwordLE frameBytes j) = false))) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hLen : frameBytes.length = P.L.totalInputBytes := by rw [← hfb, readBytes_len]
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  induction k generalizing s i with
  | zero =>
    refine ss_cbz_true 113 121 .x10 0x20#64 hinv.running hpc hinv.memOk (by simpa using hx10) ?_
    exact hcont _ (serverExecInv_of_unchanged hinv hinv.running rfl rfl rfl (fun _ _ => rfl))
      rfl rfl rfl hx15 (Or.inl ⟨rfl, fun j hj1 hj2 => by omega⟩)
  | succ k' ih =>
    have hnz : s.cpu.readReg64 Reg.x10 ≠ 0#64 := by
      rw [hx10]; exact bss_addr_ne_of_disjoint (a := 2 * (k' + 1)) (b := 0) (by omega) (by omega) (by decide)
    have hsplit : P.L.totalInputBytes = 2 * i + (2 + 2 * k') := by omega
    have hr2 : s.cpu.mem.canRead (inPtr + BitVec.ofNat 64 (2 * i)) 2 = true :=
      (canRead_add_split (canRead_add_split (hsplit ▸ hread)).2).1
    let u : BitVec 16 := s.cpu.mem.read16 (inPtr + BitVec.ofNat 64 (2 * i))
    have hHwEq : UInt16.ofBitVec u = readHalfwordLE frameBytes i := read16_of_readBytes_bv hfb (by omega)
    have hHiIff : (u.zeroExtend 64 &&& 0x7fff#64).toNat > 0x7c00 ↔ isF16NaN (readHalfwordLE frameBytes i) = true := by
      rw [← hHwEq]; exact bv64_nan_check_iff u
    refine ss_cbz_false 113 .x10 0x20#64 hinv.running hpc hinv.memOk hnz ?_
    refine ss_ldrh 114 .x0 .x9 0#64 (inPtr + BitVec.ofNat 64 (2 * i)) u hinv.running rfl hinv.memOk
      (by rw [setPC_readReg64, hx9, BitVec.add_zero]) hr2 rfl ?_
    refine ss_andReg 115 .x0 .x0 .x12 (u.zeroExtend 64 &&& 0x7fff#64) hinv.running rfl hinv.memOk
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (0#5 == 31#5) = false by decide,
            show (12#5 == 31#5) = false by decide, show (12#5 == 0#5) = false by decide,
            Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hx12]) ?_
    refine ss_cmpReg 116 .x0 .x13 hinv.running rfl hinv.memOk ?_
    by_cases hBad : (u.zeroExtend 64 &&& 0x7fff#64).toNat > 0x7c00
    · have hCondTrue : ConditionHolds .HI (AddWithCarry64 (u.zeroExtend 64 &&& 0x7fff#64) (~~~0x7c00#64) true).2 = true := by
        rw [(condHolds_after_cmp64 _ _).2.2.2.2.1, decide_eq_true_iff]; exact hBad
      refine ss_bCond_true 117 226 .HI 0x1b4#64 hinv.running rfl hinv.memOk (by
        simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr, show (0#5 == 31#5) = false by decide, show (13#5 == 31#5) = false by decide, show (13#5 == 0#5) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hx13]; exact hCondTrue) ?_
      apply srv_with_state; intro sE hsE
      refine hcont sE (serverExecInv_of_unchanged hinv (by rw [hsE]; exact hinv.running) (by rw [hsE]; rfl) (by rw [hsE]; rfl)
        (by rw [hsE]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, hsE, readReg64_writeReg64_gpr]))
        (by rw [hsE]; rfl) (by rw [hsE]; rfl) (by rw [hsE]) (by rw [hsE]; simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, readReg64_writeReg64_gpr, hx15])
        (Or.inr ⟨by rw [hsE]; rfl, fun hall => by
          have := hall i (Nat.le_refl _) (by omega); have htrue := hHiIff.mp hBad; rw [this] at htrue; cases htrue⟩)
    · have hCondFalse : ConditionHolds .HI (AddWithCarry64 (u.zeroExtend 64 &&& 0x7fff#64) (~~~0x7c00#64) true).2 = false := by
        rw [(condHolds_after_cmp64 _ _).2.2.2.2.1, decide_eq_false_iff_not]; exact hBad
      have hOkI : isF16NaN (readHalfwordLE frameBytes i) = false := by
        cases hc : isF16NaN (readHalfwordLE frameBytes i) with
        | false => rfl | true => exact False.elim (hBad (hHiIff.mpr hc))
      refine ss_bCond_false 117 .HI 0x1b4#64 hinv.running rfl hinv.memOk (by
        simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr, show (0#5 == 31#5) = false by decide, show (13#5 == 31#5) = false by decide, show (13#5 == 0#5) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hx13]; exact hCondFalse) ?_
      refine ss_addImm 118 .x9 .x9 2#12 false (inPtr + BitVec.ofNat 64 (2 * (i + 1))) hinv.running rfl hinv.memOk
        (by simp only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr, show (9#5 == 31#5) = false by decide, show (9#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hx9]; change inPtr + BitVec.ofNat 64 (2 * i) + BitVec.ofNat 64 2 = _; rw [bv64_add_add_ofNat, show 2 * i + 2 = 2 * (i + 1) by omega]) ?_
      refine ss_subImm 119 .x10 .x10 2#12 false (BitVec.ofNat 64 (2 * k')) hinv.running rfl hinv.memOk
        (by simp only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr, show (10#5 == 31#5) = false by decide, show (10#5 == 9#5) = false by decide, show (10#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hx10]; change BitVec.ofNat 64 (2 * (k' + 1)) - BitVec.ofNat 64 2 = _; rw [bv64_sub_ofNat (by omega) (by omega), show 2 * (k' + 1) - 2 = 2 * k' by omega]) ?_
      refine ss_b 120 113 0xffffffffffffffe4#64 hinv.running rfl hinv.memOk ?_
      apply srv_with_state; intro s1 hs1
      refine ih (s := s1) (i := i + 1) (by omega)
        (serverExecInv_of_unchanged hinv (by rw [hs1]; exact hinv.running) (by rw [hs1]; rfl) (by rw [hs1]; rfl)
          (by rw [hs1]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, hs1, readReg64_writeReg64_gpr]))
        (by rw [hs1]; rfl) (by rw [hs1]; simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, readReg64_writeReg64_gpr, hx15])
        (by rw [hs1]; simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, readReg64_writeReg64_gpr]) (by rw [hs1]; simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, readReg64_writeReg64_gpr])
        (by rw [hs1]; simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, readReg64_writeReg64_gpr, hx12]) (by rw [hs1]; simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, readReg64_writeReg64_gpr, hx13])
        (by rw [hs1]; exact hread) (by rw [hs1]; exact hfb) ?_
      intro s' hinv' hmem' hos' hdev' hx15' hres'
      rcases hres' with ⟨hpc', hall'⟩ | ⟨hpc', hnot'⟩
      · exact hcont s' hinv' (hmem'.trans (by rw [hs1]; rfl)) (hos'.trans (by rw [hs1]; rfl)) (hdev'.trans (by rw [hs1])) hx15'
          (Or.inl ⟨hpc', fun j hj1 hj2 => if hjeq : j = i then hjeq ▸ hOkI else hall' j (by omega) hj2⟩)
      · exact hcont s' hinv' (hmem'.trans (by rw [hs1]; rfl)) (hos'.trans (by rw [hs1]; rfl)) (hdev'.trans (by rw [hs1])) hx15'
          (Or.inr ⟨hpc', fun hall => hnot' fun j hj1 hj2 => hall j (by omega) hj2⟩)

/-- Pass 2 halfword scan (`check_nenorm_loop`, `pcAt 128`): scans `rem = 2 * k` remaining bytes
    starting at `inPtr + 2 * i`. Branches to `pcAt 228` (`err_fp16_nenorm`) on `-0.0` or NaN;
    otherwise exits to `pcAt 138` (`checks_done`) leaving `mem`, `os`, `dev`, and `x15` untouched. -/
theorem check_nenorm_loop_run {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {loaded : Nat} {shmBase inPtr : BitVec 64} {frameBytes : List (BitVec 8)}
    (k : Nat)
    {s : VaneState} {tr : List VaneEffect} {i : Nat}
    (hsum : 2 * i + 2 * k = P.L.totalInputBytes)
    (hinv : ServerExecInv P ctx s loaded shmBase)
    (hpc : s.cpu.pc = pcAt 128)
    (hx15 : s.cpu.readReg64 Reg.x15 = inPtr)
    (hx9 : s.cpu.readReg64 Reg.x9 = inPtr + BitVec.ofNat 64 (2 * i))
    (hx10 : s.cpu.readReg64 Reg.x10 = BitVec.ofNat 64 (2 * k))
    (hx12 : s.cpu.readReg64 Reg.x12 = 0x7fff#64)
    (hx13 : s.cpu.readReg64 Reg.x13 = 0x7c00#64)
    (hx14 : s.cpu.readReg64 Reg.x14 = 0x8000#64)
    (hread : s.cpu.mem.canRead inPtr P.L.totalInputBytes = true)
    (hfb : s.cpu.mem.readBytes inPtr P.L.totalInputBytes = frameBytes)
    (hcont : ∀ s',
      ServerExecInv P ctx s' loaded shmBase →
      s'.cpu.mem = s.cpu.mem →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      s'.cpu.readReg64 Reg.x15 = inPtr →
      ((s'.cpu.pc = pcAt 138 ∧ ∀ j, i ≤ j → 2 * j + 1 < frameBytes.length → neNorm (readHalfwordLE frameBytes j) = readHalfwordLE frameBytes j) ∨
       (s'.cpu.pc = pcAt 228 ∧ ¬(∀ j, i ≤ j → 2 * j + 1 < frameBytes.length → neNorm (readHalfwordLE frameBytes j) = readHalfwordLE frameBytes j))) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hLen : frameBytes.length = P.L.totalInputBytes := by rw [← hfb, readBytes_len]
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  induction k generalizing s i with
  | zero =>
    refine ss_cbz_true 128 138 .x10 0x28#64 hinv.running hpc hinv.memOk (by simpa using hx10) ?_
    exact hcont _ (serverExecInv_of_unchanged hinv hinv.running rfl rfl rfl (fun _ _ => rfl))
      rfl rfl rfl hx15 (Or.inl ⟨rfl, fun j hj1 hj2 => by omega⟩)
  | succ k' ih =>
    have hnz : s.cpu.readReg64 Reg.x10 ≠ 0#64 := by
      rw [hx10]; exact bss_addr_ne_of_disjoint (a := 2 * (k' + 1)) (b := 0) (by omega) (by omega) (by decide)
    have hsplit : P.L.totalInputBytes = 2 * i + (2 + 2 * k') := by omega
    have hr2 : s.cpu.mem.canRead (inPtr + BitVec.ofNat 64 (2 * i)) 2 = true :=
      (canRead_add_split (canRead_add_split (hsplit ▸ hread)).2).1
    let u : BitVec 16 := s.cpu.mem.read16 (inPtr + BitVec.ofNat 64 (2 * i))
    have hHwEq : UInt16.ofBitVec u = readHalfwordLE frameBytes i := read16_of_readBytes_bv hfb (by omega)
    have hBadIff : (u.zeroExtend 64 = 0x8000#64 ∨ (u.zeroExtend 64 &&& 0x7fff#64).toNat > 0x7c00) ↔
        neNorm (readHalfwordLE frameBytes i) ≠ readHalfwordLE frameBytes i := by
      rw [← hHwEq]; exact bv64_nenorm_check_iff u
    refine ss_cbz_false 128 .x10 0x28#64 hinv.running hpc hinv.memOk hnz ?_
    refine ss_ldrh 129 .x0 .x9 0#64 (inPtr + BitVec.ofNat 64 (2 * i)) u hinv.running rfl hinv.memOk
      (by rw [setPC_readReg64, hx9, BitVec.add_zero]) hr2 rfl ?_
    refine ss_cmpReg 130 .x0 .x14 hinv.running rfl hinv.memOk ?_
    by_cases hNeg0 : u.zeroExtend 64 = 0x8000#64
    · have hEqT : ConditionHolds .EQ (AddWithCarry64 (u.zeroExtend 64) (~~~0x8000#64) true).2 = true := by
        rw [(condHolds_after_cmp64 _ _).1, hNeg0]; rfl
      refine ss_bCond_true 131 228 .EQ 0x184#64 hinv.running rfl hinv.memOk (by
        simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr, show (0#5 == 31#5) = false by decide, show (14#5 == 31#5) = false by decide, show (14#5 == 0#5) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hx14]; exact hEqT) ?_
      apply srv_with_state; intro sE hsE
      refine hcont sE (serverExecInv_of_unchanged hinv (by rw [hsE]; exact hinv.running) (by rw [hsE]; rfl) (by rw [hsE]; rfl)
        (by rw [hsE]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, hsE, readReg64_writeReg64_gpr]))
        (by rw [hsE]; rfl) (by rw [hsE]; rfl) (by rw [hsE]) (by rw [hsE]; simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, readReg64_writeReg64_gpr, hx15])
        (Or.inr ⟨by rw [hsE]; rfl, fun hall => hBadIff.mp (Or.inl hNeg0) (hall i (Nat.le_refl _) (by omega))⟩)
    · have hEqF : ConditionHolds .EQ (AddWithCarry64 (u.zeroExtend 64) (~~~0x8000#64) true).2 = false := by
        rw [(condHolds_after_cmp64 _ _).1]; exact beq_false_of_ne hNeg0
      refine ss_bCond_false 131 .EQ 0x184#64 hinv.running rfl hinv.memOk (by
        simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr, show (0#5 == 31#5) = false by decide, show (14#5 == 31#5) = false by decide, show (14#5 == 0#5) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hx14]; exact hEqF) ?_
      refine ss_andReg 132 .x0 .x0 .x12 (u.zeroExtend 64 &&& 0x7fff#64) hinv.running rfl hinv.memOk
        (by simp only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr, show (0#5 == 31#5) = false by decide,
              show (12#5 == 31#5) = false by decide, show (12#5 == 0#5) = false by decide,
              Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hx12]) ?_
      refine ss_cmpReg 133 .x0 .x13 hinv.running rfl hinv.memOk ?_
      by_cases hBad : (u.zeroExtend 64 &&& 0x7fff#64).toNat > 0x7c00
      · have hCondTrue : ConditionHolds .HI (AddWithCarry64 (u.zeroExtend 64 &&& 0x7fff#64) (~~~0x7c00#64) true).2 = true := by
          rw [(condHolds_after_cmp64 _ _).2.2.2.2.1, decide_eq_true_iff]; exact hBad
        refine ss_bCond_true 134 228 .HI 0x178#64 hinv.running rfl hinv.memOk (by
          simp only [setPC_pstate, setPState_pstate, setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr, show (0#5 == 31#5) = false by decide, show (13#5 == 31#5) = false by decide, show (13#5 == 0#5) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hx13]; exact hCondTrue) ?_
        apply srv_with_state; intro sE hsE
        refine hcont sE (serverExecInv_of_unchanged hinv (by rw [hsE]; exact hinv.running) (by rw [hsE]; rfl) (by rw [hsE]; rfl)
          (by rw [hsE]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, hsE, readReg64_writeReg64_gpr]))
          (by rw [hsE]; rfl) (by rw [hsE]; rfl) (by rw [hsE]) (by rw [hsE]; simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, readReg64_writeReg64_gpr, hx15])
          (Or.inr ⟨by rw [hsE]; rfl, fun hall => hBadIff.mp (Or.inr hBad) (hall i (Nat.le_refl _) (by omega))⟩)
      · have hCondFalse : ConditionHolds .HI (AddWithCarry64 (u.zeroExtend 64 &&& 0x7fff#64) (~~~0x7c00#64) true).2 = false := by
          rw [(condHolds_after_cmp64 _ _).2.2.2.2.1, decide_eq_false_iff_not]; exact hBad
        have hOkI : neNorm (readHalfwordLE frameBytes i) = readHalfwordLE frameBytes i :=
          Decidable.byContradiction fun hne => (hBadIff.mpr hne).elim hNeg0 hBad
        refine ss_bCond_false 134 .HI 0x178#64 hinv.running rfl hinv.memOk (by
          simp only [setPC_pstate, setPState_pstate, setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr, show (0#5 == 31#5) = false by decide, show (13#5 == 31#5) = false by decide, show (13#5 == 0#5) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hx13]; exact hCondFalse) ?_
        refine ss_addImm 135 .x9 .x9 2#12 false (inPtr + BitVec.ofNat 64 (2 * (i + 1))) hinv.running rfl hinv.memOk
          (by simp only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr, show (9#5 == 31#5) = false by decide, show (9#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hx9]; change inPtr + BitVec.ofNat 64 (2 * i) + BitVec.ofNat 64 2 = _; rw [bv64_add_add_ofNat, show 2 * i + 2 = 2 * (i + 1) by omega]) ?_
        refine ss_subImm 136 .x10 .x10 2#12 false (BitVec.ofNat 64 (2 * k')) hinv.running rfl hinv.memOk
          (by simp only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr, show (10#5 == 31#5) = false by decide, show (10#5 == 9#5) = false by decide, show (10#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hx10]; change BitVec.ofNat 64 (2 * (k' + 1)) - BitVec.ofNat 64 2 = _; rw [bv64_sub_ofNat (by omega) (by omega), show 2 * (k' + 1) - 2 = 2 * k' by omega]) ?_
        refine ss_b 137 128 0xffffffffffffffdc#64 hinv.running rfl hinv.memOk ?_
        apply srv_with_state; intro s1 hs1
        refine ih (s := s1) (i := i + 1) (by omega)
          (serverExecInv_of_unchanged hinv (by rw [hs1]; exact hinv.running) (by rw [hs1]; rfl) (by rw [hs1]; rfl)
            (by rw [hs1]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, hs1, readReg64_writeReg64_gpr]))
          (by rw [hs1]; rfl) (by rw [hs1]; simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, readReg64_writeReg64_gpr, hx15])
          (by rw [hs1]; simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, readReg64_writeReg64_gpr]) (by rw [hs1]; simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, readReg64_writeReg64_gpr])
          (by rw [hs1]; simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, readReg64_writeReg64_gpr, hx12]) (by rw [hs1]; simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, readReg64_writeReg64_gpr, hx13])
          (by rw [hs1]; simp [-BitVec.truncate_eq_setWidth, -BitVec.zeroExtend_eq_setWidth, readReg64_writeReg64_gpr, hx14]) (by rw [hs1]; exact hread) (by rw [hs1]; exact hfb) ?_
        intro s' hinv' hmem' hos' hdev' hx15' hres'
        rcases hres' with ⟨hpc', hall'⟩ | ⟨hpc', hnot'⟩
        · exact hcont s' hinv' (hmem'.trans (by rw [hs1]; rfl)) (hos'.trans (by rw [hs1]; rfl)) (hdev'.trans (by rw [hs1])) hx15'
            (Or.inl ⟨hpc', fun j hj1 hj2 => if hjeq : j = i then hjeq ▸ hOkI else hall' j (by omega) hj2⟩)
        · exact hcont s' hinv' (hmem'.trans (by rw [hs1]; rfl)) (hos'.trans (by rw [hs1]; rfl)) (hdev'.trans (by rw [hs1])) hx15'
            (Or.inr ⟨hpc', fun hall => hnot' fun j hj1 hj2 => hall j (by omega) hj2⟩)

/-- Complete two-pass FP16 input-domain guard (`in_ptr_ready`, `pcAt 107`) on `inPtr` holding
    `surfacesToBytes frame`:
    - Pass 1 (`reqNonNaN`) detects any NaN first → `pcAt 226` (`err_fp16_nan`).
    - Pass 2 (`reqNeNorm`) detects any `-0.0` (or NaN when `reqNonNaN = false`) → `pcAt 228` (`err_fp16_nenorm`).
    - Both passes clean → `pcAt 138` (`checks_done`) with `FramePreconditionsOk P.L.reqNonNaN P.L.reqNeNorm frame`. -/
theorem srv_fp16_guard_run {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {loaded : Nat} {shmBase inPtr : BitVec 64}
    {s : VaneState} {tr : List VaneEffect} {frame : Array (Surface UInt16)}
    (hinv : ServerExecInv P ctx s loaded shmBase)
    (hpc : s.cpu.pc = pcAt 107)
    (hx15 : s.cpu.readReg64 Reg.x15 = inPtr)
    (hread : s.cpu.mem.canRead inPtr P.L.totalInputBytes = true)
    (hfb : s.cpu.mem.readBytes inPtr P.L.totalInputBytes = surfacesToBytes frame)
    (hcont : ∀ s',
      ServerExecInv P ctx s' loaded shmBase →
      s'.cpu.mem = s.cpu.mem →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      s'.cpu.readReg64 Reg.x15 = inPtr →
      ((s'.cpu.pc = pcAt 226 ∧ P.L.reqNonNaN = true ∧ ¬ InputsNonNaN frame) ∨
       (s'.cpu.pc = pcAt 228 ∧ (P.L.reqNonNaN = false ∨ InputsNonNaN frame) ∧ P.L.reqNeNorm = true ∧ ¬ InputsNeNorm frame) ∨
       (s'.cpu.pc = pcAt 138 ∧ FramePreconditionsOk P.L.reqNonNaN P.L.reqNeNorm frame)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hMod64 := srvTotalInputBytes_mod64 P
  have hcfg6 := srvCfg_read64_at hinv.memOk 6 P.L.totalInputBytes
  have hcfg11 := srvCfg_read64_at hinv.memOk 11 (if P.L.reqNonNaN then 1 else 0)
  have hcfg14 := srvCfg_read64_at hinv.memOk 14 (if P.L.reqNeNorm then 1 else 0)
  have hPass2 : ∀ s121 : VaneState,
      ServerExecInv P ctx s121 loaded shmBase → s121.cpu.pc = pcAt 121 →
      s121.cpu.mem = s.cpu.mem → s121.cpu.os = s.cpu.os → s121.dev = s.dev →
      s121.cpu.readReg64 Reg.x15 = inPtr → (P.L.reqNonNaN = false ∨ InputsNonNaN frame) →
      VaneServerStepReachesTrace target done s121 tr := by
    intro s121 hinv121 hpc121 hmem121 hos121 hdev121 hx15_121 hNanOk
    refine ss_ldr64 121 .x11 .x19 0x70#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 14))
      (BitVec.ofNat 64 (if P.L.reqNeNorm then 1 else 0)) hinv121.running hpc121 hinv121.memOk
      (by rw [hinv121.x19_eq]; unfold CFG_VADDR; decide)
      (by rw [hmem121]; exact hcfg14.2) (by rw [hmem121]; exact hcfg14.1) ?_
    cases hNe : P.L.reqNeNorm with
    | false =>
      refine ss_cbz_true 122 138 .x11 0x40#64 hinv121.running rfl hinv121.memOk (by simp [readReg64_writeReg64_gpr]) ?_
      apply srv_with_state; intro s' hs'
      have hFP : FramePreconditionsOk P.L.reqNonNaN P.L.reqNeNorm frame :=
        ⟨fun h => hNanOk.elim (fun hf => by rw [hf] at h; cases h) id, fun h => by rw [hNe] at h; cases h⟩
      exact hcont s' (serverExecInv_of_unchanged hinv121 (by rw [hs']; exact hinv121.running) (by rw [hs']; rfl) (by rw [hs']; rfl)
        (by rw [hs']) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs', readReg64_writeReg64_gpr]))
        (by rw [hs']; exact hmem121) (by rw [hs']; exact hos121) (by rw [hs']; exact hdev121)
        (by rw [hs']; simp [readReg64_writeReg64_gpr, hx15_121]) (Or.inr (Or.inr ⟨by rw [hs']; rfl, hFP⟩))
    | true =>
      refine ss_cbz_false 122 .x11 0x40#64 hinv121.running rfl hinv121.memOk (by simp [readReg64_writeReg64_gpr]) ?_
      refine ss_movReg 123 .x9 .x15 inPtr hinv121.running rfl hinv121.memOk (by simp [readReg64_writeReg64_gpr, hx15_121]) ?_
      refine ss_ldr64 124 .x10 .x19 0x30#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 6)) (BitVec.ofNat 64 P.L.totalInputBytes)
        hinv121.running rfl hinv121.memOk (by simp [readReg64_writeReg64_gpr, hinv121.x19_eq]; unfold CFG_VADDR; decide)
        (by simpa [hmem121] using hcfg6.2) (by simpa [hmem121] using hcfg6.1) ?_
      refine ss_movz 125 .x12 0x7fff#16 0 0x7fff#64 hinv121.running rfl hinv121.memOk ?_
      refine ss_movz 126 .x13 0x7c00#16 0 0x7c00#64 hinv121.running rfl hinv121.memOk ?_
      refine ss_movz 127 .x14 0x8000#16 0 0x8000#64 hinv121.running rfl hinv121.memOk ?_
      apply srv_with_state; intro sL hsL
      refine check_nenorm_loop_run (inPtr := inPtr) (frameBytes := surfacesToBytes frame) (P.L.totalInputBytes / 2) (i := 0) (by omega)
        (serverExecInv_of_unchanged hinv121 (by rw [hsL]; exact hinv121.running) (by rw [hsL]; rfl) (by rw [hsL]; rfl)
          (by rw [hsL]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsL, readReg64_writeReg64_gpr]))
        (by rw [hsL]; rfl) (by rw [hsL]; simp [readReg64_writeReg64_gpr, hx15_121])
        (by rw [hsL]; simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (9#5 == 31#5) = false by decide, show (9#5 == 14#5) = false by decide, show (9#5 == 13#5) = false by decide, show (9#5 == 12#5) = false by decide, show (9#5 == 10#5) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]; exact (BitVec.add_zero inPtr).symm)
        (by rw [hsL, show 2 * (P.L.totalInputBytes / 2) = P.L.totalInputBytes by omega]; simp [readReg64_writeReg64_gpr])
        (by rw [hsL]; simp [readReg64_writeReg64_gpr]) (by rw [hsL]; simp [readReg64_writeReg64_gpr])
        (by rw [hsL]; simp [readReg64_writeReg64_gpr]) (by simpa [hsL, hmem121] using hread) (by simpa [hsL, hmem121] using hfb) ?_
      intro s' hinv' hmem' hos' hdev' hx15' hres'
      have hNeIff := bytesPassCheckMode_two_iff_inputsNeNorm frame
      unfold bytesPassCheckMode at hNeIff; simp only [show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte] at hNeIff
      rcases hres' with ⟨hpc', hall⟩ | ⟨hpc', hnot⟩
      · have hFP : FramePreconditionsOk P.L.reqNonNaN P.L.reqNeNorm frame :=
          ⟨fun h => hNanOk.elim (fun hf => by rw [hf] at h; cases h) id, fun _ => hNeIff.mp fun j hj => hall j (Nat.zero_le _) hj⟩
        exact hcont s' hinv' (hmem'.trans (by rw [hsL]; exact hmem121)) (hos'.trans (by rw [hsL]; exact hos121))
          (hdev'.trans (by rw [hsL]; exact hdev121)) hx15' (Or.inr (Or.inr ⟨hpc', hFP⟩))
      · exact hcont s' hinv' (hmem'.trans (by rw [hsL]; exact hmem121)) (hos'.trans (by rw [hsL]; exact hos121))
          (hdev'.trans (by rw [hsL]; exact hdev121)) hx15' (Or.inr (Or.inl ⟨hpc', hNanOk, hNe, fun h => hnot fun j _ hj => hNeIff.mpr h j hj⟩))
  refine ss_ldr64 107 .x11 .x19 0x58#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 11))
    (BitVec.ofNat 64 (if P.L.reqNonNaN then 1 else 0)) hinv.running hpc hinv.memOk
    (by rw [hinv.x19_eq]; unfold CFG_VADDR; decide) hcfg11.2 hcfg11.1 ?_
  cases hNan : P.L.reqNonNaN with
  | false =>
    refine ss_cbz_true 108 121 .x11 0x34#64 hinv.running rfl hinv.memOk (by simp [readReg64_writeReg64_gpr]) ?_
    apply srv_with_state; intro s121 hs121
    exact hPass2 s121 (serverExecInv_of_unchanged hinv (by rw [hs121]; exact hinv.running) (by rw [hs121]; rfl) (by rw [hs121]; rfl)
      (by rw [hs121]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs121, readReg64_writeReg64_gpr]))
      (by rw [hs121]; rfl) (by rw [hs121]; rfl) (by rw [hs121]; rfl) (by rw [hs121])
      (by rw [hs121]; simp [readReg64_writeReg64_gpr, hx15]) (Or.inl hNan)
  | true =>
    refine ss_cbz_false 108 .x11 0x34#64 hinv.running rfl hinv.memOk (by simp [readReg64_writeReg64_gpr]) ?_
    refine ss_movReg 109 .x9 .x15 inPtr hinv.running rfl hinv.memOk (by simp [readReg64_writeReg64_gpr, hx15]) ?_
    refine ss_ldr64 110 .x10 .x19 0x30#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 6)) (BitVec.ofNat 64 P.L.totalInputBytes)
      hinv.running rfl hinv.memOk (by simp [readReg64_writeReg64_gpr, hinv.x19_eq]; unfold CFG_VADDR; decide) hcfg6.2 hcfg6.1 ?_
    refine ss_movz 111 .x12 0x7fff#16 0 0x7fff#64 hinv.running rfl hinv.memOk ?_
    refine ss_movz 112 .x13 0x7c00#16 0 0x7c00#64 hinv.running rfl hinv.memOk ?_
    apply srv_with_state; intro sL hsL
    refine check_nan_loop_run (inPtr := inPtr) (frameBytes := surfacesToBytes frame) (P.L.totalInputBytes / 2) (i := 0) (by omega)
      (serverExecInv_of_unchanged hinv (by rw [hsL]; exact hinv.running) (by rw [hsL]; rfl) (by rw [hsL]; rfl)
        (by rw [hsL]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsL, readReg64_writeReg64_gpr]))
      (by rw [hsL]; rfl) (by rw [hsL]; simp [readReg64_writeReg64_gpr, hx15])
      (by rw [hsL]; simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (9#5 == 31#5) = false by decide, show (9#5 == 13#5) = false by decide, show (9#5 == 12#5) = false by decide, show (9#5 == 10#5) = false by decide, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]; exact (BitVec.add_zero inPtr).symm)
      (by rw [hsL, show 2 * (P.L.totalInputBytes / 2) = P.L.totalInputBytes by omega]; simp [readReg64_writeReg64_gpr])
      (by rw [hsL]; simp [readReg64_writeReg64_gpr]) (by rw [hsL]; simp [readReg64_writeReg64_gpr])
      (by simpa [hsL] using hread) (by simpa [hsL] using hfb) ?_
    intro s' hinv' hmem' hos' hdev' hx15' hres'
    have hNanIff := bytesPassCheckMode_one_iff_inputsNonNaN frame
    unfold bytesPassCheckMode at hNanIff; simp only [show ¬(1 = 0) by decide, ↓reduceIte] at hNanIff
    rcases hres' with ⟨hpc', hall⟩ | ⟨hpc', hnot⟩
    · exact hPass2 s' hinv' hpc' (hmem'.trans (by rw [hsL]; rfl)) (hos'.trans (by rw [hsL]; rfl)) (hdev'.trans (by rw [hsL]))
        hx15' (Or.inr (hNanIff.mp fun j hj => hall j (Nat.zero_le _) hj))
    · exact hcont s' hinv' (hmem'.trans (by rw [hsL]; rfl)) (hos'.trans (by rw [hsL]; rfl)) (hdev'.trans (by rw [hsL]))
        hx15' (Or.inl ⟨hpc', hNan, fun h => hnot fun j _ hj => hNanIff.mpr h j hj⟩)

end

end Vane.Proofs.Elf.ServerShmGuard
