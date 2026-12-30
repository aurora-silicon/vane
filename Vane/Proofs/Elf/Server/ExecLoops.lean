module

public import Vane.Proofs.Elf.Server.ExecBridge
public import Vane.Proofs.Elf.Server.ShmGuard

import all Vane.UnifiedChain
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.Server.Syscalls
import all Vane.Proofs.Elf.Server.ShmGuard
import Vane.Proofs.Elf.Server.Rodata
import Vane.Proofs.ConcurrentSync.Core
import Vane.Proofs.Elf.Core.OutputSize

public section

/-!
# `VaneServer` Stage Execution & Copy Loops (`Vane.Proofs.Elf.ServerExecLoops`)

Proves:
1. Parameterized `.bss` copy-op outer loop (`SrvCopyOuterSite`, `srvCopyOuter_run`) for
   `step_copy_outer` (`pcAt 154 → 168`) and `out_copy_outer` (`pcAt 188 → 202`), delegating the
   inner 8-byte word loop directly to `ServerShmGuard.srv_copy8_loop_run`.
2. `SrvFrameExecWitness` and single-stage execution (`srvExecStep_run`, `pcAt 150 → 150` with `i + 1`)
   over `VaneServerStepReachesTrace target`, universally quantified over all complete `ConcTrace`
   schedules, preserving `ServerExecInv`, `SrvPackedGapsZero`, `reqBuf`, and `SHM_SLOT`.
3. Full frame execution (`srvExecFrame_run`, `pcAt 148 → 202`), running all `P.L.numSlots` ANE
   stages and optional multi-output gather copies, leaving `surfacesToBytes outSurfs` in
   `[outBase, outBase + totalOutputBytes)`, preserving `reqBuf` and `shmUnchanged`, and appending
   exactly `P.L.numSlots` `.aneExec` trace events (zero opens, loads, or closes).
-/

namespace Vane.Proofs.Elf.ServerExecLoops

open AsmCore
open Arm64
open Vane.Hwx
open Vane.Ane
open Vane.Verify
open Vane.Backend.Partition
open Vane.VerifyChain
open Vane.UnifiedChain
open Vane.Elf
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Decode
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Loader
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.Padding
open Vane.Proofs.Elf.OutputSize
open Vane.Proofs.Elf.ServerDecode
open Vane.Proofs.Elf.ServerLayout
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerSyscalls
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.ServerShmGuard
open Vane.Proofs.Elf.ServerRodata
open Vane.Proofs.Elf.ServerExecBridge

-- ============================================================================
-- 1. Parameterized `.bss` Copy-Op Outer Loop (`step_copy` @ 154, `out_copy` @ 188)
-- ============================================================================

/-- Instruction-site witness for the 14-instruction `.bss` copy-op outer loop (`base .. base + 13`,
    exiting to `base + 14`), whose inner 7-instruction word loop is `inner : SrvCopy8Site`. -/
structure SrvCopyOuterSite where
  base : Nat
  inner : SrvCopy8Site
  hInner : inner.base = base + 4
  h13 : base + 13 < 278
  h0 : asmInstrToArm64 (serverStartInstrAt base) = .cbz .W64 false .x10 0x38#64
  h1 : asmInstrToArm64 (serverStartInstrAt (base + 1)) = .ldr .W64 .W64 false .x11 (.Offset .x9 0#64)
  h2 : asmInstrToArm64 (serverStartInstrAt (base + 2)) = .ldr .W64 .W64 false .x12 (.Offset .x9 8#64)
  h3 : asmInstrToArm64 (serverStartInstrAt (base + 3)) = .ldr .W64 .W64 false .x13 (.Offset .x9 16#64)
  h11 : asmInstrToArm64 (serverStartInstrAt (base + 11)) = .addSubImm .W64 .ADD .x9 .x9 32#12 false
  h12 : asmInstrToArm64 (serverStartInstrAt (base + 12)) = .addSubImm .W64 .SUB .x10 .x10 1#12 false
  h13i : asmInstrToArm64 (serverStartInstrAt (base + 13)) = .b 0xffffffffffffffcc#64

def srvCopyOuterSite_step : SrvCopyOuterSite :=
  { base := 154, inner := srvCopy8Site_stepCopy, hInner := rfl, h13 := by decide,
    h0 := rfl, h1 := rfl, h2 := rfl, h3 := rfl, h11 := rfl, h12 := rfl, h13i := rfl }

def srvCopyOuterSite_out : SrvCopyOuterSite :=
  { base := 188, inner := srvCopy8Site_outCopy, hInner := rfl, h13 := by decide,
    h0 := rfl, h1 := rfl, h2 := rfl, h3 := rfl, h11 := rfl, h12 := rfl, h13i := rfl }

private theorem pcAt_copyOuter_exit (b : Nat) : pcAt b + 0x38#64 = pcAt (b + 14) := by
  unfold pcAt; rw [bv64_add_ofNat]; congr 1

private theorem pcAt_copyOuter_back (b : Nat) : pcAt (b + 13) + 0xffffffffffffffcc#64 = pcAt b := by
  have h1 : pcAt (b + 13) = pcAt b + 52#64 := by unfold pcAt; rw [bv64_add_ofNat]; congr 1
  rw [h1, BitVec.add_assoc, show (52#64 : BitVec 64) + 0xffffffffffffffcc#64 = 0#64 by decide, BitVec.add_zero]

private theorem copyOpsSeparated_dst_ge {seg1MemSz dstMin : Nat} {ops : List ElfCopyOp}
    (h : CopyOpsSeparated seg1MemSz dstMin ops) {c : ElfCopyOp} (hc : c ∈ ops) :
    dstMin ≤ c.dstBssOff := by
  induction ops with
  | nil => cases hc
  | cons x xs ih =>
    rcases h with ⟨_, _, hxd, _, _, hxr⟩
    rcases List.mem_cons.mp hc with rfl | hx'
    · exact hxd
    · exact ih hxr hx'

theorem srv_shmUnchanged_trans {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {s1 s2 s3 : VaneState} {loaded : Nat} {shmBase : BitVec 64}
    (h1 : ServerExecInv P ctx s1 loaded shmBase)
    (h2 : ServerExecInv P ctx s2 loaded shmBase)
    (h3 : ServerExecInv P ctx s3 loaded shmBase)
    (h12 : shmUnchanged s1 s2) (h23 : shmUnchanged s2 s3) :
    shmUnchanged s1 s3 := by
  apply shmUnchanged_of_readBytes h1 h3; intro off hoff
  unfold shmUnchanged at h12 h23
  rcases h1.shmState with ⟨sh1, hs1, _, ht1, _, _, _, _, _⟩
  rcases h2.shmState with ⟨sh2, hs2, _, ht2, _, _, _, _, _⟩
  rw [hs1] at h12; dsimp only at h12
  rw [hs2] at h23; dsimp only at h23
  rw [ht1, readShmRegion_mapped h2 (by omega), readShmRegion_mapped h1 (by omega)] at h12
  rw [ht2, readShmRegion_mapped h3 (by omega), readShmRegion_mapped h2 (by omega)] at h23
  have hEq := Option.some.inj (h23.trans h12)
  rw [BitVec.add_zero] at hEq
  have hAt := congrArg (fun l => l[off]?) hEq
  rw [List.getElem?_eq_getElem (by rw [readBytes_len]; exact hoff),
      List.getElem?_eq_getElem (by rw [readBytes_len]; exact hoff)] at hAt
  simp only [Option.some.injEq, readBytes_getElem _ _ _ off hoff] at hAt
  exact hAt

private theorem bv64_succ_ne_zero {n : Nat} (hn : n + 1 < 2 ^ 64) : BitVec.ofNat 64 (n + 1) ≠ 0#64 := by
  intro heq; have ht := congrArg BitVec.toNat heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at ht; simp at ht

/-- Symbolic execution of an outer `.bss` copy-op loop (`step_copy_outer` @ 154 or
    `out_copy_outer` @ 188) over a separated list `cps` of `ElfCopyOp`s. -/
theorem srvCopyOuter_run {target : TaskStream.Target} {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {done : VaneState → List VaneEffect → Prop}
    {loaded : Nat} {shmBase : BitVec 64}
    (site : SrvCopyOuterSite) {dstMin : Nat} (hdstMinGe : P.L.inBaseBssOff ≤ dstMin)
    (cps : List ElfCopyOp) {tableOff : Nat} {s : VaneState} {tr : List VaneEffect}
    (hcpsLt : cps.length < 2 ^ 64)
    (htable : ∀ j (hj : j < cps.length),
      BytesAt srv.elfBytes (tableOff + 32 * j) (copyOpEntryBytes P.L.seg1Vaddr (cps[j]'hj)))
    (hsep : CopyOpsSeparated P.L.seg1MemSz dstMin cps)
    (hinv : ServerExecInv P ctx s loaded shmBase)
    (hpc : s.cpu.pc = pcAt site.base)
    (hx9 : cps ≠ [] → s.cpu.readReg64 Reg.x9 = rodataAddr tableOff)
    (hx10 : s.cpu.readReg64 Reg.x10 = BitVec.ofNat 64 cps.length)
    (hcont : ∀ s',
      ServerExecInv P ctx s' loaded shmBase →
      s'.cpu.pc = pcAt (site.base + 14) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      (∀ cp ∈ cps, s'.cpu.mem.readBytes (srvBssAddr P.L cp.dstBssOff) cp.byteLen =
        s.cpu.mem.readBytes (srvBssAddr P.L cp.srcBssOff) cp.byteLen) →
      (∀ off < P.L.seg1MemSz, (∀ cp ∈ cps, off < cp.dstBssOff ∨ cp.dstBssOff + cp.byteLen ≤ off) →
        s'.cpu.mem.read8 (srvBssAddr P.L off) = s.cpu.mem.read8 (srvBssAddr P.L off)) →
      shmUnchanged s s' →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hS13 := site.h13; have hInBase := site.hInner
  induction cps generalizing tableOff s with
  | nil =>
    refine ss_cbz_true site.base (site.base + 14) .x10 0x38#64 hinv.running hpc hinv.memOk
      (by simpa using hx10) ?_ (hidx := by omega) (heq := site.h0) (hdst := pcAt_copyOuter_exit site.base)
    exact hcont _ (serverExecInv_of_unchanged hinv hinv.running rfl rfl rfl (fun _ _ => rfl))
      rfl rfl rfl (fun _ _ _ _ _ _ _ => rfl) (fun _ h => by cases h) (fun _ _ _ => rfl)
      (shmUnchanged_of_readBytes hinv (serverExecInv_of_unchanged hinv hinv.running rfl rfl rfl (fun _ _ => rfl)) (fun _ _ => rfl))
  | cons cp rest ih =>
    rcases hsep with ⟨hMod8, hDstGe, hDstLe, hSrcLt, hDisjRest, hSepRest⟩
    have hx9Eq : s.cpu.readReg64 Reg.x9 = rodataAddr tableOff := hx9 (by simp)
    have hEntry := srvRodata_read_copyOp hinv.memOk (by simpa using htable 0 (by simp))
    have hnz : s.cpu.readReg64 Reg.x10 ≠ 0#64 := by
      rw [hx10]; exact bv64_succ_ne_zero (by simpa using hcpsLt)
    refine ss_cbz_false site.base .x10 0x38#64 hinv.running hpc hinv.memOk hnz ?_
      (hidx := by omega) (heq := site.h0)
    refine ss_ldr64 (site.base + 1) .x11 .x9 0#64 (rodataAddr tableOff) (srvBssAddr P.L cp.dstBssOff)
      hinv.running rfl hinv.memOk (by simp [hx9Eq]) hEntry.1.2 hEntry.1.1 ?_
      (hidx := by omega) (heq := site.h1)
    refine ss_ldr64 (site.base + 2) .x12 .x9 8#64 (rodataAddr (tableOff + 8)) (srvBssAddr P.L cp.srcBssOff)
      hinv.running rfl hinv.memOk (by simp [readReg64_writeReg64_gpr, hx9Eq, rodataAddr_add]) hEntry.2.1.2 hEntry.2.1.1 ?_
      (hidx := by omega) (heq := site.h2)
    refine ss_ldr64 (site.base + 3) .x13 .x9 16#64 (rodataAddr (tableOff + 16)) (BitVec.ofNat 64 cp.byteLen)
      hinv.running rfl hinv.memOk (by simp [readReg64_writeReg64_gpr, hx9Eq, rodataAddr_add]) hEntry.2.2.2 hEntry.2.2.1 ?_
      (hidx := by omega) (heq := site.h3)
    apply srv_with_state; intro sIn hsIn
    have hIn_inv : ServerExecInv P ctx sIn loaded shmBase :=
      serverExecInv_of_unchanged hinv (by rw [hsIn]; exact hinv.running) (by rw [hsIn]; rfl) (by rw [hsIn]; rfl)
        (by rw [hsIn]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsIn, readReg64_writeReg64_gpr])
    have hIn_mem : sIn.cpu.mem = s.cpu.mem := by rw [hsIn]; rfl
    have hIn_os : sIn.cpu.os = s.cpu.os := by rw [hsIn]; rfl
    have hIn_dev : sIn.dev = s.dev := by rw [hsIn]
    have hIn_reg : ∀ r : BitVec 5, r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 →
        sIn.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h11 h12 h13 => by
      rw [hsIn]; by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h11, beq_false_of_ne h12, beq_false_of_ne h13]
    let q := cp.byteLen / 8
    have hqEq : 8 * q = cp.byteLen := by omega
    have hLoadedLe : loaded ≤ P.L.numSlots := hinv.loadedLe
    refine srv_copy8_loop_run site.inner q (dst := srvBssAddr P.L cp.dstBssOff) (src := srvBssAddr P.L cp.srcBssOff)
      (by omega) hIn_inv (by rw [hsIn, hInBase]; rfl)
      (by rw [hsIn]; simp [readReg64_writeReg64_gpr])
      (by rw [hsIn]; simp [readReg64_writeReg64_gpr])
      (by rw [hsIn, hqEq]; simp [readReg64_writeReg64_gpr])
      (by rw [hIn_mem, hqEq]; exact hinv.memOk.canRead_bss (by omega))
      (by rw [hIn_mem, hqEq]; exact hinv.memOk.canWrite_bss (by omega))
      (fun i hi j hj => by rw [srvBssAddr_add, srvBssAddr_add]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega))
      (fun k hk i hi b hb => by rw [srvBssAddr_add, srvBssAddr_add]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)) ?_
    intro sAfter hAfter_inv hAfter_pc hAfter_os hAfter_dev hAfter_reg hCopied1 hOther1
    have hAfter_x9 : sAfter.cpu.readReg64 Reg.x9 = rodataAddr tableOff :=
      (hAfter_reg 9#5 (by decide) (by decide) (by decide) (by decide)).trans
        ((hIn_reg 9#5 (by decide) (by decide) (by decide)).trans hx9Eq)
    have hAfter_x10 : sAfter.cpu.readReg64 Reg.x10 = BitVec.ofNat 64 (rest.length + 1) :=
      (hAfter_reg 10#5 (by decide) (by decide) (by decide) (by decide)).trans
        ((hIn_reg 10#5 (by decide) (by decide) (by decide)).trans (by simpa using hx10))
    refine ss_addImm (site.base + 11) .x9 .x9 32#12 false (rodataAddr (tableOff + 32))
      hAfter_inv.running (by rw [hAfter_pc, hInBase]) hAfter_inv.memOk
      (by rw [hAfter_x9]; change rodataAddr tableOff + BitVec.ofNat 64 32 = _; rw [rodataAddr_add]) ?_
      (hidx := by omega) (heq := site.h11)
    refine ss_subImm (site.base + 12) .x10 .x10 1#12 false (BitVec.ofNat 64 rest.length)
      hAfter_inv.running rfl hAfter_inv.memOk
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (10#5 == 9#5) = false by decide,
            Bool.false_eq_true, ↓reduceIte, hAfter_x10]
          change BitVec.ofNat 64 (rest.length + 1) - BitVec.ofNat 64 1 = _
          rw [bv64_sub_ofNat (by omega) (by simp at hcpsLt; omega)]; congr 1) ?_
      (hidx := by omega) (heq := site.h12)
    refine ss_b (site.base + 13) site.base 0xffffffffffffffcc#64 hAfter_inv.running rfl hAfter_inv.memOk ?_
      (hidx := by omega) (heq := site.h13i) (hdst := pcAt_copyOuter_back site.base)
    apply srv_with_state; intro s1 hs1
    have h1_mem : s1.cpu.mem = sAfter.cpu.mem := by rw [hs1]; rfl
    have h1_os : s1.cpu.os = s.cpu.os := (by rw [hs1]; rfl : s1.cpu.os = sAfter.cpu.os).trans (hAfter_os.trans hIn_os)
    have h1_dev : s1.dev = s.dev := (by rw [hs1] : s1.dev = sAfter.dev).trans (hAfter_dev.trans hIn_dev)
    have h1_inv : ServerExecInv P ctx s1 loaded shmBase :=
      serverExecInv_of_unchanged hAfter_inv (by rw [hs1]; exact hAfter_inv.running) h1_mem (by rw [hs1]; rfl) (by rw [hs1])
        (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs1, readReg64_writeReg64_gpr])
    have h1_reg : ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h9 h10 h11 h12 h13 h14 => by
      rw [hs1]; by_cases h31 : r = 31#5; · subst h31; rfl
      · simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h10,
          beq_false_of_ne h9, Bool.false_eq_true, ↓reduceIte]
        exact (hAfter_reg r h11 h12 h13 h14).trans (hIn_reg r h11 h12 h13)
    have hTableRest : ∀ j (hj : j < rest.length),
        BytesAt srv.elfBytes (tableOff + 32 + 32 * j) (copyOpEntryBytes P.L.seg1Vaddr (rest[j]'hj)) := fun j hj => by
      have h := htable (j + 1) (by simp [hj])
      simpa [show tableOff + 32 * (j + 1) = tableOff + 32 + 32 * j by omega] using h
    refine ih (tableOff := tableOff + 32) (s := s1) (by simp at hcpsLt; omega) hTableRest hSepRest h1_inv
      (by rw [hs1]; rfl) (fun _ => by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr]) ?_
    intro s' hinv' hpc' hos' hdev' hreg' hcopied' hother' hshm'
    have h1_shm : shmUnchanged s s1 := by
      apply shmUnchanged_of_readBytes hinv h1_inv; intro off hoff
      rw [h1_mem, ← hIn_mem]
      exact hOther1 (shmBase + BitVec.ofNat 64 off) fun k hk => by
        rw [srvBssAddr_add]; exact shm_bss_addr_ne hinv.shmMapped hoff (by omega)
    refine hcont s' hinv' hpc' (hos'.trans h1_os) (hdev'.trans h1_dev)
      (fun r h9 h10 h11 h12 h13 h14 => (hreg' r h9 h10 h11 h12 h13 h14).trans (h1_reg r h9 h10 h11 h12 h13 h14)) ?_ ?_ ?_
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hInR
      · apply readBytes_eq_of_read8_shifted; intro k hk
        rw [srvBssAddr_add, hother' (c.dstBssOff + k) (by omega) (fun c' hc' => hDisjRest c' hc' |> fun hd => by omega),
            h1_mem, ← srvBssAddr_add, hCopied1 k (by omega), hIn_mem]
      · rw [hcopied' c hInR, h1_mem]
        apply readBytes_eq_of_read8; intro k hk
        have hSrcC := CopyOpsSeparated.src_le hSepRest hInR
        rw [srvBssAddr_add, ← hIn_mem]
        exact hOther1 (srvBssAddr P.L (c.srcBssOff + k)) fun j hj => by
          rw [srvBssAddr_add]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)
    · intro off hoff hout
      rw [hother' off hoff (fun c hc => hout c (List.mem_cons_of_mem _ hc)), h1_mem, ← hIn_mem]
      have hout0 := hout cp List.mem_cons_self
      exact hOther1 (srvBssAddr P.L off) fun k hk => by
        rw [srvBssAddr_add]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)
    · exact srv_shmUnchanged_trans hinv h1_inv hinv' h1_shm hshm'

-- ============================================================================
-- 2. Per-Frame Execution Witness & Trace Helpers
-- ============================================================================

/-- Complete deterministic per-stage execution witness for one valid input `frame` producing
    `outSurfs` across a compiled `VaneServer` DAG plan `P`. -/
structure SrvFrameExecWitness {chain buf srv} (P : CompiledServerPlan chain buf srv)
    (frame : Array (Surface UInt16)) (outSurfs : Array (Surface UInt16)) where
  frameSz : frame.size = P.vc.part.inputs.size
  stageSummaries : (i : Fin P.L.numSlots) → TaskVerifySummary
  stageFps : (i : Fin P.L.numSlots) → Array VerifiedTaskFootprint
  stageInSurfs : (i : Fin P.L.numSlots) → Array (Surface UInt16)
  stageYHwx : (i : Fin P.L.numSlots) → Surface UInt16
  finalStageOuts : Array (Array (Surface UInt16))
  outsSz : finalStageOuts.size = P.L.numSlots
  collectOk : collectChainOutputs finalStageOuts P.vc.part.outputs = .ok outSurfs
  stageOk : ∀ i : Fin P.L.numSlots,
    let st := P.vc.part.stages[i.val]'(P.stages_size.symm ▸ i.isLt)
    finalStageOuts[i.val]'(outsSz.symm ▸ i.isLt) = unpackStageOutputs st (stageYHwx i) ∧
    validateHwx st.compiled.hwx = .ok st.compiled.info ∧
    verifyHwxTasksWithFootprints st.compiled.hwx st.compiled.info true = .ok (stageSummaries i, stageFps i) ∧
    validateStageHwx st = .ok () ∧
    (∀ oi (hoi : oi < st.outputs.size), (st.outputs[oi]'hoi).shape.n = 1) ∧
    resolveStageInputs P.vc.part.constantsBlob frame (finalStageOuts.extract 0 i.val) st.inputRefs = .ok (stageInSurfs i) ∧
    Machine.runProgram st.compiled.hwx st.compiled.info (stageInSurfs i) = .ok #[stageYHwx i] ∧
    (∀ (tr : List MicroOp) (stEnd : ConcState),
      ConcTrace (stageFps i) initConcState tr stEnd →
      allDone (stageFps i).size stEnd →
      runProgramConcurrent st.compiled.hwx st.compiled.info (stageInSurfs i) tr = .ok #[stageYHwx i]) ∧
    (∀ oi (hoi : oi < st.outputs.size),
      let d := shape4DToDims (st.outputs[oi]'hoi).shape
      let off := stagePackedOutOffset st.outputs oi
      ∀ ch r xb, ch < d.c → r < d.h → 2 * d.w ≤ xb → xb < Vane.Binary.alignUp (2 * d.w) 64 → xb % 2 = 0 →
        (stageYHwx i).getD ((off + ch * surfPlane d + r * surfRow d + xb) / 2) none = none)

-- ============================================================================
-- 3. Single Stage Execution Step (`srvExecStep_run`, `pcAt 150 → 150`)
-- ============================================================================

private theorem srvExecStep_post_ioctl {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {frame outSurfs : Array (Surface UInt16)}
    (W : SrvFrameExecWitness P frame outSurfs)
    {done : VaneState → List VaneEffect → Prop}
    {shmBase : BitVec 64} {i : Nat} (hi : i < P.L.numSlots)
    {sOrig sCp sPreEx sPostEx : VaneState} {tr : List VaneEffect}
    {inArr : Array (Surface UInt16)}
    (hInvCp : ServerExecInv P ctx sCp P.L.numSlots shmBase)
    (hCp_x26 : sCp.cpu.readReg64 Reg.x26 = BitVec.ofNat 64 i)
    (hCp_x27 : sCp.cpu.readReg64 Reg.x27 = rodataAddr (P.L.stepTableOff + 48 * i))
    (hBss : SrvBssStageInv P frame (W.finalStageOuts.extract 0 i) i sOrig.cpu.mem)
    (hPreEx_memEq : sPreEx.cpu.mem =
      (sCp.cpu.mem.write64 (srvBssAddr P.L (P.L.loadArgsBssOff + 256))
        (rodataAddr (P.L.steps[i]'(P.steps_len ▸ hi)).bufTableOff)).write64
        (srvBssAddr P.L (P.L.loadArgsBssOff + 256 + 8))
        (BitVec.ofNat 64 (P.L.steps[i]'(P.steps_len ▸ hi)).bufs.length))
    (hPreEx_memOk : ServerMemOk P ctx sPreEx.cpu.mem)
    (hM0'Agree : ∀ off, P.L.inBaseBssOff ≤ off → off < P.L.seg1MemSz →
      ((sOrig.cpu.mem.write64 (srvBssAddr P.L (P.L.loadArgsBssOff + 256))
        (rodataAddr (P.L.steps[i]'(P.steps_len ▸ hi)).bufTableOff)).write64
        (srvBssAddr P.L (P.L.loadArgsBssOff + 256 + 8))
        (BitVec.ofNat 64 (P.L.steps[i]'(P.steps_len ▸ hi)).bufs.length)).read8 (srvBssAddr P.L off) =
        sOrig.cpu.mem.read8 (srvBssAddr P.L off))
    (hPresM2 : ∀ off < (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).1,
      sPreEx.cpu.mem.read8 (srvBssAddr P.L off) =
      ((sOrig.cpu.mem.write64 (srvBssAddr P.L (P.L.loadArgsBssOff + 256))
        (rodataAddr (P.L.steps[i]'(P.steps_len ▸ hi)).bufTableOff)).write64
        (srvBssAddr P.L (P.L.loadArgsBssOff + 256 + 8))
        (BitVec.ofNat 64 (P.L.steps[i]'(P.steps_len ▸ hi)).bufs.length)).read8 (srvBssAddr P.L off))
    (hGapsM2 : SrvPackedGapsZero P sPreEx.cpu.mem)
    (hYLen : (surfaceToBytes (W.stageYHwx ⟨i, hi⟩)).length =
      (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).2)
    (hPostEx_run : sPostEx.cpu.status = .Running)
    (hPostEx_pc : sPostEx.cpu.pc = pcAt 181)
    (hPostEx_os : sPostEx.cpu.os = sCp.cpu.os)
    (hPostEx_dev : sPostEx.dev = sCp.dev)
    (hPostEx_mem : sPostEx.cpu.mem =
      sPreEx.cpu.mem.writeBytes (srvBssAddr P.L (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).1)
        (surfaceToBytes (W.stageYHwx ⟨i, hi⟩)))
    (hPostEx_x0 : sPostEx.cpu.readReg64 Reg.x0 = 0#64)
    (hPostEx_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 → r ≠ 15#5 →
      sPostEx.cpu.readReg64 (.gpr r) = sCp.cpu.readReg64 (.gpr r))
    (hcont : ∀ s' tr',
      ServerExecInv P ctx s' P.L.numSlots shmBase →
      s'.cpu.pc = pcAt 150 →
      s'.cpu.os = sCp.cpu.os →
      s'.dev = sCp.dev →
      s'.cpu.readReg64 Reg.x26 = BitVec.ofNat 64 (i + 1) →
      s'.cpu.readReg64 Reg.x27 = rodataAddr (P.L.stepTableOff + 48 * (i + 1)) →
      SrvBssStageInv P frame (W.finalStageOuts.extract 0 (i + 1)) (i + 1) s'.cpu.mem →
      SrvPackedGapsZero P s'.cpu.mem →
      (∀ off < 64, s'.cpu.mem.read8 (srvBssAddr P.L (P.L.reqBufBssOff + off)) =
        sOrig.cpu.mem.read8 (srvBssAddr P.L (P.L.reqBufBssOff + off))) →
      shmUnchanged sCp s' →
      tr' = tr ++ [.ane (.aneExec (BitVec.ofNat 64 (4 + i)) inArr)] →
      VaneServerStepReachesTrace target done s' tr') :
    VaneServerStepReachesTrace target done sPostEx (tr ++ [.ane (.aneExec (BitVec.ofNat 64 (4 + i)) inArr)]) := by
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hBndI := (srvStageBounds_mono P).1 i hi
  let outOff := (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).1
  let outSpan := (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).2
  let execOff := P.L.loadArgsBssOff + 256
  let memPost := sPreEx.cpu.mem.writeBytes (srvBssAddr P.L outOff) (surfaceToBytes (W.stageYHwx ⟨i, hi⟩))
  have hStOk := W.stageOk ⟨i, hi⟩
  have hMemPostOk : ServerMemOk P ctx memPost :=
    hPreEx_memOk.writeBytes _ (hPreEx_memOk.canWrite_bss (by dsimp only [outOff, outSpan]; rw [hYLen]; omega))
  have hPostEx_memOk : ServerMemOk P ctx sPostEx.cpu.mem := hPostEx_mem ▸ hMemPostOk
  refine ss_cmpImm 181 .x0 0#12 false hPostEx_run hPostEx_pc hPostEx_memOk ?_
  refine ss_bCond_false 182 .LT 0x138#64 hPostEx_run rfl hPostEx_memOk (by simpa [hPostEx_x0] using conditionHolds_lt_zero) ?_
  refine ss_addImm 183 .x26 .x26 1#12 false (BitVec.ofNat 64 (i + 1)) hPostEx_run rfl hPostEx_memOk
    (by
      have hx := hPostEx_reg 26#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      change sPostEx.cpu.readReg64 (.gpr 26#5) + (1#12 : BitVec 12).zeroExtend 64 = BitVec.ofNat 64 (i + 1)
      rw [hx, hCp_x26]; apply BitVec.eq_of_toNat_eq; simp) ?_
  refine ss_addImm 184 .x27 .x27 48#12 false (rodataAddr (P.L.stepTableOff + 48 * (i + 1))) hPostEx_run rfl hPostEx_memOk
    (by
      have hx := hPostEx_reg 27#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (27#5 == 26#5) = false by decide,
        Bool.false_eq_true, ↓reduceIte, setPState_readReg64]
      change sPostEx.cpu.readReg64 (.gpr 27#5) + BitVec.ofNat 64 48 = _
      rw [hx, hCp_x27, rodataAddr_add]; congr 1) ?_
  refine ss_b 185 150 0xffffffffffffff74#64 hPostEx_run rfl hPostEx_memOk ?_
  apply srv_with_state; intro sNext hsNext
  have hNext_mem : sNext.cpu.mem = memPost := by rw [hsNext]; exact hPostEx_mem
  have hNext_os : sNext.cpu.os = sCp.cpu.os := by rw [hsNext]; exact hPostEx_os
  have hNext_dev : sNext.dev = sCp.dev := by rw [hsNext]; exact hPostEx_dev
  have hNext_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 → r ≠ 15#5 →
      r ≠ 26#5 → r ≠ 27#5 → sNext.cpu.readReg64 (.gpr r) = sCp.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h8 h9 h15 h26 h27 => by
    rw [hsNext]; by_cases h31 : r = 31#5; · subst h31; rfl
    · simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h27,
        beq_false_of_ne h26, Bool.false_eq_true, ↓reduceIte, setPState_readReg64]
      exact hPostEx_reg r h0 h1 h2 h8 h9 h15
  have hOutFit64 : (srvBssAddr P.L outOff).toNat + (surfaceToBytes (W.stageYHwx ⟨i, hi⟩)).length < 2 ^ 64 := by
    unfold srvBssAddr; rw [hYLen]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show P.L.seg1Vaddr + outOff < 2 ^ 64 by omega)]
    dsimp only [outOff, outSpan]; omega
  have hPostOutEq : ∀ off < P.L.seg1MemSz, (off < outOff ∨ outOff + outSpan ≤ off) →
      memPost.read8 (srvBssAddr P.L off) = sPreEx.cpu.mem.read8 (srvBssAddr P.L off) := fun off hoff hdisj => by
    refine read8_writeBytes_outside hOutFit64 ?_
    unfold srvBssAddr; rw [hYLen]
    simp only [BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show P.L.seg1Vaddr + off < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show P.L.seg1Vaddr + outOff < 2 ^ 64 by omega)]
    omega
  have hShmMappedNext : ShmMappedOk P sNext.cpu.mem shmBase P.L.shmLayout.totalSize := by
    rw [hNext_mem]; exact ((hInvCp.shmMapped.write64 _).write64 _).writeBytes _ |> fun h => by
      dsimp only [memPost]; rw [hPreEx_memEq]; exact h
  have hInvNext : ServerExecInv P ctx sNext P.L.numSlots shmBase := {
    running := by rw [hsNext]; exact hPostEx_run
    memOk := hNext_mem ▸ hMemPostOk
    shmMapped := hShmMappedNext
    shmState := hNext_dev ▸ hInvCp.shmState
    loadedLe := Nat.le_refl _
    x19_eq := by rw [hNext_reg 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hInvCp.x19_eq]
    x20_eq := by rw [hNext_reg 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hInvCp.x20_eq]
    x21_eq := by rw [hNext_reg 21#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hInvCp.x21_eq]
    x23_eq := by rw [hNext_reg 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hInvCp.x23_eq]
    x24_eq := by rw [hNext_reg 24#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hInvCp.x24_eq]
    x25_eq := by rw [hNext_reg 25#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hInvCp.x25_eq]
    x28_eq := by rw [hNext_reg 28#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hInvCp.x28_eq]
    stdioClosed0 := hNext_os ▸ hInvCp.stdioClosed0
    stdinQueueNil := hNext_os ▸ hInvCp.stdinQueueNil
    fd0 := hNext_os ▸ hInvCp.fd0
    fd1 := hNext_os ▸ hInvCp.fd1
    fd3 := hNext_os ▸ hInvCp.fd3
    aneOpen := fun j hj => hNext_os ▸ hInvCp.aneOpen j hj
    fdsFree := fun n hn1 hn2 => hNext_os ▸ hInvCp.fdsFree n hn1 hn2
    slotFdsMem := fun j hj => by
      rw [hNext_mem]
      have hEq64 : memPost.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) =
          sPreEx.cpu.mem.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) := by
        refine read64_eq_of_read8 fun k hk => ?_
        rw [srvBssAddr_add]; exact hPostOutEq _ (by omega) (Or.inl (by dsimp only [outOff]; omega))
      rw [hEq64, hPreEx_memEq, srvRead64_write64_disjoint_bss _ _ (by omega) (by omega) (by omega),
          srvRead64_write64_disjoint_bss _ _ (by omega) (by omega) (by omega)]
      exact hInvCp.slotFdsMem j hj
    aneSlots := fun j hj => hNext_dev ▸ hInvCp.aneSlots j hj
    dmabufsNone := hNext_dev ▸ hInvCp.dmabufsNone
    fencesNone := hNext_dev ▸ hInvCp.fencesNone
    weightsNone := hNext_dev ▸ hInvCp.weightsNone
    deviceFaultNone := hNext_dev ▸ hInvCp.deviceFaultNone
    loadsTotalEq := hNext_dev ▸ hInvCp.loadsTotalEq
  }
  have hOut0Le : (P.stageOutBss[0]'(P.stageOutBss_len ▸ P.L.numSlots_pos)).1 ≤ outOff := by
    by_cases hi0 : i = 0
    · subst hi0; exact Nat.le_refl _
    · have h0 := (srvStageBounds_mono P).1 0 P.L.numSlots_pos
      have hm := (srvStageBounds_mono P).2 0 i (by omega) hi
      dsimp only [outOff]; omega
  have hBssNext : SrvBssStageInv P frame (W.finalStageOuts.extract 0 (i + 1)) (i + 1) sNext.cpu.mem := {
    frameSz := W.frameSz
    inputsInBss := fun gi hgi => by
      dsimp only; rw [hNext_mem]
      have hInB := srvInLayout_bounds_bss P hgi
      have hEq : memPost.readBytes (srvBssAddr P.L (P.inLayout[gi]'(P.inLayout_len ▸ hgi)).1)
          (P.inLayout[gi]'(P.inLayout_len ▸ hgi)).2 =
          sOrig.cpu.mem.readBytes (srvBssAddr P.L (P.inLayout[gi]'(P.inLayout_len ▸ hgi)).1)
          (P.inLayout[gi]'(P.inLayout_len ▸ hgi)).2 := by
        apply readBytes_eq_of_read8; intro d hd
        rw [srvBssAddr_add, hPostOutEq _ (by omega) (Or.inl (by omega)), hPresM2 _ (by omega)]
        exact hM0'Agree _ (by omega) (by omega)
      rw [hEq]; exact hBss.inputsInBss gi hgi
    prevSz := by simp [W.outsSz]; omega
    prevStages := fun k hk hkS => by
      rw [hNext_mem]
      by_cases hki : k < i
      · rcases hBss.prevStages k hki hkS with ⟨yK, hUnpK, hRdK, hClK⟩
        have hMo := (srvStageBounds_mono P).2 k i hkS hi hki
        have hBndK := (srvStageBounds_mono P).1 k hkS
        have hEqRd : memPost.readBytes (srvBssAddr P.L (P.stageOutBss[k]'(P.stageOutBss_len ▸ hkS)).1)
            (P.stageOutBss[k]'(P.stageOutBss_len ▸ hkS)).2 =
            sOrig.cpu.mem.readBytes (srvBssAddr P.L (P.stageOutBss[k]'(P.stageOutBss_len ▸ hkS)).1)
            (P.stageOutBss[k]'(P.stageOutBss_len ▸ hkS)).2 := by
          apply readBytes_eq_of_read8; intro d hd
          rw [srvBssAddr_add, hPostOutEq _ (by omega) (Or.inl (by omega)),
              hPresM2 _ (by omega)]
          exact hM0'Agree _ (by omega) (by omega)
        have hExtEq : (W.finalStageOuts.extract 0 (i + 1))[k]'(by simp [W.outsSz]; omega) =
            (W.finalStageOuts.extract 0 i)[k]'(by simp [W.outsSz]; omega) := by
          simp only [Array.getElem_extract, Nat.zero_add]
        exact ⟨yK, hExtEq.trans hUnpK, hEqRd.trans hRdK, hClK⟩
      · have hkeq : k = i := by omega
        subst hkeq
        have hExtAt : (W.finalStageOuts.extract 0 (k + 1))[k]'(by simp [W.outsSz]; omega) =
            W.finalStageOuts[k]'(W.outsSz.symm ▸ hi) := by simp [Array.getElem_extract]
        have hRdY : memPost.readBytes (srvBssAddr P.L outOff) outSpan = surfaceToBytes (W.stageYHwx ⟨k, hi⟩) := by
          dsimp only [outOff, outSpan, memPost]; rw [← hYLen]
          exact writeBytes_readBytes_eq sPreEx.cpu.mem (srvBssAddr P.L (P.stageOutBss[k]'(P.stageOutBss_len ▸ hi)).1)
            (surfaceToBytes (W.stageYHwx ⟨k, hi⟩)) (by rw [hYLen]; omega)
        exact ⟨W.stageYHwx ⟨k, hi⟩, hExtAt.trans hStOk.1, hRdY,
          fun oi hoi => ⟨hStOk.2.2.2.2.1 oi hoi, hStOk.2.2.2.2.2.2.2.2 oi hoi⟩⟩
  }
  have hGapsNext : SrvPackedGapsZero P sNext.cpu.mem := by
    intro j hj; dsimp only; intro off hlo hhi hout
    rw [hNext_mem]
    have hBndJ := (srvStageBounds_mono P).1 j hj
    have hNotOutI : off < outOff ∨ outOff + outSpan ≤ off := by
      by_cases hlt : j < i
      · have hmo := (srvStageBounds_mono P).2 j i hj hi hlt; exact Or.inl (by omega)
      · by_cases heq : j = i
        · subst heq; exact Or.inr (by omega)
        · have hmo := (srvStageBounds_mono P).2 i j hi hj (by omega); exact Or.inr (by omega)
    rw [hPostOutEq off (by omega) hNotOutI]
    exact hGapsM2 j hj off hlo hhi hout
  have hReqBufPres : ∀ off < 64, sNext.cpu.mem.read8 (srvBssAddr P.L (P.L.reqBufBssOff + off)) =
      sOrig.cpu.mem.read8 (srvBssAddr P.L (P.L.reqBufBssOff + off)) := fun off hoff => by
    rw [hNext_mem, hPostOutEq _ (by omega) (Or.inl (by omega)),
        hPresM2 _ (by omega),
        srvRead8_write64_outside_bss _ _ (by omega) (by omega) (Or.inr (by omega)),
        srvRead8_write64_outside_bss _ _ (by omega) (by omega) (Or.inr (by omega))]
  have hShmUnch : shmUnchanged sCp sNext := by
    apply shmUnchanged_of_readBytes hInvCp hInvNext; intro off hoff
    rw [hNext_mem]
    have hShmPre : ShmMappedOk P sPreEx.cpu.mem shmBase P.L.shmLayout.totalSize :=
      hPreEx_memEq ▸ (hInvCp.shmMapped.write64 _).write64 _
    have h1 : memPost.read8 (shmBase + BitVec.ofNat 64 off) = sPreEx.cpu.mem.read8 (shmBase + BitVec.ofNat 64 off) := by
      dsimp only [memPost]
      exact writeBytes_bss_shm_unchanged (bssOff := outOff) hShmPre (by dsimp only [outOff, outSpan]; rw [hYLen]; omega) hoff
    rw [h1, hPreEx_memEq]
    have hne1 : ∀ k < 8, shmBase + BitVec.ofNat 64 off ≠ srvBssAddr P.L (execOff + 8) + BitVec.ofNat 64 k := fun k hk => by
      rw [srvBssAddr_add]; exact shm_bss_addr_ne hInvCp.shmMapped hoff (by omega)
    have hne0 : ∀ k < 8, shmBase + BitVec.ofNat 64 off ≠ srvBssAddr P.L execOff + BitVec.ofNat 64 k := fun k hk => by
      rw [srvBssAddr_add]; exact shm_bss_addr_ne hInvCp.shmMapped hoff (by omega)
    rw [read8_write64_ne _ _ hne1, read8_write64_ne _ _ hne0]
  exact hcont sNext (tr ++ [.ane (.aneExec (BitVec.ofNat 64 (4 + i)) inArr)]) hInvNext
    (by rw [hsNext]; rfl) hNext_os hNext_dev
    (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
    (by rw [hsNext]; simp [readReg64_writeReg64_gpr])
    hBssNext hGapsNext hReqBufPres hShmUnch rfl

private theorem srvExecStep_prep_regs {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop}
    {shmBase : BitVec 64} {i : Nat} (hi : i < P.L.numSlots)
    {sCp sMid : VaneState} {tr : List VaneEffect}
    (hInvCp : ServerExecInv P ctx sCp P.L.numSlots shmBase)
    (hMid_run : sMid.cpu.status = .Running)
    (hMid_pc : sMid.cpu.pc = pcAt 174)
    (hMid_mem : sMid.cpu.mem =
      (sCp.cpu.mem.write64 (srvBssAddr P.L (P.L.loadArgsBssOff + 256))
        (rodataAddr (P.L.steps[i]'(P.steps_len ▸ hi)).bufTableOff)).write64
        (srvBssAddr P.L (P.L.loadArgsBssOff + 256 + 8))
        (BitVec.ofNat 64 (P.L.steps[i]'(P.steps_len ▸ hi)).bufs.length))
    (hMid_memOk : ServerMemOk P ctx sMid.cpu.mem)
    (hMid_os : sMid.cpu.os = sCp.cpu.os)
    (hMid_dev : sMid.dev = sCp.dev)
    (hMid_x9 : sMid.cpu.readReg64 Reg.x9 = BitVec.ofNat 64 i)
    (hMid_x15 : sMid.cpu.readReg64 Reg.x15 = srvBssAddr P.L (P.L.loadArgsBssOff + 256))
    (hMid_reg : ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 15#5 → sMid.cpu.readReg64 (.gpr r) = sCp.cpu.readReg64 (.gpr r))
    (hcont : ∀ sPreEx,
      sPreEx.cpu.status = .Running →
      sPreEx.cpu.pc = pcAt 180 →
      sPreEx.cpu.mem = sMid.cpu.mem →
      ServerMemOk P ctx sPreEx.cpu.mem →
      sPreEx.cpu.os = sCp.cpu.os →
      sPreEx.dev = sCp.dev →
      sPreEx.cpu.readReg64 Reg.x8 = SYS_IOCTL →
      sPreEx.cpu.readReg64 Reg.x0 = BitVec.ofNat 64 (4 + i) →
      sPreEx.cpu.readReg64 Reg.x1 = 0x40106448#64 →
      sPreEx.cpu.readReg64 Reg.x2 = srvBssAddr P.L (P.L.loadArgsBssOff + 256) →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 → r ≠ 15#5 →
        sPreEx.cpu.readReg64 (.gpr r) = sCp.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done sPreEx tr) :
    VaneServerStepReachesTrace target done sMid tr := by
  have hB := srvBss_bounds P; have hSlotsLe := P.L.numSlots_le; unfold MAX_SERVER_PROGRAM_SLOTS at hSlotsLe
  have hFdMid : sMid.cpu.mem.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * i)) = BitVec.ofNat 64 (4 + i) := by
    rw [hMid_mem,
        srvRead64_write64_disjoint_bss _ _ (by omega) (by omega) (by omega),
        srvRead64_write64_disjoint_bss _ _ (by omega) (by omega) (by omega)]
    exact hInvCp.slotFdsMem i hi
  refine ss_addRegLsl 174 .x9 .x20 .x9 3 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * i))
    hMid_run hMid_pc hMid_memOk (by
      rw [hMid_reg 20#5 (by decide) (by decide), hInvCp.x20_eq, hMid_x9]
      have hsh : BitVec.ofNat 64 i <<< (3 % 64) = BitVec.ofNat 64 (8 * i) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show i < 2 ^ 64 by omega), Nat.shiftLeft_eq]
        rw [show 2 ^ (3 % 64) = 8 by decide, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hsh, srvBssAddr_add]) ?_
  refine ss_ldr64 175 .x0 .x9 0#64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * i)) (BitVec.ofNat 64 (4 + i))
    hMid_run rfl hMid_memOk (by simp [readReg64_writeReg64_gpr]) (hMid_memOk.canRead_bss (by omega)) hFdMid ?_
  refine ss_movz 176 .x1 0x6448#16 0 0x6448#64 hMid_run rfl hMid_memOk ?_
  refine ss_movk 177 .x1 0x4010#16 16 0x40106448#64 hMid_run rfl hMid_memOk (by simp [readReg64_writeReg64_gpr]) ?_
  refine ss_movReg 178 .x2 .x15 (srvBssAddr P.L (P.L.loadArgsBssOff + 256)) hMid_run rfl hMid_memOk (by simp [readReg64_writeReg64_gpr, hMid_x15]) ?_
  refine ss_movz 179 .x8 29#16 0 SYS_IOCTL hMid_run rfl hMid_memOk ?_
  apply srv_with_state; intro sPreEx hsPreEx
  refine hcont sPreEx (by rw [hsPreEx]; exact hMid_run) (by rw [hsPreEx]; rfl) (by rw [hsPreEx]; rfl)
    (by rw [hsPreEx]; exact hMid_memOk) ((by rw [hsPreEx]; rfl : sPreEx.cpu.os = sMid.cpu.os).trans hMid_os)
    ((by rw [hsPreEx] : sPreEx.dev = sMid.dev).trans hMid_dev)
    (by rw [hsPreEx]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreEx]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreEx]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreEx]; simp [readReg64_writeReg64_gpr])
    (fun r h0 h1 h2 h8 h9 h15 => by
      rw [hsPreEx]; by_cases h31 : r = 31#5; · subst h31; rfl
      · simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0, beq_false_of_ne h1,
          beq_false_of_ne h2, beq_false_of_ne h8, beq_false_of_ne h9, Bool.false_eq_true, ↓reduceIte]
        exact hMid_reg r h9 h15)

private theorem srvExecStep_prep_ioctl {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop}
    {shmBase : BitVec 64} {i : Nat} (hi : i < P.L.numSlots)
    {sCp : VaneState} {tr : List VaneEffect}
    (hInvCp : ServerExecInv P ctx sCp P.L.numSlots shmBase)
    (hCp_pc : sCp.cpu.pc = pcAt 168)
    (hCp_x27 : sCp.cpu.readReg64 Reg.x27 = rodataAddr (P.L.stepTableOff + 48 * i))
    (hcont : ∀ sPreEx,
      sPreEx.cpu.status = .Running →
      sPreEx.cpu.pc = pcAt 180 →
      sPreEx.cpu.mem =
        (sCp.cpu.mem.write64 (srvBssAddr P.L (P.L.loadArgsBssOff + 256))
          (rodataAddr (P.L.steps[i]'(P.steps_len ▸ hi)).bufTableOff)).write64
          (srvBssAddr P.L (P.L.loadArgsBssOff + 256 + 8))
          (BitVec.ofNat 64 (P.L.steps[i]'(P.steps_len ▸ hi)).bufs.length) →
      ServerMemOk P ctx sPreEx.cpu.mem →
      sPreEx.cpu.os = sCp.cpu.os →
      sPreEx.dev = sCp.dev →
      sPreEx.cpu.readReg64 Reg.x8 = SYS_IOCTL →
      sPreEx.cpu.readReg64 Reg.x0 = BitVec.ofNat 64 (4 + i) →
      sPreEx.cpu.readReg64 Reg.x1 = 0x40106448#64 →
      sPreEx.cpu.readReg64 Reg.x2 = srvBssAddr P.L (P.L.loadArgsBssOff + 256) →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 → r ≠ 15#5 →
        sPreEx.cpu.readReg64 (.gpr r) = sCp.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done sPreEx tr) :
    VaneServerStepReachesTrace target done sCp tr := by
  have hB := srvBss_bounds P; have hSlotsLe := P.L.numSlots_le; unfold MAX_SERVER_PROGRAM_SLOTS at hSlotsLe
  have hiSt : i < P.L.steps.length := P.steps_len.symm ▸ hi
  let lay := P.L.steps[i]'hiSt
  let execOff := P.L.loadArgsBssOff + 256
  let execAddr := srvBssAddr P.L execOff
  have hPay := P.L.step_payloads_at i hiSt
  have hSlotIdxEq : lay.slotIdx = i := (P.stage_plan i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hStepRdCp := srvRodata_read_stepEntry hInvCp.memOk hiSt
  have hMem1 : ServerMemOk P ctx (sCp.cpu.mem.write64 execAddr (rodataAddr lay.bufTableOff)) :=
    hInvCp.memOk.write64 _ (hInvCp.memOk.canWrite_bss (by dsimp only [execOff]; omega))
  have hMem2 : ServerMemOk P ctx ((sCp.cpu.mem.write64 execAddr (rodataAddr lay.bufTableOff)).write64
      (srvBssAddr P.L (execOff + 8)) (BitVec.ofNat 64 lay.bufs.length)) :=
    hMem1.write64 _ (hMem1.canWrite_bss (by dsimp only [execOff]; omega))
  refine ss_addImm 168 .x15 .x23 256#12 false execAddr hInvCp.running hCp_pc hInvCp.memOk
    (by rw [hInvCp.x23_eq]; exact srvBssAddr_add P.L P.L.loadArgsBssOff 256) ?_
  refine ss_ldr64 169 .x9 .x27 8#64 (rodataAddr (P.L.stepTableOff + 48 * i + 8)) (rodataAddr lay.bufTableOff)
    hInvCp.running rfl hInvCp.memOk (by simp [readReg64_writeReg64_gpr, hCp_x27, rodataAddr_add])
    hStepRdCp.2.1.2 hStepRdCp.2.1.1 ?_
  refine ss_str64 170 .x9 .x15 0#64 execAddr (rodataAddr lay.bufTableOff)
    hInvCp.running rfl hInvCp.memOk (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr]) (hInvCp.memOk.canWrite_bss (by dsimp only [execOff]; omega)) ?_
  apply srv_with_state; intro s1 hs1
  have h1_run : s1.cpu.status = .Running := by rw [hs1]; exact hInvCp.running
  have h1_mem : s1.cpu.mem = sCp.cpu.mem.write64 execAddr (rodataAddr lay.bufTableOff) := by rw [hs1]; rfl
  have h1_os : s1.cpu.os = sCp.cpu.os := by rw [hs1]; rfl
  have h1_dev : s1.dev = sCp.dev := by rw [hs1]
  have h1_memOk : ServerMemOk P ctx s1.cpu.mem := by rw [h1_mem]; exact hMem1
  have h1_x15 : s1.cpu.readReg64 Reg.x15 = execAddr := by rw [hs1]; simp [readReg64_writeReg64_gpr]
  have h1_x27 : s1.cpu.readReg64 Reg.x27 = rodataAddr (P.L.stepTableOff + 48 * i) := by
    rw [hs1]; simp [readReg64_writeReg64_gpr, hCp_x27]
  have h1_reg : ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 15#5 → s1.cpu.readReg64 (.gpr r) = sCp.cpu.readReg64 (.gpr r) := fun r h9 h15 => by
    rw [hs1]; by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9, beq_false_of_ne h15]
  refine ss_ldr64 171 .x9 .x27 16#64 (rodataAddr (P.L.stepTableOff + 48 * i + 16)) (BitVec.ofNat 64 lay.bufs.length)
    h1_run (by rw [hs1]; rfl) h1_memOk (by rw [h1_x27, rodataAddr_add])
    (srvRodata_read_stepEntry h1_memOk hiSt).2.2.1.2 (by rw [← hPay.1]; exact (srvRodata_read_stepEntry h1_memOk hiSt).2.2.1.1) ?_
  refine ss_str64 172 .x9 .x15 8#64 (srvBssAddr P.L (execOff + 8)) (BitVec.ofNat 64 lay.bufs.length)
    h1_run rfl h1_memOk (by simp [readReg64_writeReg64_gpr, h1_x15]; exact srvBssAddr_add P.L execOff 8)
    (by simp [readReg64_writeReg64_gpr]) (h1_memOk.canWrite_bss (by dsimp only [execOff]; omega)) ?_
  apply srv_with_state; intro s2 hs2
  have h2_run : s2.cpu.status = .Running := by rw [hs2]; exact h1_run
  have h2_mem : s2.cpu.mem = (sCp.cpu.mem.write64 execAddr (rodataAddr lay.bufTableOff)).write64
      (srvBssAddr P.L (execOff + 8)) (BitVec.ofNat 64 lay.bufs.length) := by rw [hs2]; simp only [setPC_mem, setMem_mem, writeReg64_mem, h1_mem]
  have h2_os : s2.cpu.os = sCp.cpu.os := (by rw [hs2]; rfl : s2.cpu.os = s1.cpu.os).trans h1_os
  have h2_dev : s2.dev = sCp.dev := (by rw [hs2] : s2.dev = s1.dev).trans h1_dev
  have h2_memOk : ServerMemOk P ctx s2.cpu.mem := by rw [h2_mem]; exact hMem2
  have h2_x15 : s2.cpu.readReg64 Reg.x15 = execAddr := by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_x15]
  have h2_x27 : s2.cpu.readReg64 Reg.x27 = rodataAddr (P.L.stepTableOff + 48 * i) := by
    rw [hs2]; simp [readReg64_writeReg64_gpr, h1_x27]
  have h2_reg : ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 15#5 → s2.cpu.readReg64 (.gpr r) = sCp.cpu.readReg64 (.gpr r) := fun r h9 h15 => by
    rw [hs2]; by_cases h31 : r = 31#5; · subst h31; rfl
    · simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9,
        Bool.false_eq_true, ↓reduceIte]; exact h1_reg r h9 h15
  refine ss_ldr64 173 .x9 .x27 0#64 (rodataAddr (P.L.stepTableOff + 48 * i)) (BitVec.ofNat 64 i)
    h2_run (by rw [hs2]; rfl) h2_memOk (by rw [h2_x27, BitVec.add_zero])
    (srvRodata_read_stepEntry h2_memOk hiSt).1.2
    ((srvRodata_read_stepEntry h2_memOk hiSt).1.1.trans (congrArg (BitVec.ofNat 64) hSlotIdxEq)) ?_
  apply srv_with_state; intro sMid hsMid
  have hMid_mem : sMid.cpu.mem = (sCp.cpu.mem.write64 execAddr (rodataAddr lay.bufTableOff)).write64
      (srvBssAddr P.L (execOff + 8)) (BitVec.ofNat 64 lay.bufs.length) := by rw [hsMid]; exact h2_mem
  refine srvExecStep_prep_regs hi hInvCp (by rw [hsMid]; exact h2_run) (by rw [hsMid]; rfl) hMid_mem
    (by rw [hMid_mem]; exact hMem2) ((by rw [hsMid]; rfl : sMid.cpu.os = s2.cpu.os).trans h2_os)
    ((by rw [hsMid] : sMid.dev = s2.dev).trans h2_dev)
    (by rw [hsMid]; simp [readReg64_writeReg64_gpr])
    (by rw [hsMid]; simp [readReg64_writeReg64_gpr, h2_x15]; rfl)
    (fun r h9 h15 => by
      rw [hsMid]; by_cases h31 : r = 31#5; · subst h31; rfl
      · simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9,
          Bool.false_eq_true, ↓reduceIte]; exact h2_reg r h9 h15)
    (fun sPreEx h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 =>
      hcont sPreEx h1 h2 (h3.trans hMid_mem) h4 h5 h6 h7 h8 h9 h10 h11)

/-- Single iteration `i < P.L.numSlots` of `step_loop` (`pcAt 150 → pcAt 150` with `i + 1`). -/
theorem srvExecStep_run {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {frame outSurfs : Array (Surface UInt16)}
    (W : SrvFrameExecWitness P frame outSurfs)
    {done : VaneState → List VaneEffect → Prop}
    {shmBase : BitVec 64} {i : Nat} (hi : i < P.L.numSlots)
    {s : VaneState} {tr : List VaneEffect}
    (hinv : ServerExecInv P ctx s P.L.numSlots shmBase)
    (hpc : s.cpu.pc = pcAt 150)
    (hx26 : s.cpu.readReg64 Reg.x26 = BitVec.ofNat 64 i)
    (hx27 : s.cpu.readReg64 Reg.x27 = rodataAddr (P.L.stepTableOff + 48 * i))
    (hBss : SrvBssStageInv P frame (W.finalStageOuts.extract 0 i) i s.cpu.mem)
    (hGaps : SrvPackedGapsZero P s.cpu.mem)
    (hcont : ∀ s' tr',
      ServerExecInv P ctx s' P.L.numSlots shmBase →
      s'.cpu.pc = pcAt 150 →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      s'.cpu.readReg64 Reg.x26 = BitVec.ofNat 64 (i + 1) →
      s'.cpu.readReg64 Reg.x27 = rodataAddr (P.L.stepTableOff + 48 * (i + 1)) →
      SrvBssStageInv P frame (W.finalStageOuts.extract 0 (i + 1)) (i + 1) s'.cpu.mem →
      SrvPackedGapsZero P s'.cpu.mem →
      (∀ off < 64, s'.cpu.mem.read8 (srvBssAddr P.L (P.L.reqBufBssOff + off)) =
        s.cpu.mem.read8 (srvBssAddr P.L (P.L.reqBufBssOff + off))) →
      shmUnchanged s s' →
      (∃ inArr, tr' = tr ++ [.ane (.aneExec (BitVec.ofNat 64 (4 + i)) inArr)]) →
      VaneServerStepReachesTrace target done s' tr') :
    VaneServerStepReachesTrace target done s tr := by
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hBndI := (srvStageBounds_mono P).1 i hi
  have hiSt : i < P.L.steps.length := P.steps_len.symm ▸ hi
  let lay := P.L.steps[i]'hiSt
  let outOff := (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).1
  let outSpan := (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).2
  let execOff := P.L.loadArgsBssOff + 256
  let execAddr := srvBssAddr P.L execOff
  have hPay := P.L.step_payloads_at i hiSt
  have hSlotIdxEq : lay.slotIdx = i := (P.stage_plan i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hStepRd := srvRodata_read_stepEntry hinv.memOk hiSt
  have hSlotsLt64 : P.L.numSlots < 2 ^ 64 := by have := P.L.numSlots_le; unfold MAX_SERVER_PROGRAM_SLOTS at this; omega
  -- 150..153
  refine ss_cmpReg 150 .x26 .x25 hinv.running hpc hinv.memOk ?_
  refine ss_bCond_false 151 .CS 0x8c#64 hinv.running rfl hinv.memOk
    (by simpa [hx26, hinv.x25_eq] using conditionHolds_cs_false hi hSlotsLt64) ?_
  refine ss_ldr64 152 .x9 .x27 24#64 (rodataAddr (P.L.stepTableOff + 48 * i + 24))
    (if lay.copyCount == 0 then 0#64 else rodataAddr lay.copyTableOff)
    hinv.running rfl hinv.memOk (by simp [hx27, rodataAddr_add]) hStepRd.2.2.2.1.2 hStepRd.2.2.2.1.1 ?_
  refine ss_ldr64 153 .x10 .x27 32#64 (rodataAddr (P.L.stepTableOff + 48 * i + 32))
    (BitVec.ofNat 64 lay.copyCount)
    hinv.running rfl hinv.memOk (by simp [readReg64_writeReg64_gpr, hx27, rodataAddr_add]) hStepRd.2.2.2.2.2 hStepRd.2.2.2.2.1 ?_
  apply srv_with_state; intro sPreCp hsPreCp
  have hPreCp_inv : ServerExecInv P ctx sPreCp P.L.numSlots shmBase :=
    serverExecInv_of_unchanged hinv (by rw [hsPreCp]; exact hinv.running) (by rw [hsPreCp]; rfl) (by rw [hsPreCp]; rfl)
      (by rw [hsPreCp]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsPreCp, readReg64_writeReg64_gpr])
  have hPreCp_mem : sPreCp.cpu.mem = s.cpu.mem := by rw [hsPreCp]; rfl
  have hPreCp_os : sPreCp.cpu.os = s.cpu.os := by rw [hsPreCp]; rfl
  have hPreCp_dev : sPreCp.dev = s.dev := by rw [hsPreCp]
  have hPreCp_x26 : sPreCp.cpu.readReg64 Reg.x26 = BitVec.ofNat 64 i := by rw [hsPreCp]; simp [readReg64_writeReg64_gpr, hx26]
  have hPreCp_x27 : sPreCp.cpu.readReg64 Reg.x27 = rodataAddr (P.L.stepTableOff + 48 * i) := by rw [hsPreCp]; simp [readReg64_writeReg64_gpr, hx27]
  rcases srvStage_copies_separated P hi with ⟨hCpSep, hCpBnd⟩
  have hCpsLt64 : lay.copies.length < 2 ^ 64 := by
    by_cases h0 : lay.copies.length = 0
    · omega
    · have hltLast : lay.copies.length - 1 < lay.copies.length := Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos
      have hElfLen : srv.elfBytes.length = P.L.seg0Len := by rw [P.L.elfBytes_eq, baBytes_length, P.L.buf_size]
      have hLast := hPay.2.2.2 (lay.copies.length - 1) hltLast
      have hL32 : (copyOpEntryBytes P.L.seg1Vaddr (lay.copies[lay.copies.length - 1]'hltLast)).length = 32 := by
        simp [copyOpEntryBytes, u64BytesLE]
      have hSeg1 : SEG0_VADDR + P.L.seg0Len ≤ P.L.seg1Vaddr := by rw [P.L.seg1Vaddr_eq]; exact alignUp_ge _ _
      have := hLast.1; rw [hL32, hElfLen] at this; omega
  refine srvCopyOuter_run srvCopyOuterSite_step (dstMin := outOff + outSpan) (by dsimp only [outOff, outSpan]; omega)
    lay.copies (tableOff := lay.copyTableOff) hCpsLt64 hPay.2.2.2 hCpSep hPreCp_inv
    (by rw [hsPreCp]; rfl)
    (fun hne => by
      rw [hsPreCp]; simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (9#5 == 10#5) = false by decide, Bool.false_eq_true, ↓reduceIte]
      have hne0 : (lay.copyCount == 0) = false := by rw [hPay.2.1]; cases hc : lay.copies with | nil => exact absurd hc hne | cons _ _ => rfl
      simp [hne0])
    (by rw [hsPreCp]; simp only [setPC_readReg64, readReg64_writeReg64_gpr]; exact congrArg (BitVec.ofNat 64) hPay.2.1) ?_
  intro sCp hInvCp hCp_pc hCp_os hCp_dev hCp_reg hCopiedCp hPresCp hShmCp
  rw [hPreCp_mem] at hCopiedCp hPresCp
  have hCp_x26 : sCp.cpu.readReg64 Reg.x26 = BitVec.ofNat 64 i :=
    (hCp_reg 26#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hPreCp_x26
  have hCp_x27 : sCp.cpu.readReg64 Reg.x27 = rodataAddr (P.L.stepTableOff + 48 * i) :=
    (hCp_reg 27#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hPreCp_x27
  -- 168..179: populate H16ExecArgs & syscall regs
  refine srvExecStep_prep_ioctl hi hInvCp hCp_pc hCp_x27 ?_
  intro sPreEx hPreEx_run hPreEx_pc hPreEx_memEq hPreEx_memOk hPreEx_os hPreEx_dev
    hPreEx_x8 hPreEx_x0 hPreEx_x1 hPreEx_x2 hPreEx_reg
  -- Prepare `step_srv_ioctl_exec` hypotheses
  rcases hInvCp.aneSlots i hi with ⟨prog, hSlotProg, hProgHwx, hProgInfo, _, hProgVer⟩
  have hStOk := W.stageOk ⟨i, hi⟩
  let m0' := (s.cpu.mem.write64 execAddr (rodataAddr lay.bufTableOff)).write64
    (srvBssAddr P.L (execOff + 8)) (BitVec.ofNat 64 lay.bufs.length)
  have hM0'Agree : ∀ off, P.L.inBaseBssOff ≤ off → off < P.L.seg1MemSz →
      m0'.read8 (srvBssAddr P.L off) = s.cpu.mem.read8 (srvBssAddr P.L off) := fun off hlo hhi => by
    dsimp only [m0']
    rw [srvRead8_write64_outside_bss _ _ (by dsimp only [execOff]; omega) hhi (by dsimp only [execOff]; omega),
        srvRead8_write64_outside_bss _ _ (by dsimp only [execOff]; omega) hhi (by dsimp only [execOff]; omega)]
  have hM2AgreeCp : ∀ off, P.L.inBaseBssOff ≤ off → off < P.L.seg1MemSz →
      sPreEx.cpu.mem.read8 (srvBssAddr P.L off) = sCp.cpu.mem.read8 (srvBssAddr P.L off) := fun off hlo hhi => by
    rw [hPreEx_memEq, srvRead8_write64_outside_bss _ _ (by omega) hhi (by omega),
        srvRead8_write64_outside_bss _ _ (by omega) hhi (by omega)]
  have hBssM0' : SrvBssStageInv P frame (W.finalStageOuts.extract 0 i) i m0' :=
    srvBssStageInv_of_agree_ge_inBase hBss fun off hlo hhi => hM0'Agree off hlo (by omega)
  have hPresM2 : ∀ off < outOff, sPreEx.cpu.mem.read8 (srvBssAddr P.L off) = m0'.read8 (srvBssAddr P.L off) := fun off hoff => by
    have hltSeg : off < P.L.seg1MemSz := by dsimp only [outOff] at hoff; omega
    by_cases hInEx0 : execOff ≤ off ∧ off < execOff + 8
    · rw [hPreEx_memEq]; dsimp only [m0']
      rw [srvRead8_write64_outside_bss (wOff := execOff + 8) _ _ (by dsimp only [execOff]; omega) hltSeg (by dsimp only [execOff] at hInEx0; omega),
          srvRead8_write64_outside_bss (wOff := execOff + 8) _ _ (by dsimp only [execOff]; omega) hltSeg (by dsimp only [execOff] at hInEx0; omega)]
      have heq : srvBssAddr P.L off = execAddr + BitVec.ofNat 64 (off - execOff) :=
        (congrArg (srvBssAddr P.L) (by omega : off = execOff + (off - execOff))).trans (srvBssAddr_add P.L execOff (off - execOff)).symm
      rw [heq, read8_write64_at _ _ _ (by omega), read8_write64_at _ _ _ (by omega)]
    · by_cases hInEx1 : execOff + 8 ≤ off ∧ off < execOff + 16
      · rw [hPreEx_memEq]; dsimp only [m0']
        have heq : srvBssAddr P.L off = srvBssAddr P.L (execOff + 8) + BitVec.ofNat 64 (off - (execOff + 8)) :=
          (congrArg (srvBssAddr P.L) (by omega : off = (execOff + 8) + (off - (execOff + 8)))).trans (srvBssAddr_add P.L (execOff + 8) (off - (execOff + 8))).symm
        rw [heq, read8_write64_at _ _ _ (by omega), read8_write64_at _ _ _ (by omega)]
      · rw [hPreEx_memEq]; dsimp only [m0']
        rw [srvRead8_write64_outside_bss _ _ (by omega) hltSeg (by dsimp only [execOff] at hInEx0 hInEx1; omega),
            srvRead8_write64_outside_bss _ _ (by omega) hltSeg (by dsimp only [execOff] at hInEx0 hInEx1; omega),
            srvRead8_write64_outside_bss _ _ (by dsimp only [execOff]; omega) hltSeg (by dsimp only [execOff] at hInEx0 hInEx1; omega),
            srvRead8_write64_outside_bss _ _ (by dsimp only [execOff]; omega) hltSeg (by dsimp only [execOff] at hInEx0 hInEx1; omega)]
        exact hPresCp off hltSeg fun cp hcp => Or.inl (by
          have h1 := (hCpBnd cp hcp).1; simp only [List.get_eq_getElem] at h1; dsimp only [outOff, outSpan] at *; omega)
  have hCopiedM2 : ∀ cp ∈ lay.copies,
      sPreEx.cpu.mem.readBytes (srvBssAddr P.L cp.dstBssOff) cp.byteLen =
        m0'.readBytes (srvBssAddr P.L cp.srcBssOff) cp.byteLen := fun cp hcp => by
    have hcb := hCpBnd cp hcp
    have hsr := CopyOpsSeparated.src_le hCpSep hcp
    have hDstEq : sPreEx.cpu.mem.readBytes (srvBssAddr P.L cp.dstBssOff) cp.byteLen =
        sCp.cpu.mem.readBytes (srvBssAddr P.L cp.dstBssOff) cp.byteLen := by
      apply readBytes_eq_of_read8; intro k hk
      rw [srvBssAddr_add]; exact hM2AgreeCp (cp.dstBssOff + k) (by dsimp only [outOff, outSpan] at *; omega) (by omega)
    have hSrcEq : m0'.readBytes (srvBssAddr P.L cp.srcBssOff) cp.byteLen =
        s.cpu.mem.readBytes (srvBssAddr P.L cp.srcBssOff) cp.byteLen := by
      apply readBytes_eq_of_read8; intro k hk
      rw [srvBssAddr_add]; exact hM0'Agree (cp.srcBssOff + k) (by omega) (by dsimp only [outOff, outSpan] at *; omega)
    rw [hDstEq, hSrcEq]; exact hCopiedCp cp hcp
  have hGapsM2 : SrvPackedGapsZero P sPreEx.cpu.mem := by
    intro j hj; dsimp only; intro off hlo hhi hout
    have hBndJ := (srvStageBounds_mono P).1 j hj
    rw [hM2AgreeCp off (by omega) (by omega)]
    by_cases hji : j = i
    · subst hji; rw [hPresCp off (by omega) hout]; exact hGaps j hj off hlo hhi hout
    · have hOutI : ∀ cp ∈ lay.copies, off < cp.dstBssOff ∨ cp.dstBssOff + cp.byteLen ≤ off := fun cp hcp => by
        have hcb := hCpBnd cp hcp; simp only [List.get_eq_getElem] at hcb
        by_cases hlt : j < i
        · have hmo := (srvStageBounds_mono P).2 j i hj hi hlt; exact Or.inl (by omega)
        · have hmo := (srvStageBounds_mono P).2 i j hi hj (by omega); exact Or.inr (by omega)
      rw [hPresCp off (by omega) hOutI]; exact hGaps j hj off hlo hhi hout
  have hMatchI := (P.stage_plan i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hBufsLen : lay.bufs.length = prog.info.surfaces.size := by
    rw [hProgInfo]; simpa [Array.length_toList] using stageSurfs_bufs_length hMatchI
  have hBufsRd := srvRodata_read_h16Buffers hPreEx_memOk hiSt
  have hBufsLt : lay.bufs.length < 2 ^ 32 := by have := (P.stage_plan i hi).2.1; rw [hBufsLen, hProgInfo]; omega
  have hPtrEq : sPreEx.cpu.mem.read64 execAddr = rodataAddr lay.bufTableOff := by
    rw [hPreEx_memEq, srvRead64_write64_disjoint_bss _ _ (by omega) (by dsimp only [execOff]; omega) (by dsimp only [execOff]; omega)]
    exact read64_write64_self _ _ _
  have hExecArgs : let ea := readH16ExecArgs sPreEx.cpu.mem execAddr
      ea.flags = 0#32 ∧ ea.count.toNat = prog.info.surfaces.size ∧
      userRangeOk ea.buffersPtr (prog.info.surfaces.size * H16_BUFFER_SIZE) = true ∧
      sPreEx.cpu.mem.canRead ea.buffersPtr (prog.info.surfaces.size * H16_BUFFER_SIZE) = true := by
    have hCntEq : sPreEx.cpu.mem.read32 (execAddr + 8#64) = BitVec.ofNat 32 lay.bufs.length := by
      rw [hPreEx_memEq, show execAddr + 8#64 = srvBssAddr P.L (execOff + 8) from srvBssAddr_add P.L execOff 8, read32_write64_lo]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_ofNat]; dsimp only [lay] at hBufsLt ⊢; omega
    have hFlgEq : sPreEx.cpu.mem.read32 (execAddr + 12#64) = 0#32 := by
      have h12 : execAddr + 12#64 = srvBssAddr P.L (execOff + 8) + 4#64 := by
        dsimp only [execAddr]; rw [show (12#64 : BitVec 64) = BitVec.ofNat 64 12 from rfl, srvBssAddr_add P.L execOff 12,
          show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, srvBssAddr_add P.L (execOff + 8) 4]
      rw [hPreEx_memEq, h12, read32_write64_hi]
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]; dsimp only [lay] at hBufsLt; omega
    unfold readH16ExecArgs; dsimp only; rw [hPtrEq, hCntEq, hFlgEq]
    exact ⟨rfl, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hBufsLt, hBufsLen],
           by simpa [← hBufsLen] using hBufsRd.1, by simpa [← hBufsLen] using hBufsRd.2.1⟩
  have hBufsPtrEq : (readH16ExecArgs sPreEx.cpu.mem execAddr).buffersPtr = rodataAddr lay.bufTableOff := by
    unfold readH16ExecArgs; dsimp only; exact hPtrEq
  rcases srvStage_exec_buffers_ok hi hPreEx_memOk hBssM0' hPresM2 hCopiedM2 hGapsM2 hStOk.2.2.2.2.2.1 with
    ⟨hChkBuf, inList, hRdIn, hArrRef⟩
  have hSchedEx : ∃ (microTr : List MicroOp) (stEnd : ConcState),
      ConcTrace prog.fps initConcState microTr stEnd ∧ allDone prog.fps.size stEnd :=
    exists_complete_concTrace (verifyHwxTasksWithFootprints_props _ _ _ _ hProgVer).2.1
  have hSlotsLe := P.L.numSlots_le; unfold MAX_SERVER_PROGRAM_SLOTS at hSlotsLe
  have hFdNonneg : ((BitVec.ofNat 64 (4 + i)).truncate 32).slt 0#32 = false := by
    have heq : (BitVec.ofNat 64 (4 + i)).truncate 32 = BitVec.ofNat 32 (4 + i) := by
      apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
    rw [heq]; simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 4 + i < 2 ^ 32 by omega), show 2 * (4 + i) < 2 ^ 32 by omega, ↓reduceIte,
      decide_eq_false_iff_not]; omega
  have hFdZE : ((BitVec.ofNat 64 (4 + i)).truncate 32).zeroExtend 64 = BitVec.ofNat 64 (4 + i) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show 4 + i < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 4 + i < 2 ^ 32 by omega)]
  have hVhHwxEq : (chain.stageHwx[i]'(P.L.numSlots_eq ▸ hi)).hwx =
      (P.vc.part.stages[i]'(P.stages_size.symm ▸ hi)).compiled.hwx := by
    have hEqSlot := chain.stageHwxEq i (P.L.numSlots_eq ▸ hi)
    simp only [P.kind_eq, unifiedChainKindSlotHwx?, Array.getElem?_eq_getElem (P.stages_size.symm ▸ hi),
      Option.map_some, Option.some.injEq] at hEqSlot
    exact hEqSlot.symm
  have hVhInfoEq : (chain.stageHwx[i]'(P.L.numSlots_eq ▸ hi)).info =
      (P.vc.part.stages[i]'(P.stages_size.symm ▸ hi)).compiled.info := by
    have h1 := (sealHwxWithTarget_parts (chain.stageHwxSealed i (P.L.numSlots_eq ▸ hi))).1
    rw [hVhHwxEq] at h1
    exact Except.ok.inj (h1.symm.trans hStOk.2.1)
  refine step_srv_ioctl_exec (idx := 180) (fd := BitVec.ofNat 64 (4 + i)) (argPtr := execAddr)
    (prog := prog) (inList := inList) hPreEx_run hPreEx_pc
    (hPreEx_pc ▸ fetch_serverStart_eq hPreEx_memOk (idx := 180) (by decide) rfl)
    hPreEx_x8
    (by rw [hPreEx_x0]; exact hFdNonneg)
    (by rw [hPreEx_x0]; exact hFdZE)
    (hPreEx_os ▸ hInvCp.aneOpen i hi)
    (by rw [hPreEx_x1]; decide)
    hPreEx_x2
    (hPreEx_dev ▸ hSlotProg)
    (srvBss_userRangeOk P.L (by dsimp only [execOff]; unfold H16_EXEC_ARGS_SIZE; omega))
    (hPreEx_memOk.canRead_bss (by dsimp only [execOff]; unfold H16_EXEC_ARGS_SIZE; omega))
    hExecArgs (by dsimp only; rw [hBufsPtrEq, hProgInfo]; exact hChkBuf)
    (by dsimp only; rw [hBufsPtrEq, hProgInfo]; exact hRdIn)
    hSchedEx ?_
  intro microTr stEnd hTrace hDone
  have hVerEq : prog.fps = W.stageFps ⟨i, hi⟩ := by
    have h1 : verifyHwxTasksWithFootprints prog.hwx prog.info true = .ok (prog.summary, prog.fps) := hProgVer
    rw [hProgHwx, hProgInfo, hVhHwxEq, hVhInfoEq] at h1
    exact congrArg Prod.snd (Except.ok.inj (h1.symm.trans hStOk.2.2.1))
  have hConcOrig : runProgramConcurrent prog.hwx prog.info (W.stageInSurfs ⟨i, hi⟩) microTr = .ok #[W.stageYHwx ⟨i, hi⟩] := by
    rw [hProgHwx, hProgInfo, hVhHwxEq, hVhInfoEq]
    exact hStOk.2.2.2.2.2.2.2.1 microTr stEnd (hVerEq ▸ hTrace) (hVerEq ▸ hDone)
  have hConcRef : runProgramConcurrent prog.hwx prog.info inList.toArray microTr = .ok #[W.stageYHwx ⟨i, hi⟩] :=
    runProgramConcurrent_of_refines prog.hwx prog.info hArrRef hConcOrig
  rcases srvStage_single_output_surface P hi with ⟨out0, hFilt0, hSpan0⟩
  have hYLen : (surfaceToBytes (W.stageYHwx ⟨i, hi⟩)).length = outSpan := by
    have hsz : (W.stageYHwx ⟨i, hi⟩).size = out0.span.toNat / 2 :=
      runProgram_singleton_output_size (hVhInfoEq ▸ hFilt0) hStOk.2.2.2.2.2.2.1
    have hmod64 := (P.stage_plan i hi).2.2.2.2.2.2.2.2.2.2.1
    simp only [List.get_eq_getElem] at hmod64
    rw [surfaceToBytes_length, hsz, hSpan0]; dsimp only [outSpan] at *; omega
  have hWrOut : writeExecOutputSurfaces sPreEx.cpu.mem
      (prog.info.surfaces.toList.zip (readH16Buffers sPreEx.cpu.mem (readH16ExecArgs sPreEx.cpu.mem execAddr).buffersPtr prog.info.surfaces.size))
      (#[W.stageYHwx ⟨i, hi⟩]).toList =
      some (sPreEx.cpu.mem.writeBytes (srvBssAddr P.L outOff) (surfaceToBytes (W.stageYHwx ⟨i, hi⟩))) := by
    rw [hBufsPtrEq, hProgInfo]; exact srvStage_write_outputs_ok hi hPreEx_memOk hYLen
  refine ⟨#[W.stageYHwx ⟨i, hi⟩], sPreEx.cpu.mem.writeBytes (srvBssAddr P.L outOff) (surfaceToBytes (W.stageYHwx ⟨i, hi⟩)),
    hConcRef, hWrOut, fun sve' _ => ?_⟩
  apply srv_with_state; intro sPostEx hsPostEx
  refine srvExecStep_post_ioctl W hi hInvCp hCp_x26 hCp_x27 hBss hPreEx_memEq hPreEx_memOk hM0'Agree hPresM2 hGapsM2 hYLen
    (by rw [hsPostEx]; simp [hPreEx_run]) (by rw [hsPostEx]; rfl) (by rw [hsPostEx]; exact hPreEx_os)
    (by rw [hsPostEx]; exact hPreEx_dev) (by rw [hsPostEx]; rfl)
    (by rw [hsPostEx]; simp [syscallRetState_readReg64])
    (fun r h0 h1 h2 h8 h9 h15 => by
      rw [hsPostEx]; by_cases h31 : r = 31#5; · subst h31; rfl
      · simp only [syscallRetState_readReg64, beq_false_of_ne h31, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
        exact hPreEx_reg r h0 h1 h2 h8 h9 h15) ?_
  intro s' tr' hinv' hpc' hos' hdev' hx26' hx27' hBss' hGaps' hReq' hShm2 hTr'
  have hShmAll : shmUnchanged s s' :=
    srv_shmUnchanged_trans hinv hInvCp hinv'
      (srv_shmUnchanged_trans hinv hPreCp_inv hInvCp
        (shmUnchanged_of_readBytes hinv hPreCp_inv (fun _ _ => by rw [hPreCp_mem])) hShmCp) hShm2
  exact hcont s' tr' hinv' hpc' (hos'.trans (hCp_os.trans hPreCp_os)) (hdev'.trans (hCp_dev.trans hPreCp_dev))
    hx26' hx27' hBss' hGaps' hReq' hShmAll ⟨inList.toArray, hTr'⟩

-- ============================================================================
-- 4. Full Frame Execution (`srvExecFrame_run`, `pcAt 148 → 202`)
-- ============================================================================

private theorem srvExecStepLoop_run {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {frame outSurfs : Array (Surface UInt16)}
    (W : SrvFrameExecWitness P frame outSurfs)
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    (rem : Nat) {i : Nat} (hsum : i + rem = P.L.numSlots)
    {s : VaneState} {tr : List VaneEffect}
    (hinv : ServerExecInv P ctx s P.L.numSlots shmBase)
    (hpc : s.cpu.pc = pcAt 150)
    (hx26 : s.cpu.readReg64 Reg.x26 = BitVec.ofNat 64 i)
    (hx27 : s.cpu.readReg64 Reg.x27 = rodataAddr (P.L.stepTableOff + 48 * i))
    (hBss : SrvBssStageInv P frame (W.finalStageOuts.extract 0 i) i s.cpu.mem)
    (hGaps : SrvPackedGapsZero P s.cpu.mem)
    (hcont : ∀ s' tr',
      ServerExecInv P ctx s' P.L.numSlots shmBase →
      s'.cpu.pc = pcAt 186 →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      SrvBssStageInv P frame W.finalStageOuts P.L.numSlots s'.cpu.mem →
      SrvPackedGapsZero P s'.cpu.mem →
      (∀ off < 64, s'.cpu.mem.read8 (srvBssAddr P.L (P.L.reqBufBssOff + off)) =
        s.cpu.mem.read8 (srvBssAddr P.L (P.L.reqBufBssOff + off))) →
      shmUnchanged s s' →
      (∃ extra, tr' = tr ++ extra ∧ extra.length = rem ∧ ∀ e ∈ extra, ∃ fd ins, e = .ane (.aneExec fd ins)) →
      VaneServerStepReachesTrace target done s' tr') :
    VaneServerStepReachesTrace target done s tr := by
  induction rem generalizing i s tr with
  | zero =>
    have hieq : i = P.L.numSlots := by omega
    subst hieq
    refine ss_cmpReg 150 .x26 .x25 hinv.running hpc hinv.memOk ?_
    refine ss_bCond_true 151 186 .CS 0x8c#64 hinv.running rfl hinv.memOk
      (by simpa [hx26, hinv.x25_eq] using conditionHolds_cs_true_self P.L.numSlots) ?_
    have hExtAll : W.finalStageOuts.extract 0 P.L.numSlots = W.finalStageOuts := by
      rw [← W.outsSz]; exact Array.extract_eq_self_iff.mpr (Or.inr ⟨rfl, Nat.le_refl _⟩)
    exact hcont _ tr (serverExecInv_of_unchanged hinv hinv.running rfl rfl rfl (fun _ _ => rfl))
      rfl rfl rfl (hExtAll ▸ hBss) hGaps (fun _ _ => rfl)
      (shmUnchanged_of_readBytes hinv (serverExecInv_of_unchanged hinv hinv.running rfl rfl rfl (fun _ _ => rfl)) (fun _ _ => rfl))
      ⟨[], by simp, rfl, fun _ h => by cases h⟩
  | succ rem' ih =>
    refine srvExecStep_run W (i := i) (by omega) hinv hpc hx26 hx27 hBss hGaps ?_
    intro s1 tr1 hinv1 hpc1 hos1 hdev1 hx26_1 hx27_1 hBss1 hGaps1 hReq1 hShm1 hTr1
    rcases hTr1 with ⟨inArr, rfl⟩
    refine ih (i := i + 1) (by omega) hinv1 hpc1 hx26_1 hx27_1 hBss1 hGaps1 ?_
    intro s' tr' hinv' hpc' hos' hdev' hBss' hGaps' hReq' hShm' hExtra'
    rcases hExtra' with ⟨extra, rfl, hExLen, hExAll⟩
    have hShmAll : shmUnchanged s s' := srv_shmUnchanged_trans hinv hinv1 hinv' hShm1 hShm'
    refine hcont s' ((tr ++ [.ane (.aneExec (BitVec.ofNat 64 (4 + i)) inArr)]) ++ extra) hinv' hpc'
      (hos'.trans hos1) (hdev'.trans hdev1) hBss' hGaps'
      (fun off hoff => (hReq' off hoff).trans (hReq1 off hoff)) hShmAll
      ⟨.ane (.aneExec (BitVec.ofNat 64 (4 + i)) inArr) :: extra, by simp [List.append_assoc], by simp [hExLen], fun e he => ?_⟩
    rcases List.mem_cons.mp he with rfl | hIn
    · exact ⟨_, _, rfl⟩
    · exact hExAll e hIn

/-- Full frame execution (`shm_in_copy_done` `pcAt 148` → `out_copy_done` `pcAt 202`):
    runs all `P.L.numSlots` ANE stages and optional multi-output gather copies, leaving
    `surfacesToBytes outSurfs` in `.bss` `[outBase, outBase + totalOutputBytes)`, preserving
    `ServerExecInv`, `SrvPackedGapsZero`, `reqBuf`, `SHM_SLOT`, `os`, and `dev`, and appending
    exactly `P.L.numSlots` `.aneExec` events. -/
theorem srvExecFrame_run {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {frame outSurfs : Array (Surface UInt16)}
    (W : SrvFrameExecWitness P frame outSurfs)
    {done : VaneState → List VaneEffect → Prop} {shmBase : BitVec 64}
    {s : VaneState} {tr : List VaneEffect}
    (hinv : ServerExecInv P ctx s P.L.numSlots shmBase)
    (hpc : s.cpu.pc = pcAt 148)
    (hInBss : ∀ gi (hgi : gi < P.vc.part.inputs.size),
      let p := P.inLayout[gi]'(P.inLayout_len ▸ hgi)
      s.cpu.mem.readBytes (srvBssAddr P.L p.1) p.2 = surfaceToBytes (frame[gi]'(W.frameSz.symm ▸ hgi)))
    (hGaps : SrvPackedGapsZero P s.cpu.mem)
    (hcont : ∀ s' tr',
      ServerExecInv P ctx s' P.L.numSlots shmBase →
      s'.cpu.pc = pcAt 202 →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      s'.cpu.mem.readBytes (srvBssAddr P.L P.L.outBaseBssOff) P.L.totalOutputBytes = surfacesToBytes outSurfs →
      SrvPackedGapsZero P s'.cpu.mem →
      (∀ off < 64, s'.cpu.mem.read8 (srvBssAddr P.L (P.L.reqBufBssOff + off)) =
        s.cpu.mem.read8 (srvBssAddr P.L (P.L.reqBufBssOff + off))) →
      shmUnchanged s s' →
      (∃ extra, tr' = tr ++ extra ∧ extra.length = P.L.numSlots ∧ ∀ e ∈ extra, ∃ fd ins, e = .ane (.aneExec fd ins)) →
      VaneServerStepReachesTrace target done s' tr') :
    VaneServerStepReachesTrace target done s tr := by
  have hB := srvBss_bounds P; have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hcfg4 := srvCfg_read64_at hinv.memOk 4 (SEG0_VADDR + P.L.stepTableOff)
  refine ss_movz 148 .x26 0#16 0 0#64 hinv.running hpc hinv.memOk ?_
  refine ss_ldr64 149 .x27 .x19 0x20#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 4)) (rodataAddr P.L.stepTableOff)
    hinv.running rfl hinv.memOk (by simp [readReg64_writeReg64_gpr, hinv.x19_eq]; unfold CFG_VADDR; decide)
    hcfg4.2 hcfg4.1 ?_
  apply srv_with_state; intro s0 hs0
  have h0_inv : ServerExecInv P ctx s0 P.L.numSlots shmBase :=
    serverExecInv_of_unchanged hinv (by rw [hs0]; exact hinv.running) (by rw [hs0]; rfl) (by rw [hs0]; rfl)
      (by rw [hs0]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs0, readReg64_writeReg64_gpr])
  have h0_mem : s0.cpu.mem = s.cpu.mem := by rw [hs0]; rfl
  have h0_os : s0.cpu.os = s.cpu.os := by rw [hs0]; rfl
  have h0_dev : s0.dev = s.dev := by rw [hs0]
  have hBss0 : SrvBssStageInv P frame (W.finalStageOuts.extract 0 0) 0 s0.cpu.mem :=
    { frameSz := W.frameSz, inputsInBss := h0_mem ▸ hInBss, prevSz := by simp, prevStages := fun _ hk => by omega }
  refine srvExecStepLoop_run W P.L.numSlots (i := 0) (by omega) h0_inv (by rw [hs0]; rfl)
    (by rw [hs0]; simp [readReg64_writeReg64_gpr]) (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    hBss0 (h0_mem ▸ hGaps) ?_
  intro sSt trSt hinvSt hpcSt hosSt hdevSt hBssSt hGapsSt hReqSt hShmSt hExtraSt
  -- 186..202: optional output gather copy loop
  have hcfg9 := srvCfg_read64_at hinvSt.memOk 9 (if P.L.outCopies.isEmpty then 0 else SEG0_VADDR + P.L.outCopyTableOff)
  have hcfg10 := srvCfg_read64_at hinvSt.memOk 10 P.L.outCopies.length
  refine ss_ldr64 186 .x9 .x19 0x48#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 9))
    (if P.L.outCopies.isEmpty then 0#64 else rodataAddr P.L.outCopyTableOff)
    hinvSt.running hpcSt hinvSt.memOk (by rw [hinvSt.x19_eq]; unfold CFG_VADDR; decide)
    hcfg9.2 (by cases hc : P.L.outCopies.isEmpty <;> simpa [hc, rodataAddr] using hcfg9.1) ?_
  refine ss_ldr64 187 .x10 .x19 0x50#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 10)) (BitVec.ofNat 64 P.L.outCopies.length)
    hinvSt.running rfl hinvSt.memOk (by simp [readReg64_writeReg64_gpr, hinvSt.x19_eq]; unfold CFG_VADDR; decide)
    hcfg10.2 hcfg10.1 ?_
  apply srv_with_state; intro sPreO hsPreO
  have hPreO_inv : ServerExecInv P ctx sPreO P.L.numSlots shmBase :=
    serverExecInv_of_unchanged hinvSt (by rw [hsPreO]; exact hinvSt.running) (by rw [hsPreO]; rfl) (by rw [hsPreO]; rfl)
      (by rw [hsPreO]) (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsPreO, readReg64_writeReg64_gpr])
  have hPreO_mem : sPreO.cpu.mem = sSt.cpu.mem := by rw [hsPreO]; rfl
  have hPreO_os : sPreO.cpu.os = s.cpu.os := (by rw [hsPreO]; rfl : sPreO.cpu.os = sSt.cpu.os).trans (hosSt.trans h0_os)
  have hPreO_dev : sPreO.dev = s.dev := (by rw [hsPreO] : sPreO.dev = sSt.dev).trans (hdevSt.trans h0_dev)
  have hOutSep : CopyOpsSeparated P.L.seg1MemSz P.afterStagesBss P.L.outCopies := by
    cases P.out_plan with
    | single _ _ hCopies _ _ _ _ _ _ _ _ _ _ => rw [hCopies]; trivial
    | gather hBaseGe hBssEq hMatch => exact (srvGather_copies_separated P hBaseGe (by omega) hMatch).1
  have hOutCpsLt64 : P.L.outCopies.length < 2 ^ 64 := by
    by_cases h0 : P.L.outCopies.length = 0
    · omega
    · have hLast := P.L.outCopyTable_at (P.L.outCopies.length - 1) (by omega)
      have hElfLen : srv.elfBytes.length = P.L.seg0Len := by rw [P.L.elfBytes_eq, baBytes_length, P.L.buf_size]
      have hL32 : (copyOpEntryBytes P.L.seg1Vaddr (P.L.outCopies[P.L.outCopies.length - 1]'(by omega))).length = 32 := by
        simp [copyOpEntryBytes, u64BytesLE]
      have hSeg1 : SEG0_VADDR + P.L.seg0Len ≤ P.L.seg1Vaddr := by rw [P.L.seg1Vaddr_eq]; exact alignUp_ge _ _
      have := hLast.1; rw [hL32, hElfLen] at this; omega
  refine srvCopyOuter_run srvCopyOuterSite_out (dstMin := P.afterStagesBss) (by omega)
    P.L.outCopies (tableOff := P.L.outCopyTableOff) hOutCpsLt64 P.L.outCopyTable_at hOutSep hPreO_inv
    (by rw [hsPreO]; rfl)
    (fun hne => by
      rw [hsPreO]; simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (9#5 == 10#5) = false by decide, Bool.false_eq_true, ↓reduceIte]
      have hne0 : P.L.outCopies.isEmpty = false := by cases hc : P.L.outCopies with | nil => exact absurd hc hne | cons _ _ => rfl
      simp [hne0])
    (by rw [hsPreO]; simp [readReg64_writeReg64_gpr]) ?_
  intro s' hinv' hpc' hos' hdev' _ hCopiedO hPresO hShmO
  rw [hPreO_mem] at hCopiedO hPresO
  have hOutBytes : s'.cpu.mem.readBytes (srvBssAddr P.L P.L.outBaseBssOff) P.L.totalOutputBytes = surfacesToBytes outSurfs := by
    cases P.out_plan with
    | single o hOuts hCopies hs hb ho hRelMod _ _ hFit hBase hTot _ =>
      have hEqMem : s'.cpu.mem.readBytes (srvBssAddr P.L P.L.outBaseBssOff) P.L.totalOutputBytes =
          sSt.cpu.mem.readBytes (srvBssAddr P.L P.L.outBaseBssOff) P.L.totalOutputBytes := by
        apply readBytes_eq_of_read8; intro k hk
        rw [srvBssAddr_add]; exact hPresO (P.L.outBaseBssOff + k) (by have := srvOutBase_bounds P; omega) (by rw [hCopies]; intro _ hc; cases hc)
      rw [hEqMem]
      exact srvCollectChainOutputs_single_readBytes hBssSt hOuts hs hb ho hRelMod hFit hBase hTot W.collectOk
    | gather _ _ hMatch =>
      exact srvCollectChainOutputs_gather_readBytes hBssSt hMatch hCopiedO W.collectOk
  have hGaps' : SrvPackedGapsZero P s'.cpu.mem := by
    intro j hj; dsimp only; intro off hlo hhi hout
    have hBndJ := (srvStageBounds_mono P).1 j hj
    rw [hPresO off (by omega) (fun cp hcp => Or.inl (by have := copyOpsSeparated_dst_ge hOutSep hcp; omega))]
    exact hGapsSt j hj off hlo hhi hout
  have hReq' : ∀ off < 64, s'.cpu.mem.read8 (srvBssAddr P.L (P.L.reqBufBssOff + off)) =
      s.cpu.mem.read8 (srvBssAddr P.L (P.L.reqBufBssOff + off)) := fun off hoff => by
    rw [hPresO _ (by omega) (fun cp hcp => Or.inl (by have := copyOpsSeparated_dst_ge hOutSep hcp; omega)),
        hReqSt off hoff, h0_mem]
  have hShmAll : shmUnchanged s s' :=
    srv_shmUnchanged_trans hinv hPreO_inv hinv'
      (srv_shmUnchanged_trans hinv hinvSt hPreO_inv
        (srv_shmUnchanged_trans hinv h0_inv hinvSt
          (shmUnchanged_of_readBytes hinv h0_inv (fun _ _ => by rw [h0_mem])) hShmSt)
        (shmUnchanged_of_readBytes hinvSt hPreO_inv (fun _ _ => by rw [hPreO_mem]))) hShmO
  exact hcont s' trSt hinv' hpc' (hos'.trans hPreO_os) (hdev'.trans hPreO_dev) hOutBytes hGaps' hReq' hShmAll hExtraSt

end Vane.Proofs.Elf.ServerExecLoops
