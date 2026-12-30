module

public import Vane.Proofs.Elf.Llm.StepRules
import all Vane.Proofs.Elf.Llm.StepRules
import Vane.Proofs.Elf.ServerStepComb
import all Vane.Proofs.Elf.Core.VaneSep
import ProofLib.IPM.Dsl

/-!
# Leaf Memory Helpers (`Vane.Proofs.Elf.LlmLeafLoopsMem`)

Shared `MemFramePreserved` frame-preservation helpers, the `memReadU16Surface` readout, and the
`fn_memzero8_spec` / `fn_memcpy8_spec` leaf specifications (`pcAt 527` / `pcAt 533`), proved via
`Vane.Proofs.Elf.Core.VaneSep` (`VaneSpec.natLoop` + `holds_write64_rawUninit_frame` + `ipm`).
Submodule of `Vane.Proofs.Elf.LlmLeafLoops`.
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
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.Core.VaneSep
open AtomSep
open AtomSep.IPM

public section

-- ============================================================================
-- 0. Shared Memory & Register Preservation Helpers
-- ============================================================================

/-- Memory frame preservation predicate across any leaf/host write sequence. -/
abbrev MemFramePreserved (m m' : Arm64.Memory) : Prop :=
  m.KeepsFrozen m' ∧
  (∀ a, m'.perm a = m.perm a) ∧
  (∀ a, m.metaReadable a = true → m'.metaReadable a = true)

theorem MemFramePreserved.refl (m : Arm64.Memory) : MemFramePreserved m m :=
  ⟨keepsFrozen_refl m, fun _ => rfl, fun _ h => h⟩

theorem MemFramePreserved.trans {m1 m2 m3 : Arm64.Memory}
    (h12 : MemFramePreserved m1 m2) (h23 : MemFramePreserved m2 m3) :
    MemFramePreserved m1 m3 :=
  ⟨keepsFrozen_trans h12.1 h23.1, fun a => (h23.2.1 a).trans (h12.2.1 a),
   fun a hm => h23.2.2 a (h12.2.2 a hm)⟩

theorem MemFramePreserved.canRead {m m' : Arm64.Memory} (hf : MemFramePreserved m m')
    {addr : BitVec 64} {n : Nat} (hr : m.canRead addr n = true) :
    m'.canRead addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih =>
    unfold Mem.canRead Mem.allPerm Mem.allMetaReadable at hr ⊢
    simp only [Bool.and_eq_true] at hr ⊢
    have hrec := ih (addr := addr + 1#64) (by unfold Mem.canRead; simp [hr.1.2, hr.2.2])
    unfold Mem.canRead at hrec; simp only [Bool.and_eq_true] at hrec
    exact ⟨⟨by rw [hf.2.1]; exact hr.1.1, hrec.1⟩, ⟨hf.2.2 _ hr.2.1, hrec.2⟩⟩

theorem MemFramePreserved.canWrite {m m' : Arm64.Memory} (hf : MemFramePreserved m m')
    {addr : BitVec 64} {n : Nat} (hw : m.canWrite addr n = true) :
    m'.canWrite addr n = true := by
  induction n generalizing addr with
  | zero => rfl
  | succ k ih =>
    unfold Mem.canWrite Mem.allPerm at hw ⊢
    simp only [Bool.and_eq_true] at hw ⊢
    exact ⟨by rw [hf.2.1]; exact hw.1, ih hw.2⟩

theorem MemFramePreserved.codeLoaded {m m' : Arm64.Memory} (hf : MemFramePreserved m m')
    (hc : LlmCodeLoaded m) : LlmCodeLoaded m' :=
  hc.of_keepsFrozen hf.1

theorem memFramePreserved_write8 {m : Arm64.Memory} {addr : BitVec 64} (b : BitVec 8)
    (hw : m.canWrite addr 1 = true) :
    MemFramePreserved m (m.write8 addr b) :=
  ⟨keepsFrozen_write8_of_canWrite m b hw, fun a => write8_perm m addr b a, fun a hm => by
    rw [write8_metaReadable_linux]; split <;> simp [hm]⟩

theorem memFramePreserved_writeBytes {m : Arm64.Memory} {addr : BitVec 64} (bs : List (BitVec 8))
    (hw : m.canWrite addr bs.length = true) :
    MemFramePreserved m (m.writeBytes addr bs) := by
  induction bs generalizing m addr with
  | nil => exact MemFramePreserved.refl m
  | cons b rest ih =>
    rcases canWrite_split hw with ⟨h0, hrest⟩
    have hf0 := memFramePreserved_write8 b h0
    exact hf0.trans (ih (hf0.canWrite hrest))

theorem memFramePreserved_write16 {m : Arm64.Memory} {addr : BitVec 64} (v : BitVec 16)
    (hw : m.canWrite addr 2 = true) :
    MemFramePreserved m (m.write16 addr v) := by
  rw [write16_eq_writeBytes_leBytes16]
  exact memFramePreserved_writeBytes (AsmCore.leBytes16 v) hw

theorem memFramePreserved_write32 {m : Arm64.Memory} {addr : BitVec 64} (v : BitVec 32)
    (hw : m.canWrite addr 4 = true) :
    MemFramePreserved m (m.write32 addr v) := by
  rw [write32_eq_writeBytes_leBytes32]
  exact memFramePreserved_writeBytes (AsmCore.leBytes32 v) hw

theorem memFramePreserved_write64 {m : Arm64.Memory} {addr : BitVec 64} (v : BitVec 64)
    (hw : m.canWrite addr 8 = true) :
    MemFramePreserved m (m.write64 addr v) := by
  rw [write64_eq_writeBytes_leBytes64]
  exact memFramePreserved_writeBytes (AsmCore.leBytes64 v) hw

theorem bv64_add_ofNat_eq (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) := by
  rw [BitVec.add_assoc, bv64_add_ofNat]

theorem bv64_add_ne_of_lt {base : BitVec 64} {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    base + BitVec.ofNat 64 a ≠ base + BitVec.ofNat 64 b := by
  intro h
  have hsub := congrArg (fun x => x - base) h
  simp only [BitVec.add_comm base, BitVec.add_sub_cancel] at hsub
  have hnat := congrArg BitVec.toNat hsub
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hnat
  exact hne hnat

theorem write64_read8_at (m : Arm64.Memory) (addr : BitVec 64) (v : BitVec 64)
    {j : Nat} (hj : j < 8) :
    (m.write64 addr v).read8 (addr + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  rw [write64_eq_writeBytes_leBytes64,
      writeBytes_read8_at (by simp [AsmCore.leBytes64]) (by simp [AsmCore.leBytes64, hj])]
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
  | _ + 8 => omega

theorem write64_zero_read8 {m : Arm64.Memory} {addr : BitVec 64} {j : Nat} (hj : j < 8) :
    (m.write64 addr 0#64).read8 (addr + BitVec.ofNat 64 j) = 0#8 := by
  rw [write64_read8_at m addr 0#64 hj]; apply BitVec.eq_of_toNat_eq; simp

theorem write64_read64_read8 {m : Arm64.Memory} {dst src : BitVec 64} {j : Nat} (hj : j < 8) :
    (m.write64 dst (m.read64 src)).read8 (dst + BitVec.ofNat 64 j) = m.read8 (src + BitVec.ofNat 64 j) := by
  rw [write64_eq_writeBytes_leBytes64,
      read64_leBytes64_of_readBytes m src (m.readBytes src 8) rfl,
      writeBytes_read8_at (by rw [readBytes_len]; omega) (by rw [readBytes_len]; exact hj),
      readBytes_getElem_eq_read8]

theorem write64_read8_disjoint (m : Arm64.Memory) (dst a : BitVec 64) (v : BitVec 64)
    (hdisj : ∀ k < 8, a ≠ dst + BitVec.ofNat 64 k) :
    (m.write64 dst v).read8 a = m.read8 a := by
  rw [write64_eq_writeBytes_leBytes64]
  exact writeBytes_read8_outside (by simpa [AsmCore.leBytes64] using hdisj)

theorem canWrite_split_add {m : Arm64.Memory} {addr : BitVec 64} {a b : Nat}
    (hw : m.canWrite addr (a + b) = true) :
    m.canWrite addr a = true ∧ m.canWrite (addr + BitVec.ofNat 64 a) b = true := by
  induction a generalizing addr with
  | zero => rw [Nat.zero_add] at hw; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact ⟨rfl, hw⟩
  | succ k ih =>
    rw [Nat.succ_add] at hw
    unfold Mem.canWrite Mem.allPerm at hw
    simp only [Bool.and_eq_true] at hw
    have hrest : m.canWrite (addr + 1#64) (k + b) = true := hw.2
    rcases ih hrest with ⟨hka, hkb⟩
    refine ⟨?_, ?_⟩
    · unfold Mem.canWrite Mem.allPerm
      simp only [Bool.and_eq_true]
      exact ⟨hw.1, hka⟩
    · rwa [bv64_add_one_add_ofNat] at hkb

theorem canRead_split_add {m : Arm64.Memory} {addr : BitVec 64} {a b : Nat}
    (hr : m.canRead addr (a + b) = true) :
    m.canRead addr a = true ∧ m.canRead (addr + BitVec.ofNat 64 a) b = true := by
  induction a generalizing addr with
  | zero => rw [Nat.zero_add] at hr; rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact ⟨rfl, hr⟩
  | succ k ih =>
    rw [Nat.succ_add] at hr
    unfold Mem.canRead Mem.allPerm Mem.allMetaReadable at hr
    simp only [Bool.and_eq_true] at hr
    have hrest : m.canRead (addr + 1#64) (k + b) = true := by
      unfold Mem.canRead; simp [hr.1.2, hr.2.2]
    rcases ih hrest with ⟨hka, hkb⟩
    refine ⟨?_, ?_⟩
    · unfold Mem.canRead at hka
      simp only [Bool.and_eq_true] at hka
      unfold Mem.canRead Mem.allPerm Mem.allMetaReadable
      simp only [Bool.and_eq_true]
      exact ⟨⟨hr.1.1, hka.1⟩, ⟨hr.2.1, hka.2⟩⟩
    · rwa [bv64_add_one_add_ofNat] at hkb

/-- View `n` consecutive little-endian FP16 halfwords starting at `ptr` as a populated
    `Machine.Surface UInt16` (`Array (Option UInt16)`). -/
def memReadU16Surface (m : Arm64.Memory) (ptr : BitVec 64) (n : Nat) : Machine.Surface UInt16 :=
  Array.ofFn (fun i : Fin n => some (UInt16.ofBitVec (m.read16 (ptr + BitVec.ofNat 64 (2 * i.val)))))

theorem memReadU16Surface_size (m : Arm64.Memory) (ptr : BitVec 64) (n : Nat) :
    (memReadU16Surface m ptr n).size = n := by
  simp [memReadU16Surface]

theorem memReadU16Surface_getElem (m : Arm64.Memory) (ptr : BitVec 64) (n i : Nat) (hi : i < n) :
    (memReadU16Surface m ptr n)[i]'(by rw [memReadU16Surface_size]; exact hi) =
      some (UInt16.ofBitVec (m.read16 (ptr + BitVec.ofNat 64 (2 * i)))) := by
  simp [memReadU16Surface]

end

-- ============================================================================
-- 1. `fn_memzero8` (`pcAt 527`) via `VaneSpec.memzero8_raw_loop` + `ipm`
-- ============================================================================

private theorem fn_memzero8_sep_spec {target : TaskStream.Target} (retPc : BitVec 64) :
    ∀ (q : Nat) (dst : BitVec 64),
      VaneSpec target
        (fun s =>
          8 * q < 2 ^ 64 ∧ s.cpu.status = .Running ∧ s.cpu.pc = pcAt 527 ∧
          LlmCodeLoaded s.cpu.mem ∧ s.cpu.readReg64 .x0 = dst ∧
          s.cpu.readReg64 .x1 = BitVec.ofNat 64 (8 * q) ∧
          s.cpu.readReg64 (.gpr 30#5) = retPc)
        (rawUninit dst (8 * q))
        (fun s s' =>
          s'.cpu.status = .Running ∧ s'.cpu.pc = retPc ∧
          MemFramePreserved s.cpu.mem s'.cpu.mem ∧
          s'.cpu.os = s.cpu.os ∧ s'.dev = s.dev ∧
          ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
        (rawObs dst (List.replicate (8 * q) 0#8)) := by
  refine VaneSpec.memzero8_raw_loop
    (LoopPre := fun k dst s =>
      s.cpu.status = .Running ∧ s.cpu.pc = pcAt 527 ∧
      LlmCodeLoaded s.cpu.mem ∧ s.cpu.readReg64 .x0 = dst ∧
      s.cpu.readReg64 .x1 = BitVec.ofNat 64 (8 * k) ∧
      s.cpu.readReg64 (.gpr 30#5) = retPc)
    (LoopPost := fun s s' =>
      s'.cpu.status = .Running ∧ s'.cpu.pc = retPc ∧
      MemFramePreserved s.cpu.mem s'.cpu.mem ∧
      s'.cpu.os = s.cpu.os ∧ s'.dev = s.dev ∧
      ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (StepPost := fun k dst s s1 =>
      s1.cpu.status = .Running ∧ s1.cpu.pc = pcAt 527 ∧
      LlmCodeLoaded s1.cpu.mem ∧ MemFramePreserved s.cpu.mem s1.cpu.mem ∧
      s1.cpu.readReg64 .x0 = dst + 8#64 ∧
      s1.cpu.readReg64 .x1 = BitVec.ofNat 64 (8 * k) ∧
      s1.cpu.readReg64 (.gpr 30#5) = retPc ∧
      s1.cpu.os = s.cpu.os ∧ s1.dev = s.dev ∧
      ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    ?_ ?_ ?_ ?_
  · intro done s tr dst ⟨hrun, hpc, hcode, _, hx1, hlr⟩ hcont
    refine ls_cbz_true 527 532 .x1 0x14#64 hrun hpc hcode (by simpa using hx1) ?_
    refine ls_ret 532 retPc (by simp [hrun]) rfl hcode (by simp [hlr]) ?_
    exact hcont _ ⟨by simp [hrun], rfl, MemFramePreserved.refl _, rfl, rfl, fun _ _ _ => rfl⟩ rfl rfl
  · intro done s tr k dst hqLt ⟨hrun, hpc, hcode, hx0, hx1, hlr⟩ hcw8 hcont
    have hne : BitVec.ofNat 64 (8 * (k + 1)) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqLt] at this; omega
    refine ls_cbz_false 527 .x1 0x14#64 hrun hpc hcode (by rw [hx1]; exact hne) ?_
    refine ls_str64 528 .xzr .x0 0#64 dst 0#64 (by simp [hrun]) rfl hcode
      (by rw [setPC_readReg64, hx0, BitVec.add_zero]) rfl hcw8 ?_
    have hf1 := memFramePreserved_write64 (m := s.cpu.mem) (addr := dst) 0#64 hcw8
    have hcode1 := hf1.codeLoaded hcode
    refine ls_addImm 529 .x0 .x0 8#12 false (dst + 8#64) (by simp [hrun]) rfl hcode1
      (by simp only [setPC_readReg64, setMem_readReg64, hx0]; rfl) ?_
    refine ls_subImm 530 .x1 .x1 8#12 false (BitVec.ofNat 64 (8 * k)) (by simp [hrun]) rfl hcode1
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            show (1#5 == 31#5) = false by decide, show (1#5 == 0#5) = false by decide,
            Bool.false_eq_true, ↓reduceIte, setMem_readReg64, hx1,
            show BitVec.zeroExtend 64 8#12 = BitVec.ofNat 64 8 from rfl]
          rw [bv64_sub_ofNat (by omega) hqLt]; congr 1) ?_
    refine ls_b 531 527 0xfffffffffffffff0#64 (by simp [hrun]) rfl hcode1 ?_
    apply srv_with_state; intro s1 hs1
    exact hcont s1
      ⟨by rw [hs1]; simp [hrun], by rw [hs1]; rfl, by rw [hs1]; exact hcode1,
       by rw [hs1]; exact hf1,
       by rw [hs1]; simp [readReg64_writeReg64_gpr],
       by rw [hs1]; simp [readReg64_writeReg64_gpr],
       by rw [hs1]; simp [readReg64_writeReg64_gpr, hlr],
       by rw [hs1]; rfl, by rw [hs1],
       fun r hr0 hr1 => by
         rw [hs1]; by_cases h31 : r = 31#5
         · subst h31; rfl
         · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne hr0, beq_false_of_ne hr1]⟩
      (by rw [hs1]; rfl) (by rw [hs1])
  · intro _ _ _ _ _ hsp
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1⟩
  · intro _ _ _ _ _ _ hsp hp
    exact ⟨hp.1, hp.2.1, hsp.2.2.2.1.trans hp.2.2.1,
      hp.2.2.2.1.trans hsp.2.2.2.2.2.2.2.1, hp.2.2.2.2.1.trans hsp.2.2.2.2.2.2.2.2.1,
      fun r hr0 hr1 => (hp.2.2.2.2.2 r hr0 hr1).trans (hsp.2.2.2.2.2.2.2.2.2 r hr0 hr1)⟩

public section

/-- Exact specification of `fn_memzero8` (`pcAt 527`): zeroes `8 * q` bytes at `[dst, dst + 8 * q)`,
    preserving outside memory, `os`, `dev`, `MemFramePreserved`, and all registers except `x0, x1`. -/
theorem fn_memzero8_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (q : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {dst retPc : BitVec 64},
      8 * q < 2 ^ 64 →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 527 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x0 = dst →
      s.cpu.readReg64 .x1 = BitVec.ofNat 64 (8 * q) →
      s.cpu.readReg64 (.gpr 30#5) = retPc →
      s.cpu.mem.canWrite dst (8 * q) = true →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = retPc →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ j < 8 * q, s'.cpu.mem.read8 (dst + BitVec.ofNat 64 j) = 0#8) →
        (∀ a, (∀ j < 8 * q, a ≠ dst + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  intro s tr dst retPc hqLt hrun hpc hcode hx0 hx1 hlr hcw hcont
  refine fn_memzero8_sep_spec retPc q dst done s tr
    (IpmLogic.sepConj (obsOutside dst (8 * q) s.cpu.mem) (devOwn s.dev))
    ⟨hqLt, hrun, hpc, hcode, hx0, hx1, hlr⟩
    (holds_rawUninit_with_obsOutside (by omega) hcw)
    fun s' ⟨hrun', hpc', hf', hos', hdev', hreg'⟩ hpost => ?_
  have hzero : ∀ j < 8 * q, s'.cpu.mem.read8 (dst + BitVec.ofNat 64 j) = 0#8 := fun j hj => by
    have h1 := holds_rawObs_read8_at hpost j (by simp [hj])
    simpa using h1
  have hout : ∀ a, (∀ j < 8 * q, a ≠ dst + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a :=
    holds_obsOutside (R := devOwn s.dev)
      (holds_entails hpost (by ipm enter as [_, [hOut, hDev]]; ipm frame))
  exact hcont s' hrun' hpc' hf' hzero hout hos' hdev' hreg'

end

-- ============================================================================
-- 2. `fn_memcpy8` (`pcAt 533`) via `VaneSpec.copy8_raw_loop` + `ipm`
-- ============================================================================

private theorem fn_memcpy8_sep_spec {target : TaskStream.Target} (retPc : BitVec 64) :
    ∀ (q : Nat) (dst src : BitVec 64) (srcBs : List (BitVec 8)),
      VaneSpec target
        (fun s =>
          8 * q < 2 ^ 64 ∧ srcBs.length = 8 * q ∧
          s.cpu.status = .Running ∧ s.cpu.pc = pcAt 533 ∧
          LlmCodeLoaded s.cpu.mem ∧ s.cpu.readReg64 .x0 = dst ∧
          s.cpu.readReg64 .x1 = src ∧ s.cpu.readReg64 .x2 = BitVec.ofNat 64 (8 * q) ∧
          s.cpu.readReg64 (.gpr 30#5) = retPc)
        (IpmLogic.sepConj (rawUninit dst (8 * q)) (rawPtsTo src .discarded srcBs))
        (fun s s' =>
          s'.cpu.status = .Running ∧ s'.cpu.pc = retPc ∧
          MemFramePreserved s.cpu.mem s'.cpu.mem ∧
          s'.cpu.os = s.cpu.os ∧ s'.dev = s.dev ∧
          ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 9#5 →
            s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
        (IpmLogic.sepConj (rawObs dst srcBs) (rawPtsTo src .discarded srcBs)) := by
  refine VaneSpec.copy8_raw_loop
    (LoopPre := fun k dst src s =>
      s.cpu.status = .Running ∧ s.cpu.pc = pcAt 533 ∧
      LlmCodeLoaded s.cpu.mem ∧ s.cpu.readReg64 .x0 = dst ∧
      s.cpu.readReg64 .x1 = src ∧ s.cpu.readReg64 .x2 = BitVec.ofNat 64 (8 * k) ∧
      s.cpu.readReg64 (.gpr 30#5) = retPc)
    (LoopPost := fun s s' =>
      s'.cpu.status = .Running ∧ s'.cpu.pc = retPc ∧
      MemFramePreserved s.cpu.mem s'.cpu.mem ∧
      s'.cpu.os = s.cpu.os ∧ s'.dev = s.dev ∧
      ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 9#5 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (StepPost := fun k dst src s s1 =>
      s1.cpu.status = .Running ∧ s1.cpu.pc = pcAt 533 ∧
      LlmCodeLoaded s1.cpu.mem ∧ MemFramePreserved s.cpu.mem s1.cpu.mem ∧
      s1.cpu.readReg64 .x0 = dst + 8#64 ∧
      s1.cpu.readReg64 .x1 = src + 8#64 ∧
      s1.cpu.readReg64 .x2 = BitVec.ofNat 64 (8 * k) ∧
      s1.cpu.readReg64 (.gpr 30#5) = retPc ∧
      s1.cpu.os = s.cpu.os ∧ s1.dev = s.dev ∧
      ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 9#5 →
        s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    ?_ ?_ ?_ ?_
  · intro done s tr dst src ⟨hrun, hpc, hcode, _, _, hx2, hlr⟩ hcont
    refine ls_cbz_true 533 540 .x2 0x1c#64 hrun hpc hcode (by simpa using hx2) ?_
    refine ls_ret 540 retPc (by simp [hrun]) rfl hcode (by simp [hlr]) ?_
    exact hcont _ ⟨by simp [hrun], rfl, MemFramePreserved.refl _, rfl, rfl, fun _ _ _ _ _ => rfl⟩ rfl rfl
  · intro done s tr k dst src hqLt ⟨hrun, hpc, hcode, hx0, hx1, hx2, hlr⟩ hcr8 hcw8 hcont
    have hne : BitVec.ofNat 64 (8 * (k + 1)) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqLt] at this; omega
    refine ls_cbz_false 533 .x2 0x1c#64 hrun hpc hcode (by rw [hx2]; exact hne) ?_
    refine ls_ldr64 534 .x9 .x1 0#64 src (s.cpu.mem.read64 src) (by simp [hrun]) rfl hcode
      (by rw [setPC_readReg64, hx1, BitVec.add_zero]) hcr8 rfl ?_
    refine ls_str64 535 .x9 .x0 0#64 dst (s.cpu.mem.read64 src) (by simp [hrun]) rfl hcode
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr, show (0#5 == 31#5) = false by decide,
            show (0#5 == 9#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hx0]; exact BitVec.add_zero _)
      (by simp [readReg64_writeReg64_gpr]) hcw8 ?_
    have hf1 := memFramePreserved_write64 (m := s.cpu.mem) (addr := dst) (s.cpu.mem.read64 src) hcw8
    have hcode1 := hf1.codeLoaded hcode
    refine ls_addImm 536 .x0 .x0 8#12 false (dst + 8#64) (by simp [hrun]) rfl hcode1
      (by simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr,
            show (0#5 == 31#5) = false by decide, show (0#5 == 9#5) = false by decide,
            Bool.false_eq_true, ↓reduceIte, hx0]; rfl) ?_
    refine ls_addImm 537 .x1 .x1 8#12 false (src + 8#64) (by simp [hrun]) rfl hcode1
      (by simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr,
            show (1#5 == 31#5) = false by decide, show (1#5 == 0#5) = false by decide,
            show (1#5 == 9#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hx1]; rfl) ?_
    refine ls_subImm 538 .x2 .x2 8#12 false (BitVec.ofNat 64 (8 * k)) (by simp [hrun]) rfl hcode1
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            show (2#5 == 31#5) = false by decide,
            show (2#5 == 1#5) = false by decide, show (2#5 == 0#5) = false by decide,
            show (2#5 == 9#5) = false by decide, Bool.false_eq_true, ↓reduceIte, setMem_readReg64, hx2,
            show BitVec.zeroExtend 64 8#12 = BitVec.ofNat 64 8 from rfl]
          rw [bv64_sub_ofNat (by omega) hqLt]; congr 1) ?_
    refine ls_b 539 533 0xffffffffffffffe8#64 (by simp [hrun]) rfl hcode1 ?_
    apply srv_with_state; intro s1 hs1
    exact hcont s1
      ⟨by rw [hs1]; simp [hrun], by rw [hs1]; rfl, by rw [hs1]; exact hcode1,
       by rw [hs1]; exact hf1,
       by rw [hs1]; simp [readReg64_writeReg64_gpr],
       by rw [hs1]; simp [readReg64_writeReg64_gpr],
       by rw [hs1]; simp [readReg64_writeReg64_gpr],
       by rw [hs1]; simp [readReg64_writeReg64_gpr, hlr],
       by rw [hs1]; rfl, by rw [hs1],
       fun r hr0 hr1 hr2 hr9 => by
         rw [hs1]; by_cases h31 : r = 31#5
         · subst h31; rfl
         · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne hr0,
             beq_false_of_ne hr1, beq_false_of_ne hr2, beq_false_of_ne hr9]⟩
      (by rw [hs1]; rfl) (by rw [hs1])
  · intro _ _ _ _ _ _ hsp
    exact ⟨hsp.1, hsp.2.1, hsp.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2.1, hsp.2.2.2.2.2.2.2.1⟩
  · intro _ _ _ _ _ _ _ hsp hp
    exact ⟨hp.1, hp.2.1, hsp.2.2.2.1.trans hp.2.2.1,
      hp.2.2.2.1.trans hsp.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.1.trans hsp.2.2.2.2.2.2.2.2.2.1,
      fun r hr0 hr1 hr2 hr9 =>
        (hp.2.2.2.2.2 r hr0 hr1 hr2 hr9).trans (hsp.2.2.2.2.2.2.2.2.2.2 r hr0 hr1 hr2 hr9)⟩

public section

/-- Exact specification of `fn_memcpy8` (`pcAt 533`): copies `8 * q` bytes from `src` to disjoint
    `dst`, preserving outside memory, `os`, `dev`, `MemFramePreserved`, and all registers except
    `x0, x1, x2, x9`. -/
theorem fn_memcpy8_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (q : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {dst src retPc : BitVec 64},
      8 * q < 2 ^ 64 →
      (∀ i < 8 * q, ∀ j < 8 * q, dst + BitVec.ofNat 64 i ≠ src + BitVec.ofNat 64 j) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 533 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x0 = dst →
      s.cpu.readReg64 .x1 = src →
      s.cpu.readReg64 .x2 = BitVec.ofNat 64 (8 * q) →
      s.cpu.readReg64 (.gpr 30#5) = retPc →
      s.cpu.mem.canWrite dst (8 * q) = true →
      s.cpu.mem.canRead src (8 * q) = true →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = retPc →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ j < 8 * q, s'.cpu.mem.read8 (dst + BitVec.ofNat 64 j) = s.cpu.mem.read8 (src + BitVec.ofNat 64 j)) →
        (∀ a, (∀ j < 8 * q, a ≠ dst + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 9#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  intro s tr dst src retPc hqLt hdisj hrun hpc hcode hx0 hx1 hx2 hlr hcw hcr hcont
  let srcBs := s.cpu.mem.readBytes src (8 * q)
  have hsrcLen : srcBs.length = 8 * q := readBytes_len s.cpu.mem src (8 * q)
  have hinit : (IpmLogic.sepConj
      (IpmLogic.sepConj (rawUninit dst (8 * q)) (rawPtsTo src .discarded srcBs))
      (IpmLogic.sepConj (obsOutside dst (8 * q) s.cpu.mem) (devOwn s.dev))).holds s :=
    holds_entails (holds_rawCopy_with_obsOutside (by omega) hcw hcr hdisj) (by
      ipm enter as [hDst, [hSrc, [hOut, hDev]]]
      ipm frame)
  refine fn_memcpy8_sep_spec retPc q dst src srcBs done s tr
    (IpmLogic.sepConj (obsOutside dst (8 * q) s.cpu.mem) (devOwn s.dev))
    ⟨hqLt, hsrcLen, hrun, hpc, hcode, hx0, hx1, hx2, hlr⟩ hinit
    fun s' ⟨hrun', hpc', hf', hos', hdev', hreg'⟩ hpost => ?_
  have hcopy : ∀ j < 8 * q, s'.cpu.mem.read8 (dst + BitVec.ofNat 64 j) = s.cpu.mem.read8 (src + BitVec.ofNat 64 j) :=
    fun j hj => by
      have h1 := holds_rawObs_read8_at (addr := dst) (bs := srcBs) (R := IpmLogic.emp)
        (holds_entails hpost (by ipm enter as [[hDst, _], _]; ipm frame)) j (by rw [hsrcLen]; exact hj)
      rw [h1, readBytes_getElem_eq_read8]
  have hout : ∀ a, (∀ j < 8 * q, a ≠ dst + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a :=
    holds_obsOutside (R := devOwn s.dev)
      (holds_entails hpost (by ipm enter as [_, [hOut, hDev]]; ipm frame))
  exact hcont s' hrun' hpc' hf' hcopy hout hos' hdev' hreg'

end

end Vane.Proofs.Elf.LlmLeafLoops
