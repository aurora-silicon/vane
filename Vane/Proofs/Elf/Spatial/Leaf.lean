module

public import Vane.Proofs.Elf.Spatial.Decode
public import Vane.Proofs.Elf.Llm.LeafLoopsMem
import all Vane.Proofs.Elf.Spatial.Decode
import all Vane.Proofs.Elf.Core.Decode
import all Vane.Proofs.Elf.Core.Plan
import Vane.Proofs.Elf.ServerStepComb

public section

/-!
# Spatially Tiled `VaneServer` Leaf Subroutine Proofs (`Vane.Proofs.Elf.SpatialServerLeaf`)

Proves exact register/memory specifications for all three pure leaf subroutines in
`Vane.Elf.spatialServerStartAsmItems`:
1. `sp_memzero8_spec` (`fn_memzero8`, `pcAt 257..262`)
2. `sp_memcpy8_spec` (`fn_memcpy8`, `pcAt 263..270`)
3. `sp_rect_copy_u16_spec` (`fn_rect_copy_u16`, `pcAt 271..294`), built bottom-up from
   `sp_rect_col_loop_spec` (`279 → 286`) and `sp_rect_row_loop_spec` (`275 → 290`).
-/

namespace Vane.Proofs.Elf.SpatialServerLeaf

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
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.SpatialServerDecode

-- ============================================================================
-- 0. `write16` / `read16` Byte-Level Helpers
-- ============================================================================

theorem MemFramePreserved.spCodeLoaded {m m' : Arm64.Memory} (hf : MemFramePreserved m m')
    (hc : SpCodeLoaded m) : SpCodeLoaded m' :=
  hc.of_keepsFrozen hf.1

theorem write16_read8_at (m : Arm64.Memory) (addr : BitVec 64) (v : BitVec 16)
    {j : Nat} (hj : j < 2) :
    (m.write16 addr v).read8 (addr + BitVec.ofNat 64 j) = v.extractLsb' (8 * j) 8 := by
  have hne : addr + BitVec.ofNat 64 0 ≠ addr + BitVec.ofNat 64 1 :=
    bv64_add_ne_of_lt (by omega) (by omega) (by omega)
  unfold Mem.write16
  match j with
  | 0 => rw [write8_read8_ne _ hne, write8_read8_self]
  | 1 => exact write8_read8_self _ _ _
  | _ + 2 => omega

theorem write16_read16_read8 {m : Arm64.Memory} {dst src : BitVec 64} {j : Nat} (hj : j < 2) :
    (m.write16 dst (m.read16 src)).read8 (dst + BitVec.ofNat 64 j) = m.read8 (src + BitVec.ofNat 64 j) := by
  rw [write16_read8_at m dst (m.read16 src) hj]; unfold Mem.read16
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  match j with
  | 0 => simp [hi]
  | 1 => simp [hi, show ¬ (8 + i < 8) by omega]
  | _ + 2 => omega

theorem write16_read8_disjoint (m : Arm64.Memory) (dst a : BitVec 64) (v : BitVec 16)
    (hdisj : ∀ k < 2, a ≠ dst + BitVec.ofNat 64 k) :
    (m.write16 dst v).read8 a = m.read8 a := by
  unfold Mem.write16
  rw [write8_read8_ne _ (hdisj 1 (by omega)), write8_read8_ne _ (hdisj 0 (by omega))]

theorem truncate16_zeroExtend64 (v : BitVec 16) : (v.zeroExtend 64).truncate 16 = v := by
  apply BitVec.eq_of_toNat_eq; simp

-- ============================================================================
-- 1. `fn_memzero8` (`pcAt 257`)
-- ============================================================================

/-- Exact specification of `fn_memzero8` (`pcAt 257..262`): zeroes `8 * q` bytes at `[dst, dst + 8 * q)`,
    preserving outside memory, `os`, `dev`, `MemFramePreserved`, and all registers except `x0, x1`. -/
theorem sp_memzero8_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (q : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {dst retPc : BitVec 64},
      8 * q < 2 ^ 64 →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 257 →
      SpCodeLoaded s.cpu.mem →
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
  induction q with
  | zero =>
    intro s tr dst retPc _ hrun hpc hcode hx0 hx1 hlr _ hcont
    refine sp_cbz_true 257 262 .x1 0x14#64 hrun hpc hcode (by simpa using hx1) ?_
    refine sp_ret 262 retPc (by simp [hrun]) rfl hcode (by simp [hlr]) ?_
    exact hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun j hj => by omega) (fun _ _ => rfl) rfl rfl (fun _ _ _ => rfl)
  | succ q' ih =>
    intro s tr dst retPc hqLt hrun hpc hcode hx0 hx1 hlr hcw hcont
    have hne : BitVec.ofNat 64 (8 * (q' + 1)) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqLt] at this; omega
    have hcwSplit : s.cpu.mem.canWrite dst 8 = true ∧ s.cpu.mem.canWrite (dst + 8#64) (8 * q') = true := by
      have h := canWrite_split_add (a := 8) (b := 8 * q') (by simpa [Nat.mul_add, Nat.add_comm] using hcw)
      exact ⟨h.1, by simpa using h.2⟩
    refine sp_cbz_false 257 .x1 0x14#64 hrun hpc hcode (by rw [hx1]; exact hne) ?_
    refine sp_str64 258 .xzr .x0 0#64 dst 0#64 (by simp [hrun]) rfl hcode
      (by simp [hx0]) rfl hcwSplit.1 ?_
    have hf1 := memFramePreserved_write64 (m := s.cpu.mem) (addr := dst) 0#64 hcwSplit.1
    have hcode1 := hcode.of_keepsFrozen hf1.1
    refine sp_addImm 259 .x0 .x0 8#12 false (dst + 8#64) (by simp [hrun]) rfl hcode1
      (by simp [hx0]) ?_
    refine sp_subImm 260 .x1 .x1 8#12 false (BitVec.ofNat 64 (8 * q')) (by simp [hrun]) rfl hcode1
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            show (1#5 == 31#5) = false by decide, show (1#5 == 0#5) = false by decide,
            Bool.false_eq_true, ↓reduceIte, setMem_readReg64, hx1,
            show BitVec.zeroExtend 64 8#12 = BitVec.ofNat 64 8 from rfl]
          rw [bv64_sub_ofNat (by omega) hqLt]; congr 1) ?_
    refine sp_b 261 257 0xfffffffffffffff0#64 (by simp [hrun]) rfl hcode1 ?_
    apply srv_with_state; intro s1 hs1
    have hs1_mem : s1.cpu.mem = s.cpu.mem.write64 dst 0#64 := by rw [hs1]; rfl
    refine ih (s := s1) (dst := dst + 8#64) (retPc := retPc) (by omega)
      (by rw [hs1]; simp [hrun]) (by rw [hs1]; rfl) (hs1_mem ▸ hcode1)
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr, hlr])
      (by rw [hs1_mem]; exact hf1.canWrite hcwSplit.2) ?_
    intro s' hrun' hpc' hf' hzero' hout' hos' hdev' hreg'
    refine hcont s' hrun' hpc' (hf1.trans (hs1_mem ▸ hf')) ?_ ?_ (hos'.trans (by rw [hs1]; rfl))
      (hdev'.trans (by rw [hs1])) ?_
    · intro j hj
      by_cases hj8 : j < 8
      · rw [hout' (dst + BitVec.ofNat 64 j) (fun k hk heq => by
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq] at heq
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega) heq), hs1_mem]
        exact write64_zero_read8 hj8
      · have haddr : dst + BitVec.ofNat 64 j = dst + 8#64 + BitVec.ofNat 64 (j - 8) := by
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq]; congr 2; omega
        rw [haddr]; exact hzero' (j - 8) (by omega)
    · intro a ha
      rw [hout' a (fun k hk heq => by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq] at heq
        exact ha (8 + k) (by omega) heq), hs1_mem]
      exact write64_read8_disjoint s.cpu.mem dst a 0#64 (fun k hk => ha k (by omega))
    · intro r hr0 hr1
      rw [hreg' r hr0 hr1, hs1]
      by_cases h31 : r = 31#5
      · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne hr0, beq_false_of_ne hr1]

-- ============================================================================
-- 2. `fn_memcpy8` (`pcAt 263`)
-- ============================================================================

/-- Exact specification of `fn_memcpy8` (`pcAt 263..270`): copies `8 * q` bytes from `src` to
    disjoint `dst`, preserving outside memory, `os`, `dev`, `MemFramePreserved`, and all registers
    except `x0..x3`. -/
theorem sp_memcpy8_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (q : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {dst src retPc : BitVec 64},
      8 * q < 2 ^ 64 →
      (∀ i < 8 * q, ∀ j < 8 * q, dst + BitVec.ofNat 64 i ≠ src + BitVec.ofNat 64 j) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 263 →
      SpCodeLoaded s.cpu.mem →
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
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction q with
  | zero =>
    intro s tr dst src retPc _ _ hrun hpc hcode hx0 hx1 hx2 hlr _ _ hcont
    refine sp_cbz_true 263 270 .x2 0x1c#64 hrun hpc hcode (by simpa using hx2) ?_
    refine sp_ret 270 retPc (by simp [hrun]) rfl hcode (by simp [hlr]) ?_
    exact hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun j hj => by omega) (fun _ _ => rfl) rfl rfl (fun _ _ _ _ _ => rfl)
  | succ q' ih =>
    intro s tr dst src retPc hqLt hdisj hrun hpc hcode hx0 hx1 hx2 hlr hcw hcr hcont
    have hne : BitVec.ofNat 64 (8 * (q' + 1)) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hqLt] at this; omega
    have hcwSplit : s.cpu.mem.canWrite dst 8 = true ∧ s.cpu.mem.canWrite (dst + 8#64) (8 * q') = true := by
      have h := canWrite_split_add (a := 8) (b := 8 * q') (by simpa [Nat.mul_add, Nat.add_comm] using hcw)
      exact ⟨h.1, by simpa using h.2⟩
    have hcrSplit : s.cpu.mem.canRead src 8 = true ∧ s.cpu.mem.canRead (src + 8#64) (8 * q') = true := by
      have h := canRead_split_add (a := 8) (b := 8 * q') (by simpa [Nat.mul_add, Nat.add_comm] using hcr)
      exact ⟨h.1, by simpa using h.2⟩
    refine sp_cbz_false 263 .x2 0x1c#64 hrun hpc hcode (by rw [hx2]; exact hne) ?_
    refine sp_ldr64 264 .x3 .x1 0#64 src (s.cpu.mem.read64 src) (by simp [hrun]) rfl hcode
      (by simp [hx1]) hcrSplit.1 rfl ?_
    refine sp_str64 265 .x3 .x0 0#64 dst (s.cpu.mem.read64 src) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx0]) (by simp [readReg64_writeReg64_gpr]) hcwSplit.1 ?_
    have hf1 := memFramePreserved_write64 (m := s.cpu.mem) (addr := dst) (s.cpu.mem.read64 src) hcwSplit.1
    have hcode1 := hcode.of_keepsFrozen hf1.1
    refine sp_addImm 266 .x0 .x0 8#12 false (dst + 8#64) (by simp [hrun]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr, hx0]) ?_
    refine sp_addImm 267 .x1 .x1 8#12 false (src + 8#64) (by simp [hrun]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr, hx1]) ?_
    refine sp_subImm 268 .x2 .x2 8#12 false (BitVec.ofNat 64 (8 * q')) (by simp [hrun]) rfl hcode1
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            show (2#5 == 31#5) = false by decide, show (2#5 == 1#5) = false by decide,
            show (2#5 == 0#5) = false by decide, show (2#5 == 3#5) = false by decide,
            Bool.false_eq_true, ↓reduceIte, setMem_readReg64, hx2,
            show BitVec.zeroExtend 64 8#12 = BitVec.ofNat 64 8 from rfl]
          rw [bv64_sub_ofNat (by omega) hqLt]; congr 1) ?_
    refine sp_b 269 263 0xffffffffffffffe8#64 (by simp [hrun]) rfl hcode1 ?_
    apply srv_with_state; intro s1 hs1
    have hs1_mem : s1.cpu.mem = s.cpu.mem.write64 dst (s.cpu.mem.read64 src) := by rw [hs1]; rfl
    refine ih (s := s1) (dst := dst + 8#64) (src := src + 8#64) (retPc := retPc) (by omega)
      (fun i hi j hj heq => by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq, bv64_add_ofNat_eq] at heq
        exact hdisj (8 + i) (by omega) (8 + j) (by omega) heq)
      (by rw [hs1]; simp [hrun]) (by rw [hs1]; rfl) (hs1_mem ▸ hcode1)
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr, hlr])
      (by rw [hs1_mem]; exact hf1.canWrite hcwSplit.2)
      (by rw [hs1_mem]; exact hf1.canRead hcrSplit.2) ?_
    intro s' hrun' hpc' hf' hcopy' hout' hos' hdev' hreg'
    refine hcont s' hrun' hpc' (hf1.trans (hs1_mem ▸ hf')) ?_ ?_ (hos'.trans (by rw [hs1]; rfl))
      (hdev'.trans (by rw [hs1])) ?_
    · intro j hj
      by_cases hj8 : j < 8
      · rw [hout' (dst + BitVec.ofNat 64 j) (fun k hk heq => by
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq] at heq
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega) heq), hs1_mem]
        exact write64_read64_read8 hj8
      · have hdst : dst + BitVec.ofNat 64 j = dst + 8#64 + BitVec.ofNat 64 (j - 8) := by
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq]; congr 2; omega
        have hsrc : src + BitVec.ofNat 64 j = src + 8#64 + BitVec.ofNat 64 (j - 8) := by
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq]; congr 2; omega
        rw [hdst, hcopy' (j - 8) (by omega), ← hsrc, hs1_mem]
        exact write64_read8_disjoint s.cpu.mem dst (src + BitVec.ofNat 64 j) _
          (fun k hk heq => hdisj k (by omega) j hj heq.symm)
    · intro a ha
      rw [hout' a (fun k hk heq => by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq] at heq
        exact ha (8 + k) (by omega) heq), hs1_mem]
      exact write64_read8_disjoint s.cpu.mem dst a _ (fun k hk => ha k (by omega))
    · intro r hr0 hr1 hr2 hr3
      rw [hreg' r hr0 hr1 hr2 hr3, hs1]
      by_cases h31 : r = 31#5
      · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne hr0,
          beq_false_of_ne hr1, beq_false_of_ne hr2, beq_false_of_ne hr3]

-- ============================================================================
-- 3. `fn_rect_copy_u16` (`pcAt 271..294`)
-- ============================================================================

/-- Inner column loop (`pcAt 279 → pcAt 286`): copies `2 * cols` bytes via `ldrh`/`strh`. -/
theorem sp_rect_col_loop_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (cols : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {dst src : BitVec 64},
      2 * cols < 2 ^ 64 →
      (∀ i < 2 * cols, ∀ j < 2 * cols, dst + BitVec.ofNat 64 i ≠ src + BitVec.ofNat 64 j) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 279 →
      SpCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x12 = dst →
      s.cpu.readReg64 .x13 = src →
      s.cpu.readReg64 .x14 = BitVec.ofNat 64 (2 * cols) →
      s.cpu.mem.canWrite dst (2 * cols) = true →
      s.cpu.mem.canRead src (2 * cols) = true →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = pcAt 286 →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ j < 2 * cols, s'.cpu.mem.read8 (dst + BitVec.ofNat 64 j) = s.cpu.mem.read8 (src + BitVec.ofNat 64 j)) →
        (∀ a, (∀ j < 2 * cols, a ≠ dst + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 → r ≠ 15#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction cols with
  | zero =>
    intro s tr dst src _ _ hrun hpc hcode hx12 hx13 hx14 _ _ hcont
    refine sp_cbz_true 279 286 .x14 0x1c#64 hrun hpc hcode (by simpa using hx14) ?_
    exact hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun j hj => by omega) (fun _ _ => rfl) rfl rfl (fun _ _ _ _ _ => rfl)
  | succ c' ih =>
    intro s tr dst src hcLt hdisj hrun hpc hcode hx12 hx13 hx14 hcw hcr hcont
    have hne : BitVec.ofNat 64 (2 * (c' + 1)) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcLt] at this; omega
    have hcwSplit : s.cpu.mem.canWrite dst 2 = true ∧ s.cpu.mem.canWrite (dst + 2#64) (2 * c') = true := by
      have h := canWrite_split_add (a := 2) (b := 2 * c') (by simpa [Nat.mul_add, Nat.add_comm] using hcw)
      exact ⟨h.1, by simpa using h.2⟩
    have hcrSplit : s.cpu.mem.canRead src 2 = true ∧ s.cpu.mem.canRead (src + 2#64) (2 * c') = true := by
      have h := canRead_split_add (a := 2) (b := 2 * c') (by simpa [Nat.mul_add, Nat.add_comm] using hcr)
      exact ⟨h.1, by simpa using h.2⟩
    refine sp_cbz_false 279 .x14 0x1c#64 hrun hpc hcode (by rw [hx14]; exact hne) ?_
    refine sp_ldrh 280 .x15 .x13 0#64 src (s.cpu.mem.read16 src) (by simp [hrun]) rfl hcode
      (by simp [hx13]) hcrSplit.1 rfl ?_
    refine sp_strh 281 .x15 .x12 0#64 dst (s.cpu.mem.read16 src) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx12])
      (by simp [readReg64_writeReg64_gpr]) hcwSplit.1 ?_
    have hf1 := memFramePreserved_write16 (m := s.cpu.mem) (addr := dst) (s.cpu.mem.read16 src) hcwSplit.1
    have hcode1 := hcode.of_keepsFrozen hf1.1
    refine sp_addImm 282 .x12 .x12 2#12 false (dst + 2#64) (by simp [hrun]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr, hx12]) ?_
    refine sp_addImm 283 .x13 .x13 2#12 false (src + 2#64) (by simp [hrun]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr, hx13]) ?_
    refine sp_subImm 284 .x14 .x14 2#12 false (BitVec.ofNat 64 (2 * c')) (by simp [hrun]) rfl hcode1
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            show (14#5 == 31#5) = false by decide, show (14#5 == 13#5) = false by decide,
            show (14#5 == 12#5) = false by decide, show (14#5 == 15#5) = false by decide,
            Bool.false_eq_true, ↓reduceIte, setMem_readReg64, hx14,
            show BitVec.zeroExtend 64 2#12 = BitVec.ofNat 64 2 from rfl]
          rw [bv64_sub_ofNat (by omega) hcLt]; congr 1) ?_
    refine sp_b 285 279 0xffffffffffffffe8#64 (by simp [hrun]) rfl hcode1 ?_
    apply srv_with_state; intro s1 hs1
    have hs1_mem : s1.cpu.mem = s.cpu.mem.write16 dst (s.cpu.mem.read16 src) := by rw [hs1]; rfl
    refine ih (s := s1) (dst := dst + 2#64) (src := src + 2#64) (by omega)
      (fun i hi j hj heq => by
        rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_add_ofNat_eq, bv64_add_ofNat_eq] at heq
        exact hdisj (2 + i) (by omega) (2 + j) (by omega) heq)
      (by rw [hs1]; simp [hrun]) (by rw [hs1]; rfl) (hs1_mem ▸ hcode1)
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1_mem]; exact hf1.canWrite hcwSplit.2)
      (by rw [hs1_mem]; exact hf1.canRead hcrSplit.2) ?_
    intro s' hrun' hpc' hf' hcopy' hout' hos' hdev' hreg'
    refine hcont s' hrun' hpc' (hf1.trans (hs1_mem ▸ hf')) ?_ ?_ (hos'.trans (by rw [hs1]; rfl))
      (hdev'.trans (by rw [hs1])) ?_
    · intro j hj
      by_cases hj2 : j < 2
      · rw [hout' (dst + BitVec.ofNat 64 j) (fun k hk heq => by
          rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_add_ofNat_eq] at heq
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega) heq), hs1_mem]
        exact write16_read16_read8 hj2
      · have hdst : dst + BitVec.ofNat 64 j = dst + 2#64 + BitVec.ofNat 64 (j - 2) := by
          rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_add_ofNat_eq]; congr 2; omega
        have hsrc : src + BitVec.ofNat 64 j = src + 2#64 + BitVec.ofNat 64 (j - 2) := by
          rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_add_ofNat_eq]; congr 2; omega
        rw [hdst, hcopy' (j - 2) (by omega), ← hsrc, hs1_mem]
        exact write16_read8_disjoint s.cpu.mem dst (src + BitVec.ofNat 64 j) _
          (fun k hk heq => hdisj k (by omega) j hj heq.symm)
    · intro a ha
      rw [hout' a (fun k hk heq => by
        rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_add_ofNat_eq] at heq
        exact ha (2 + k) (by omega) heq), hs1_mem]
      exact write16_read8_disjoint s.cpu.mem dst a _ (fun k hk => ha k (by omega))
    · intro r hr12 hr13 hr14 hr15
      rw [hreg' r hr12 hr13 hr14 hr15, hs1]
      by_cases h31 : r = 31#5
      · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne hr12,
          beq_false_of_ne hr13, beq_false_of_ne hr14, beq_false_of_ne hr15]

/-- Middle row loop (`pcAt 275 → pcAt 290`): copies `rows × (2 * cols)` bytes across row strides
    `dstRow` / `srcRow`. -/
theorem sp_rect_row_loop_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (rows : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {dst src : BitVec 64} {cols dstRow srcRow : Nat},
      rows < 2 ^ 64 →
      2 * cols ≤ dstRow → rows * dstRow < 2 ^ 64 →
      2 * cols ≤ srcRow → rows * srcRow < 2 ^ 64 →
      (∀ r1 < rows, ∀ b1 < 2 * cols, ∀ r2 < rows, ∀ b2 < 2 * cols,
        dst + BitVec.ofNat 64 (r1 * dstRow + b1) ≠ src + BitVec.ofNat 64 (r2 * srcRow + b2)) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 275 →
      SpCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x4 = BitVec.ofNat 64 (2 * cols) →
      s.cpu.readReg64 .x6 = BitVec.ofNat 64 dstRow →
      s.cpu.readReg64 .x8 = BitVec.ofNat 64 srcRow →
      s.cpu.readReg64 .x9 = dst →
      s.cpu.readReg64 .x10 = src →
      s.cpu.readReg64 .x11 = BitVec.ofNat 64 rows →
      (∀ r < rows, s.cpu.mem.canWrite (dst + BitVec.ofNat 64 (r * dstRow)) (2 * cols) = true) →
      (∀ r < rows, s.cpu.mem.canRead (src + BitVec.ofNat 64 (r * srcRow)) (2 * cols) = true) →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = pcAt 290 →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ r < rows, ∀ b < 2 * cols,
          s'.cpu.mem.read8 (dst + BitVec.ofNat 64 (r * dstRow + b)) =
            s.cpu.mem.read8 (src + BitVec.ofNat 64 (r * srcRow + b))) →
        (∀ a, (∀ r < rows, ∀ b < 2 * cols, a ≠ dst + BitVec.ofNat 64 (r * dstRow + b)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 → r ≠ 15#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction rows with
  | zero =>
    intro s tr dst src cols dstRow srcRow _ _ _ _ _ _ hrun hpc hcode _ _ _ _ _ hx11 _ _ hcont
    refine sp_cbz_true 275 290 .x11 0x3c#64 hrun hpc hcode (by simpa using hx11) ?_
    exact hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun r hr => by omega) (fun _ _ => rfl) rfl rfl (fun _ _ _ _ _ _ _ _ => rfl)
  | succ r' ih =>
    intro s tr dst src cols dstRow srcRow hrLt hcd hdrLt hcs hsrLt hdisj hrun hpc hcode
      hx4 hx6 hx8 hx9 hx10 hx11 hcw hcr hcont
    have hne : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hrLt] at this; omega
    have hcolsLt : 2 * cols < 2 ^ 64 := by
      have : dstRow ≤ (r' + 1) * dstRow := Nat.le_mul_of_pos_left _ (by omega)
      omega
    refine sp_cbz_false 275 .x11 0x3c#64 hrun hpc hcode (by rw [hx11]; exact hne) ?_
    refine sp_movReg 276 .x12 .x9 dst (by simp [hrun]) rfl hcode (by simp [hx9]) ?_
    refine sp_movReg 277 .x13 .x10 src (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx10]) ?_
    refine sp_movReg 278 .x14 .x4 (BitVec.ofNat 64 (2 * cols)) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx4]) ?_
    apply srv_with_state; intro s0 hs0
    have hs0_mem : s0.cpu.mem = s.cpu.mem := by rw [hs0]; rfl
    refine sp_rect_col_loop_spec cols (s := s0) (dst := dst) (src := src) hcolsLt
      (fun i hi j hj => by simpa using hdisj 0 (by omega) i hi 0 (by omega) j hj)
      (by rw [hs0]; simp [hrun]) (by rw [hs0]; rfl) (hs0_mem ▸ hcode)
      (by rw [hs0]; simp [readReg64_writeReg64_gpr])
      (by rw [hs0]; simp [readReg64_writeReg64_gpr])
      (by rw [hs0]; simp [readReg64_writeReg64_gpr])
      (by rw [hs0_mem]; simpa using hcw 0 (by omega))
      (by rw [hs0_mem]; simpa using hcr 0 (by omega)) ?_
    intro s1 hrun1 hpc1 hf1 hcopy1 hout1 hos1 hdev1 hreg1
    have hcode1 : SpCodeLoaded s1.cpu.mem := (hs0_mem ▸ hcode).of_keepsFrozen hf1.1
    have hreg1_s : ∀ r : BitVec 5, r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 → r ≠ 15#5 →
        s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := by
      intro r h12 h13 h14 h15
      rw [hreg1 r h12 h13 h14 h15, hs0]
      by_cases h31 : r = 31#5
      · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h12,
          beq_false_of_ne h13, beq_false_of_ne h14]
    refine sp_addRegLsl 286 .x9 .x9 .x6 0 (dst + BitVec.ofNat 64 dstRow) hrun1 hpc1 hcode1
      (by rw [hreg1_s 9#5 (by decide) (by decide) (by decide) (by decide),
              hreg1_s 6#5 (by decide) (by decide) (by decide) (by decide), hx9, hx6]; simp) ?_
    refine sp_addRegLsl 287 .x10 .x10 .x8 0 (src + BitVec.ofNat 64 srcRow) (by simp [hrun1]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr,
            hreg1_s 10#5 (by decide) (by decide) (by decide) (by decide),
            hreg1_s 8#5 (by decide) (by decide) (by decide) (by decide), hx10, hx8]) ?_
    refine sp_subImm 288 .x11 .x11 1#12 false (BitVec.ofNat 64 r') (by simp [hrun1]) rfl hcode1
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            show (11#5 == 31#5) = false by decide, show (11#5 == 10#5) = false by decide,
            show (11#5 == 9#5) = false by decide, Bool.false_eq_true, ↓reduceIte,
            hreg1_s 11#5 (by decide) (by decide) (by decide) (by decide), hx11,
            show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
          rw [bv64_sub_ofNat (by omega) hrLt]; congr 1) ?_
    refine sp_b 289 275 0xffffffffffffffc8#64 (by simp [hrun1]) rfl hcode1 ?_
    apply srv_with_state; intro s2 hs2
    have hs2_mem : s2.cpu.mem = s1.cpu.mem := by rw [hs2]; rfl
    have hr'dr : r' * dstRow < 2 ^ 64 := by
      have : r' * dstRow ≤ (r' + 1) * dstRow := Nat.mul_le_mul_right _ (by omega); omega
    have hr'sr : r' * srcRow < 2 ^ 64 := by
      have : r' * srcRow ≤ (r' + 1) * srcRow := Nat.mul_le_mul_right _ (by omega); omega
    refine ih (s := s2) (dst := dst + BitVec.ofNat 64 dstRow) (src := src + BitVec.ofNat 64 srcRow)
      (cols := cols) (dstRow := dstRow) (srcRow := srcRow) (by omega) hcd hr'dr hcs hr'sr
      (fun r1 hr1 b1 hb1 r2 hr2 b2 hb2 heq => by
        rw [bv64_add_ofNat_eq, bv64_add_ofNat_eq] at heq
        have h1 : dstRow + (r1 * dstRow + b1) = (r1 + 1) * dstRow + b1 := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : srcRow + (r2 * srcRow + b2) = (r2 + 1) * srcRow + b2 := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [h1, h2] at heq
        exact hdisj (r1 + 1) (by omega) b1 hb1 (r2 + 1) (by omega) b2 hb2 heq)
      (by rw [hs2]; simp [hrun1]) (by rw [hs2]; rfl) (hs2_mem ▸ hcode1)
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, hreg1_s 4#5 (by decide) (by decide) (by decide) (by decide), hx4])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, hreg1_s 6#5 (by decide) (by decide) (by decide) (by decide), hx6])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, hreg1_s 8#5 (by decide) (by decide) (by decide) (by decide), hx8])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (fun r hr => by
        rw [hs2_mem, bv64_add_ofNat_eq, show dstRow + r * dstRow = (r + 1) * dstRow by rw [Nat.add_mul, Nat.one_mul]; omega]
        exact hf1.canWrite (hs0_mem ▸ hcw (r + 1) (by omega)))
      (fun r hr => by
        rw [hs2_mem, bv64_add_ofNat_eq, show srcRow + r * srcRow = (r + 1) * srcRow by rw [Nat.add_mul, Nat.one_mul]; omega]
        exact hf1.canRead (hs0_mem ▸ hcr (r + 1) (by omega))) ?_
    intro s' hrun' hpc' hf' hcopy' hout' hos' hdev' hreg'
    refine hcont s' hrun' hpc' ((hs0_mem ▸ hf1).trans (hs2_mem ▸ hf')) ?_ ?_
      (hos'.trans (by rw [hs2]; exact hos1.trans (by rw [hs0]; rfl)))
      (hdev'.trans (by rw [hs2]; exact hdev1.trans (by rw [hs0]))) ?_
    · intro r hr b hb
      cases r with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add]
        rw [hout' (dst + BitVec.ofNat 64 b) (fun r1 hr1 b1 hb1 heq => by
          rw [bv64_add_ofNat_eq] at heq
          have hlt2 : dstRow + (r1 * dstRow + b1) < 2 ^ 64 := by
            have hle1 : (r1 + 2) * dstRow ≤ (r' + 1) * dstRow := Nat.mul_le_mul_right _ (by omega)
            have hexp : (r1 + 2) * dstRow = r1 * dstRow + 2 * dstRow := Nat.add_mul r1 2 dstRow
            omega
          exact bv64_add_ne_of_lt (by omega) hlt2 (by omega) heq)]
        rw [hs2_mem, hcopy1 b hb, hs0_mem]
      | succ r0 =>
        have hdstEq : dst + BitVec.ofNat 64 ((r0 + 1) * dstRow + b) =
            dst + BitVec.ofNat 64 dstRow + BitVec.ofNat 64 (r0 * dstRow + b) := by
          rw [bv64_add_ofNat_eq]; congr 2; rw [Nat.add_mul, Nat.one_mul]; omega
        have hsrcEq : src + BitVec.ofNat 64 ((r0 + 1) * srcRow + b) =
            src + BitVec.ofNat 64 srcRow + BitVec.ofNat 64 (r0 * srcRow + b) := by
          rw [bv64_add_ofNat_eq]; congr 2; rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hdstEq, hcopy' r0 (by omega) b hb, ← hsrcEq, hs2_mem]
        rw [hout1 _ (fun j hj heq => by
          exact hdisj 0 (by omega) j hj (r0 + 1) hr b hb (by simpa using heq.symm)), hs0_mem]
    · intro a ha
      rw [hout' a (fun r1 hr1 b1 hb1 heq => by
        rw [bv64_add_ofNat_eq] at heq
        have h1 : dstRow + (r1 * dstRow + b1) = (r1 + 1) * dstRow + b1 := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [h1] at heq
        exact ha (r1 + 1) (by omega) b1 hb1 heq)]
      rw [hs2_mem, hout1 a (fun j hj => by simpa using ha 0 (by omega) j hj), hs0_mem]
    · intro r h9 h10 h11 h12 h13 h14 h15
      rw [hreg' r h9 h10 h11 h12 h13 h14 h15, hs2]
      by_cases h31 : r = 31#5
      · subst h31; rfl
      · simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
          beq_false_of_ne h11, beq_false_of_ne h10, beq_false_of_ne h9, Bool.false_eq_true, ↓reduceIte]
        exact hreg1_s r h12 h13 h14 h15

/-- Outer plane loop (`fn_rect_copy_u16`, `pcAt 271 → retPc`): copies `planes × rows × (2 * cols)`
    bytes across plane/row strides `(dstPlane, dstRow)` / `(srcPlane, srcRow)`. -/
theorem sp_rect_copy_u16_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (planes : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {dst src retPc : BitVec 64}
      {rows cols dstPlane dstRow srcPlane srcRow : Nat},
      planes < 2 ^ 64 → rows < 2 ^ 64 →
      2 * cols ≤ dstRow → rows * dstRow ≤ dstPlane → planes * dstPlane < 2 ^ 64 →
      2 * cols ≤ srcRow → rows * srcRow ≤ srcPlane → planes * srcPlane < 2 ^ 64 →
      (∀ p1 < planes, ∀ r1 < rows, ∀ b1 < 2 * cols,
       ∀ p2 < planes, ∀ r2 < rows, ∀ b2 < 2 * cols,
        dst + BitVec.ofNat 64 (p1 * dstPlane + r1 * dstRow + b1) ≠
        src + BitVec.ofNat 64 (p2 * srcPlane + r2 * srcRow + b2)) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 271 →
      SpCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x0 = dst →
      s.cpu.readReg64 .x1 = src →
      s.cpu.readReg64 .x2 = BitVec.ofNat 64 planes →
      s.cpu.readReg64 .x3 = BitVec.ofNat 64 rows →
      s.cpu.readReg64 .x4 = BitVec.ofNat 64 (2 * cols) →
      s.cpu.readReg64 .x5 = BitVec.ofNat 64 dstPlane →
      s.cpu.readReg64 .x6 = BitVec.ofNat 64 dstRow →
      s.cpu.readReg64 .x7 = BitVec.ofNat 64 srcPlane →
      s.cpu.readReg64 .x8 = BitVec.ofNat 64 srcRow →
      s.cpu.readReg64 (.gpr 30#5) = retPc →
      (∀ p < planes, ∀ r < rows,
        s.cpu.mem.canWrite (dst + BitVec.ofNat 64 (p * dstPlane + r * dstRow)) (2 * cols) = true) →
      (∀ p < planes, ∀ r < rows,
        s.cpu.mem.canRead (src + BitVec.ofNat 64 (p * srcPlane + r * srcRow)) (2 * cols) = true) →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = retPc →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ p < planes, ∀ r < rows, ∀ b < 2 * cols,
          s'.cpu.mem.read8 (dst + BitVec.ofNat 64 (p * dstPlane + r * dstRow + b)) =
            s.cpu.mem.read8 (src + BitVec.ofNat 64 (p * srcPlane + r * srcRow + b))) →
        (∀ a, (∀ p < planes, ∀ r < rows, ∀ b < 2 * cols,
            a ≠ dst + BitVec.ofNat 64 (p * dstPlane + r * dstRow + b)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 9#5 → r ≠ 10#5 →
          r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 → r ≠ 15#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction planes with
  | zero =>
    intro s tr dst src retPc rows cols dstPlane dstRow srcPlane srcRow _ _ _ _ _ _ _ _ _
      hrun hpc hcode _ _ hx2 _ _ _ _ _ _ hlr _ _ hcont
    refine sp_cbz_true 271 294 .x2 0x5c#64 hrun hpc hcode (by simpa using hx2) ?_
    refine sp_ret 294 retPc (by simp [hrun]) rfl hcode (by simp [hlr]) ?_
    exact hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun p hp => by omega) (fun _ _ => rfl) rfl rfl (fun _ _ _ _ _ _ _ _ _ _ _ => rfl)
  | succ p' ih =>
    intro s tr dst src retPc rows cols dstPlane dstRow srcPlane srcRow hpLt hrLt
      hcd hrdp hdpLt hcs hrsp hspLt hdisj hrun hpc hcode
      hx0 hx1 hx2 hx3 hx4 hx5 hx6 hx7 hx8 hlr hcw hcr hcont
    have hne : BitVec.ofNat 64 (p' + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hpLt] at this; omega
    have hdpLe : dstPlane ≤ (p' + 1) * dstPlane := Nat.le_mul_of_pos_left _ (by omega)
    have hspLe : srcPlane ≤ (p' + 1) * srcPlane := Nat.le_mul_of_pos_left _ (by omega)
    refine sp_cbz_false 271 .x2 0x5c#64 hrun hpc hcode (by rw [hx2]; exact hne) ?_
    refine sp_movReg 272 .x9 .x0 dst (by simp [hrun]) rfl hcode (by simp [hx0]) ?_
    refine sp_movReg 273 .x10 .x1 src (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx1]) ?_
    refine sp_movReg 274 .x11 .x3 (BitVec.ofNat 64 rows) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx3]) ?_
    apply srv_with_state; intro s0 hs0
    have hs0_mem : s0.cpu.mem = s.cpu.mem := by rw [hs0]; rfl
    refine sp_rect_row_loop_spec rows (s := s0) (dst := dst) (src := src)
      (cols := cols) (dstRow := dstRow) (srcRow := srcRow) hrLt hcd (by omega) hcs (by omega)
      (fun r1 hr1 b1 hb1 r2 hr2 b2 hb2 => by
        simpa using hdisj 0 (by omega) r1 hr1 b1 hb1 0 (by omega) r2 hr2 b2 hb2)
      (by rw [hs0]; simp [hrun]) (by rw [hs0]; rfl) (hs0_mem ▸ hcode)
      (by rw [hs0]; simp [readReg64_writeReg64_gpr, hx4])
      (by rw [hs0]; simp [readReg64_writeReg64_gpr, hx6])
      (by rw [hs0]; simp [readReg64_writeReg64_gpr, hx8])
      (by rw [hs0]; simp [readReg64_writeReg64_gpr])
      (by rw [hs0]; simp [readReg64_writeReg64_gpr])
      (by rw [hs0]; simp [readReg64_writeReg64_gpr])
      (fun r hr => by rw [hs0_mem]; simpa using hcw 0 (by omega) r hr)
      (fun r hr => by rw [hs0_mem]; simpa using hcr 0 (by omega) r hr) ?_
    intro s1 hrun1 hpc1 hf1 hcopy1 hout1 hos1 hdev1 hreg1
    have hcode1 : SpCodeLoaded s1.cpu.mem := (hs0_mem ▸ hcode).of_keepsFrozen hf1.1
    have hreg1_s : ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 → r ≠ 15#5 →
        s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := by
      intro r h9 h10 h11 h12 h13 h14 h15
      rw [hreg1 r h9 h10 h11 h12 h13 h14 h15, hs0]
      by_cases h31 : r = 31#5
      · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9,
          beq_false_of_ne h10, beq_false_of_ne h11]
    refine sp_addRegLsl 290 .x0 .x0 .x5 0 (dst + BitVec.ofNat 64 dstPlane) hrun1 hpc1 hcode1
      (by rw [hreg1_s 0#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              hreg1_s 5#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx0, hx5]; simp) ?_
    refine sp_addRegLsl 291 .x1 .x1 .x7 0 (src + BitVec.ofNat 64 srcPlane) (by simp [hrun1]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr,
            hreg1_s 1#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            hreg1_s 7#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx1, hx7]) ?_
    refine sp_subImm 292 .x2 .x2 1#12 false (BitVec.ofNat 64 p') (by simp [hrun1]) rfl hcode1
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            show (2#5 == 31#5) = false by decide, show (2#5 == 1#5) = false by decide,
            show (2#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte,
            hreg1_s 2#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx2,
            show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
          rw [bv64_sub_ofNat (by omega) hpLt]; congr 1) ?_
    refine sp_b 293 271 0xffffffffffffffa8#64 (by simp [hrun1]) rfl hcode1 ?_
    apply srv_with_state; intro s2 hs2
    have hs2_mem : s2.cpu.mem = s1.cpu.mem := by rw [hs2]; rfl
    have hp'dp : p' * dstPlane < 2 ^ 64 := by
      have : p' * dstPlane ≤ (p' + 1) * dstPlane := Nat.mul_le_mul_right _ (by omega); omega
    have hp'sp : p' * srcPlane < 2 ^ 64 := by
      have : p' * srcPlane ≤ (p' + 1) * srcPlane := Nat.mul_le_mul_right _ (by omega); omega
    refine ih (s := s2) (dst := dst + BitVec.ofNat 64 dstPlane) (src := src + BitVec.ofNat 64 srcPlane)
      (retPc := retPc) (rows := rows) (cols := cols) (dstPlane := dstPlane) (dstRow := dstRow)
      (srcPlane := srcPlane) (srcRow := srcRow) (by omega) hrLt hcd hrdp hp'dp hcs hrsp hp'sp
      (fun p1 hp1 r1 hr1 b1 hb1 p2 hp2 r2 hr2 b2 hb2 heq => by
        rw [bv64_add_ofNat_eq, bv64_add_ofNat_eq] at heq
        have h1 : dstPlane + (p1 * dstPlane + r1 * dstRow + b1) = (p1 + 1) * dstPlane + r1 * dstRow + b1 := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : srcPlane + (p2 * srcPlane + r2 * srcRow + b2) = (p2 + 1) * srcPlane + r2 * srcRow + b2 := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [h1, h2] at heq
        exact hdisj (p1 + 1) (by omega) r1 hr1 b1 hb1 (p2 + 1) (by omega) r2 hr2 b2 hb2 heq)
      (by rw [hs2]; simp [hrun1]) (by rw [hs2]; rfl) (hs2_mem ▸ hcode1)
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, hreg1_s 3#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx3])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, hreg1_s 4#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx4])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, hreg1_s 5#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx5])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, hreg1_s 6#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx6])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, hreg1_s 7#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx7])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, hreg1_s 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx8])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, hreg1_s 30#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlr])
      (fun p hp r hr => by
        rw [hs2_mem, bv64_add_ofNat_eq, show dstPlane + (p * dstPlane + r * dstRow) = (p + 1) * dstPlane + r * dstRow by rw [Nat.add_mul, Nat.one_mul]; omega]
        exact hf1.canWrite (hs0_mem ▸ hcw (p + 1) (by omega) r hr))
      (fun p hp r hr => by
        rw [hs2_mem, bv64_add_ofNat_eq, show srcPlane + (p * srcPlane + r * srcRow) = (p + 1) * srcPlane + r * srcRow by rw [Nat.add_mul, Nat.one_mul]; omega]
        exact hf1.canRead (hs0_mem ▸ hcr (p + 1) (by omega) r hr)) ?_
    intro s' hrun' hpc' hf' hcopy' hout' hos' hdev' hreg'
    refine hcont s' hrun' hpc' ((hs0_mem ▸ hf1).trans (hs2_mem ▸ hf')) ?_ ?_
      (hos'.trans (by rw [hs2]; exact hos1.trans (by rw [hs0]; rfl)))
      (hdev'.trans (by rw [hs2]; exact hdev1.trans (by rw [hs0]))) ?_
    · intro p hp r hr b hb
      cases p with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add]
        rw [hout' (dst + BitVec.ofNat 64 (r * dstRow + b)) (fun p1 hp1 r1 hr1 b1 hb1 heq => by
          rw [bv64_add_ofNat_eq] at heq
          have h1Lt : r * dstRow + b < dstPlane := by
            have : r * dstRow + dstRow ≤ rows * dstRow := by
              have : r + 1 ≤ rows := by omega
              calc r * dstRow + dstRow = (r + 1) * dstRow := by rw [Nat.add_mul, Nat.one_mul]
                _ ≤ rows * dstRow := Nat.mul_le_mul_right _ this
            omega
          have h2Lt : dstPlane + (p1 * dstPlane + r1 * dstRow + b1) < 2 ^ 64 := by
            have hr1Lt : r1 * dstRow + b1 < dstPlane := by
              have : r1 * dstRow + dstRow ≤ rows * dstRow := by
                have : r1 + 1 ≤ rows := by omega
                calc r1 * dstRow + dstRow = (r1 + 1) * dstRow := by rw [Nat.add_mul, Nat.one_mul]
                  _ ≤ rows * dstRow := Nat.mul_le_mul_right _ this
              omega
            have hle1 : (p1 + 2) * dstPlane ≤ (p' + 1) * dstPlane := Nat.mul_le_mul_right _ (by omega)
            have hexp : (p1 + 2) * dstPlane = p1 * dstPlane + 2 * dstPlane := Nat.add_mul p1 2 dstPlane
            omega
          exact bv64_add_ne_of_lt (by omega) h2Lt (by omega) heq)]
        rw [hs2_mem, hcopy1 r hr b hb, hs0_mem]
      | succ p0 =>
        have hdstEq : dst + BitVec.ofNat 64 ((p0 + 1) * dstPlane + r * dstRow + b) =
            dst + BitVec.ofNat 64 dstPlane + BitVec.ofNat 64 (p0 * dstPlane + r * dstRow + b) := by
          rw [bv64_add_ofNat_eq]; congr 2; rw [Nat.add_mul, Nat.one_mul]; omega
        have hsrcEq : src + BitVec.ofNat 64 ((p0 + 1) * srcPlane + r * srcRow + b) =
            src + BitVec.ofNat 64 srcPlane + BitVec.ofNat 64 (p0 * srcPlane + r * srcRow + b) := by
          rw [bv64_add_ofNat_eq]; congr 2; rw [Nat.add_mul, Nat.one_mul]; omega
        rw [hdstEq, hcopy' p0 (by omega) r hr b hb, ← hsrcEq, hs2_mem]
        rw [hout1 _ (fun r1 hr1 b1 hb1 heq => by
          exact hdisj 0 (by omega) r1 hr1 b1 hb1 (p0 + 1) hp r hr b hb (by simpa using heq.symm)), hs0_mem]
    · intro a ha
      rw [hout' a (fun p1 hp1 r1 hr1 b1 hb1 heq => by
        rw [bv64_add_ofNat_eq] at heq
        have h1 : dstPlane + (p1 * dstPlane + r1 * dstRow + b1) = (p1 + 1) * dstPlane + r1 * dstRow + b1 := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        rw [h1] at heq
        exact ha (p1 + 1) (by omega) r1 hr1 b1 hb1 heq)]
      rw [hs2_mem, hout1 a (fun r1 hr1 b1 hb1 => by simpa using ha 0 (by omega) r1 hr1 b1 hb1), hs0_mem]
    · intro r h0 h1 h2 h9 h10 h11 h12 h13 h14 h15
      rw [hreg' r h0 h1 h2 h9 h10 h11 h12 h13 h14 h15, hs2]
      by_cases h31 : r = 31#5
      · subst h31; rfl
      · simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
          beq_false_of_ne h2, beq_false_of_ne h1, beq_false_of_ne h0, Bool.false_eq_true, ↓reduceIte]
        exact hreg1_s r h9 h10 h11 h12 h13 h14 h15

end Vane.Proofs.Elf.SpatialServerLeaf
