module

import Vane.Proofs.Elf.Core.StepRules
public import Vane.Proofs.Elf.Llm.LeafLoopsMem
import all Vane.Proofs.Elf.Llm.StepRules
public section

/-!
# Host Pack Shared Helpers (`Vane.Proofs.Elf.LlmHostPackHelpers`)

`FrozenRead64`, BitVec-64 arithmetic lemmas, `canRead`/`canWrite` subrange
lemmas, and `fn_zero_kv_slot_spec`. Submodule of `Vane.Proofs.Elf.LlmHostPack`.
-/
namespace Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.Plan

open Arm64
open Vane.Elf
open Vane.Spec
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.LlmLeafLoops
/-- Read-only frozen 64-bit word (e.g. a field of `LlmConfigHeader` in Segment 0):
    readable, equal to `v`, and frozen across all `MemFramePreserved` transitions. -/
@[expose] def FrozenRead64 (m : Arm64.Memory) (addr v : BitVec 64) : Prop :=
  m.canRead addr 8 = true ∧ m.read64 addr = v ∧ ∀ k < 8, m.Frozen (addr + BitVec.ofNat 64 k)

theorem FrozenRead64.of_frame {m m' : Arm64.Memory} {addr v : BitVec 64}
    (hf : MemFramePreserved m m') (h : FrozenRead64 m addr v) :
    FrozenRead64 m' addr v := by
  refine ⟨hf.canRead h.1, ?_, fun k hk => ?_⟩
  · rw [read64_eq_of_read8 fun k hk => (hf.1 _ (h.2.2 k hk)).1, h.2.1]
  · have hfr := h.2.2 k hk
    unfold Mem.Frozen at hfr ⊢
    rw [(hf.1 _ hfr).2.1]
    exact hfr

theorem bv64_mul_ofNat {a b : Nat} (h : a * b < 2 ^ 64) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h]
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have haLt : a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right a (Nat.pos_of_ne_zero hb)) h
      have hbLt : b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_left b (Nat.pos_of_ne_zero ha)) h
      rw [Nat.mod_eq_of_lt haLt, Nat.mod_eq_of_lt hbLt, Nat.mod_eq_of_lt h]

theorem bv64_shl1_ofNat {a : Nat} (h : 2 * a < 2 ^ 64) :
    BitVec.ofNat 64 a <<< 1 = BitVec.ofNat 64 (2 * a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]
  omega

theorem bv64_shl2_ofNat {a : Nat} (h : 4 * a < 2 ^ 64) :
    BitVec.ofNat 64 a <<< 2 = BitVec.ofNat 64 (4 * a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]
  omega

theorem bv64_add_ofNat_pack (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

theorem bv64_add_self_ofNat (a : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 a = BitVec.ofNat 64 (2 * a) := by
  rw [bv64_add_ofNat_pack]; congr 1; omega

theorem canRead_sub2 {m : Arm64.Memory} {base : BitVec 64} {total off : Nat}
    (hcr : m.canRead base total = true) (hfit : off + 2 ≤ total) :
    m.canRead (base + BitVec.ofNat 64 off) 2 = true := by
  have h1 := canRead_split_add (a := off) (b := total - off)
    (by rw [Nat.add_sub_of_le (by omega)]; exact hcr)
  exact (canRead_split_add (a := 2) (b := total - off - 2)
    (by have : 2 + (total - off - 2) = total - off := by omega
        rw [this]; exact h1.2)).1

theorem canRead_sub4 {m : Arm64.Memory} {base : BitVec 64} {total off : Nat}
    (hcr : m.canRead base total = true) (hfit : off + 4 ≤ total) :
    m.canRead (base + BitVec.ofNat 64 off) 4 = true := by
  have h1 := canRead_split_add (a := off) (b := total - off)
    (by rw [Nat.add_sub_of_le (by omega)]; exact hcr)
  exact (canRead_split_add (a := 4) (b := total - off - 4)
    (by have : 4 + (total - off - 4) = total - off := by omega
        rw [this]; exact h1.2)).1

theorem canWrite_sub2 {m : Arm64.Memory} {base : BitVec 64} {total off : Nat}
    (hcw : m.canWrite base total = true) (hfit : off + 2 ≤ total) :
    m.canWrite (base + BitVec.ofNat 64 off) 2 = true := by
  have h1 := canWrite_split_add (a := off) (b := total - off)
    (by rw [Nat.add_sub_of_le (by omega)]; exact hcw)
  exact (canWrite_split_add (a := 2) (b := total - off - 2)
    (by have : 2 + (total - off - 2) = total - off := by omega
        rw [this]; exact h1.2)).1

theorem read16_write16_ne_range (m : Arm64.Memory) {addr dst : BitVec 64} (v : BitVec 16)
    (h : ∀ k < 2, ∀ j < 2, addr + BitVec.ofNat 64 k ≠ dst + BitVec.ofNat 64 j) :
    (m.write16 dst v).read16 addr = m.read16 addr :=
  read16_eq_of_read8 fun k hk => read8_write16_ne m v (fun j hj => h k hk j hj)

theorem reg_ne_of_range {r : BitVec 5} (hlo : 16 ≤ r.toNat) (hhi : r.toNat ≤ 28)
    (k : Nat) (hk : k < 16 ∨ 29 ≤ k) (hk32 : k < 32) : r ≠ BitVec.ofNat 5 k := by
  intro heq; subst heq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hlo hhi; omega

-- ============================================================================
-- 1. `fn_zero_kv_slot` (`pcAt 748..755`)
-- ============================================================================

/-- Exact specification of `fn_zero_kv_slot` (`pcAt 748`): zeroes `kvSlotStride` bytes
    (a multiple of 8) at `kvBaseAddr + kvSlot * kvSlotStride`, preserving outside memory,
    `MemFramePreserved`, `os`, `dev`, and callee-saved registers `x16..x28`. -/
theorem fn_zero_kv_slot_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {cfgPtr kvBaseAddr retPc : BitVec 64}
    {kvSlot kvSlotStride : Nat}
    (hMod8 : kvSlotStride % 8 = 0)
    (hProdLt : kvSlot * kvSlotStride < 2 ^ 64)
    (hStrideLt : kvSlotStride < 2 ^ 64)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 748)
    (hcode : LlmCodeLoaded s.cpu.mem)
    (hx0 : s.cpu.readReg64 .x0 = BitVec.ofNat 64 kvSlot)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = cfgPtr)
    (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hStride : FrozenRead64 s.cpu.mem (cfgPtr + 0x130#64) (BitVec.ofNat 64 kvSlotStride))
    (hBase : FrozenRead64 s.cpu.mem (cfgPtr + 0x128#64) kvBaseAddr)
    (hcwSlot : s.cpu.mem.canWrite (kvBaseAddr + BitVec.ofNat 64 (kvSlot * kvSlotStride)) kvSlotStride = true)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = retPc →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      (∀ j < kvSlotStride,
        s'.cpu.mem.read8 (kvBaseAddr + BitVec.ofNat 64 (kvSlot * kvSlotStride) + BitVec.ofNat 64 j) = 0#8) →
      (∀ a, (∀ j < kvSlotStride,
        a ≠ kvBaseAddr + BitVec.ofNat 64 (kvSlot * kvSlotStride) + BitVec.ofNat 64 j) →
        s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  let slotAddr := kvBaseAddr + BitVec.ofNat 64 (kvSlot * kvSlotStride)
  have hq : 8 * (kvSlotStride / 8) = kvSlotStride := by omega
  refine ls_movReg 748 (.gpr 29#5) (.gpr 30#5) retPc hrun hpc hcode hlr ?_
  refine ls_ldr64 749 .x1 (.gpr 19#5) 0x130#64 (cfgPtr + 0x130#64) (BitVec.ofNat 64 kvSlotStride)
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hStride.1 hStride.2.1 ?_
  refine ls_mul 750 .x2 .x0 .x1 (BitVec.ofNat 64 (kvSlot * kvSlotStride))
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx0, bv64_mul_ofNat hProdLt]) ?_
  refine ls_ldr64 751 .x0 (.gpr 19#5) 0x128#64 (cfgPtr + 0x128#64) kvBaseAddr
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hBase.1 hBase.2.1 ?_
  refine ls_addRegLsl 752 .x0 .x0 .x2 0 slotAddr
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, slotAddr]) ?_
  refine ls_bl 753 527 0xfffffffffffffc78#64 (by simp [hrun]) rfl hcode ?_
  refine fn_memzero8_spec (kvSlotStride / 8) (dst := slotAddr) (retPc := pcAt 754) (by omega)
    (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, hq])
    (by simp [readReg64_writeReg64_gpr])
    (by rw [hq]; exact hcwSlot) ?_
  intro s1 hrun1 hpc1 hf1 hzero1 hout1 hos1 hdev1 hreg1
  simp only [setPC_mem, writeReg64_mem] at hf1 hout1
  have hcode1 := hf1.codeLoaded hcode
  have h29 : s1.cpu.readReg64 (.gpr 29#5) = retPc := by
    rw [hreg1 29#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr]
  refine ls_movReg 754 (.gpr 30#5) (.gpr 29#5) retPc hrun1 hpc1 hcode1 h29 ?_
  refine ls_ret 755 retPc (by simp [hrun1]) rfl hcode1 (by simp [readReg64_writeReg64_gpr]) ?_
  refine hcont _ (by simp [hrun1]) rfl hf1 (fun j hj => hzero1 j (by omega))
    (fun a ha => hout1 a (fun j hj => ha j (by omega))) hos1 hdev1 ?_
  intro r hr1 hr2
  have hne0 := reg_ne_of_range hr1 hr2 0 (Or.inl (by omega)) (by omega)
  have hne1 := reg_ne_of_range hr1 hr2 1 (Or.inl (by omega)) (by omega)
  have hne2 := reg_ne_of_range hr1 hr2 2 (Or.inl (by omega)) (by omega)
  have hne29 := reg_ne_of_range hr1 hr2 29 (Or.inr (by omega)) (by omega)
  have hne30 := reg_ne_of_range hr1 hr2 30 (Or.inr (by omega)) (by omega)
  have hne31 := reg_ne_of_range hr1 hr2 31 (Or.inr (by omega)) (by omega)
  simp only [setPC_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne hne31,
    beq_false_of_ne hne30, Bool.false_eq_true, ↓reduceIte]
  rw [hreg1 r hne0 hne1]
  simp [readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hne30,
    beq_false_of_ne hne0, beq_false_of_ne hne2, beq_false_of_ne hne1, beq_false_of_ne hne29]


end Vane.Proofs.Elf.LlmHostPack
