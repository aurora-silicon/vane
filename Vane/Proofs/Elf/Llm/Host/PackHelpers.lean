module

import Vane.Proofs.Elf.Core.StepRules
public import Vane.Proofs.Elf.Llm.LeafLoops.Mem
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
-- 0. Shared Host-Kernel Register, Stride, Bounds & Condition Helpers
-- ============================================================================

@[expose] def regNonZero : Reg → Bool
  | .gpr r => r != 31#5
  | .sp => true
  | .xzr => false

@[expose] def regDiff : Reg → Reg → Bool
  | .gpr rx, .gpr rd => rx != rd
  | .sp, .sp => false
  | _, _ => true

@[expose] def isScratchReg : Reg → Bool
  | .gpr rd => rd.toNat < 16 || 29 ≤ rd.toNat
  | .sp => true
  | .xzr => true

@[expose] def isLoReg : Reg → Bool
  | .gpr rd => rd.toNat < 16
  | .sp => true
  | .xzr => true

@[expose] def regNotIn (r : BitVec 5) (rs : List (BitVec 5)) : Bool :=
  !rs.contains r

@[expose] def regInList : Reg → List (BitVec 5) → Bool
  | .gpr rd, rs => rs.contains rd
  | .sp, _ => true
  | .xzr, _ => true

theorem readReg64_writeReg64_self_reg {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (r : Reg) (v : BitVec 64) (hr : regNonZero r = true) :
    (s.writeReg64 r v).readReg64 r = v := by
  cases r with
  | sp => rfl
  | xzr => simp [regNonZero] at hr
  | gpr r =>
    simp only [regNonZero, bne_iff_ne] at hr
    exact readReg64_writeReg64_gpr_self s hr v

theorem readReg64_writeReg64_diff_reg {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (rd rx : Reg) (v : BitVec 64) (hne : regDiff rx rd = true) :
    (s.writeReg64 rd v).readReg64 rx = s.readReg64 rx := by
  cases rx with
  | xzr => cases rd <;> rfl
  | sp => cases rd with
    | sp => simp [regDiff] at hne
    | gpr _ => rfl
    | xzr => rfl
  | gpr rx => cases rd with
    | sp => rfl
    | xzr => rfl
    | gpr rd =>
      simp only [regDiff, bne_iff_ne] at hne
      exact readReg64_writeReg64_gpr_ne s hne v

theorem readReg64_writeReg64_callee {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (rd : Reg) {r : BitVec 5} (v : BitVec 64) (hlo : 16 ≤ r.toNat) (hhi : r.toNat ≤ 28)
    (hrd : isScratchReg rd = true) :
    (s.writeReg64 rd v).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  cases rd with
  | sp => rfl
  | xzr => rfl
  | gpr rd =>
    refine readReg64_writeReg64_gpr_ne s (fun h => ?_) v
    subst h; simp only [isScratchReg, Bool.or_eq_true, decide_eq_true_eq] at hrd; omega

theorem readReg64_writeReg64_lo {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (rd : Reg) {r : BitVec 5} (v : BitVec 64) (hlo : 16 ≤ r.toNat)
    (hrd : isLoReg rd = true) :
    (s.writeReg64 rd v).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  cases rd with
  | sp => rfl
  | xzr => rfl
  | gpr rd =>
    refine readReg64_writeReg64_gpr_ne s (fun h => ?_) v
    subst h; simp only [isLoReg, decide_eq_true_eq] at hrd; omega

theorem reg_ne_of_notIn {r k : BitVec 5} {rs : List (BitVec 5)}
    (h : regNotIn r rs = true) (hk : rs.contains k = true) : r ≠ k := by
  intro heq; subst heq; simp only [regNotIn, hk, Bool.not_true, Bool.false_eq_true] at h

theorem readReg64_writeReg64_notIn {OsExt VmExt : Type} (s : CpuState OsExt VmExt)
    (rd : Reg) {r : BitVec 5} (v : BitVec 64) {rs : List (BitVec 5)}
    (h : regNotIn r rs = true) (hrd : regInList rd rs = true) :
    (s.writeReg64 rd v).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  cases rd with
  | sp => rfl
  | xzr => rfl
  | gpr rd => exact readReg64_writeReg64_gpr_ne s (reg_ne_of_notIn h hrd) v

theorem regNotIn_of_callee {r : BitVec 5} {rs : List (BitVec 5)}
    (hlo : 16 ≤ r.toNat) (hhi : r.toNat ≤ 28)
    (hrs : rs.all (fun k => k.toNat < 16 || 29 ≤ k.toNat) = true) :
    regNotIn r rs = true := by
  simp only [regNotIn, Bool.not_eq_true']
  refine Bool.eq_false_iff.mpr fun hc => ?_
  have h1 := List.all_eq_true.mp hrs r (List.contains_iff_mem.mp hc)
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h1; omega

theorem regNotIn_of_lo {r : BitVec 5} {rs : List (BitVec 5)}
    (hlo : 16 ≤ r.toNat) (hrs : rs.all (fun k => k.toNat < 16) = true) :
    regNotIn r rs = true := by
  simp only [regNotIn, Bool.not_eq_true']
  refine Bool.eq_false_iff.mpr fun hc => ?_
  have h1 := List.all_eq_true.mp hrs r (List.contains_iff_mem.mp hc)
  simp only [decide_eq_true_eq] at h1; omega

theorem regNotIn_sub {r : BitVec 5} {rs1 rs2 : List (BitVec 5)}
    (h : regNotIn r rs2 = true) (hsub : rs1.all (fun k => rs2.contains k) = true) :
    regNotIn r rs1 = true := by
  simp only [regNotIn, Bool.not_eq_true'] at h ⊢
  refine Bool.eq_false_iff.mpr fun hc => ?_
  have h2 := List.all_eq_true.mp hsub r (List.contains_iff_mem.mp hc)
  rw [h] at h2; cases h2

theorem bv64_ofNat_succ_ne_zero {n : Nat} (h : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 1) ≠ 0#64 := by
  intro heq; have := congrArg BitVec.toNat heq
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h] at this; omega

theorem bv64_sub_one_ofNat {n : Nat} (h : n + 1 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 1) - BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 n := by
  rw [show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl,
      bv64_sub_ofNat (by omega) h]; rfl

theorem bv64_add_one_ofNat (n : Nat) :
    BitVec.ofNat 64 n + BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 (n + 1) := by
  rw [show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_pack]

theorem bv64_shl3_ofNat {a : Nat} (h : 8 * a < 2 ^ 64) :
    BitVec.ofNat 64 a <<< 3 = BitVec.ofNat 64 (8 * a) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]
  omega

theorem bv64_stride_shift (p : BitVec 64) (stride idx off : Nat) :
    p + BitVec.ofNat 64 stride + BitVec.ofNat 64 (idx * stride + off) =
      p + BitVec.ofNat 64 ((idx + 1) * stride + off) := by
  rw [bv64_add_ofNat_eq]; congr 1
  exact congrArg (BitVec.ofNat 64) (by rw [Nat.add_mul, Nat.one_mul]; omega)

theorem bv64_stride_shift_mul (p : BitVec 64) (stride idx off : Nat) :
    p + BitVec.ofNat 64 stride + BitVec.ofNat 64 (stride * idx + off) =
      p + BitVec.ofNat 64 (stride * (idx + 1) + off) := by
  rw [bv64_add_ofNat_eq]; congr 1
  exact congrArg (BitVec.ofNat 64) (by rw [Nat.mul_add, Nat.mul_one]; omega)

theorem bv64_stride_shift3 (p : BitVec 64) (stride idx mid off : Nat) :
    p + BitVec.ofNat 64 stride + BitVec.ofNat 64 (idx * stride + mid + off) =
      p + BitVec.ofNat 64 ((idx + 1) * stride + mid + off) := by
  rw [bv64_add_ofNat_eq]; congr 1
  exact congrArg (BitVec.ofNat 64) (by rw [Nat.add_mul, Nat.one_mul]; omega)

theorem bv64_stride_shift4 (p : BitVec 64) (stride idx a b c : Nat) :
    p + BitVec.ofNat 64 stride + BitVec.ofNat 64 (idx * stride + a + b + c) =
      p + BitVec.ofNat 64 ((idx + 1) * stride + a + b + c) := by
  rw [bv64_add_ofNat_eq]; congr 1
  exact congrArg (BitVec.ofNat 64) (by rw [Nat.add_mul, Nat.one_mul]; omega)

theorem stride_cell_lt {i n stride off : Nat} (hi : i < n) (hoff : off < stride) :
    i * stride + off < n * stride := by
  have h1 : (i + 1) * stride ≤ n * stride := Nat.mul_le_mul_right stride hi
  rw [Nat.add_mul, Nat.one_mul] at h1; omega

theorem stride_cell_le {i n stride off : Nat} (hi : i < n) (hoff : off ≤ stride) :
    i * stride + off ≤ n * stride := by
  have h1 : (i + 1) * stride ≤ n * stride := Nat.mul_le_mul_right stride hi
  rw [Nat.add_mul, Nat.one_mul] at h1; omega

theorem stride_cell_ne {i j stride a b : Nat} (ha : a < stride) (hb : b < stride)
    (hne : i ≠ j ∨ a ≠ b) : i * stride + a ≠ j * stride + b := by
  by_cases hij : i = j
  · subst hij
    rcases hne with h | h
    · exact absurd rfl h
    · omega
  · rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
    · have h1 := stride_cell_lt hlt ha; omega
    · have h1 := stride_cell_lt hgt hb; omega

theorem stride_cell_ne_zero {i stride a b : Nat} (ha : a < stride) :
    a ≠ (i + 1) * stride + b := by
  have hge : stride ≤ (i + 1) * stride := Nat.le_mul_of_pos_left stride (Nat.succ_pos i)
  omega

theorem condHolds_ls_ofNat_true {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hle : a ≤ b) :
    ConditionHolds .LS (AddWithCarry64 (BitVec.ofNat 64 a) (~~~(BitVec.ofNat 64 b)) true).2 = true := by
  rw [condHolds_ls_after_cmp64, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; exact hle

theorem condHolds_ls_ofNat_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hgt : ¬ a ≤ b) :
    ConditionHolds .LS (AddWithCarry64 (BitVec.ofNat 64 a) (~~~(BitVec.ofNat 64 b)) true).2 = false := by
  rw [condHolds_ls_after_cmp64, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; exact hgt

theorem condHolds_cs_ofNat_true {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hge : b ≤ a) :
    ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 a) (~~~(BitVec.ofNat 64 b)) true).2 = true := by
  rw [condHolds_hs_after_cmp64, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; exact hge

theorem condHolds_cs_ofNat_false {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hlt : a < b) :
    ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 a) (~~~(BitVec.ofNat 64 b)) true).2 = false := by
  rw [condHolds_hs_after_cmp64, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]; omega

theorem canRead_sub_range {m : Arm64.Memory} {base : BitVec 64} {total off len : Nat}
    (hcr : m.canRead base total = true) (hfit : off + len ≤ total) :
    m.canRead (base + BitVec.ofNat 64 off) len = true := by
  have h1 := canRead_split_add (a := off) (b := total - off)
    (by rw [Nat.add_sub_of_le (by omega)]; exact hcr)
  exact (canRead_split_add (a := len) (b := total - off - len)
    (by have : len + (total - off - len) = total - off := by omega
        rw [this]; exact h1.2)).1

theorem canWrite_sub_range {m : Arm64.Memory} {base : BitVec 64} {total off len : Nat}
    (hcw : m.canWrite base total = true) (hfit : off + len ≤ total) :
    m.canWrite (base + BitVec.ofNat 64 off) len = true := by
  have h1 := canWrite_split_add (a := off) (b := total - off)
    (by rw [Nat.add_sub_of_le (by omega)]; exact hcw)
  exact (canWrite_split_add (a := len) (b := total - off - len)
    (by have : len + (total - off - len) = total - off := by omega
        rw [this]; exact h1.2)).1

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
