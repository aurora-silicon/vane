module

public import Vane.Proofs.Elf.LlmStepRules
import all Vane.Proofs.Elf.LlmStepRules
import Vane.Proofs.Elf.ServerStepComb

public section

/-!
# Leaf Memory Helpers (`Vane.Proofs.Elf.LlmLeafLoopsMem`)

Shared `MemFramePreserved` frame-preservation helpers, the `memReadU16Surface` readout, and the
`fn_memzero8_spec` / `fn_memcpy8_spec` leaf specifications (`pcAt 527` / `pcAt 533`). Submodule
of `Vane.Proofs.Elf.LlmLeafLoops`.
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

theorem memFramePreserved_write16 {m : Arm64.Memory} {addr : BitVec 64} (v : BitVec 16)
    (hw : m.canWrite addr 2 = true) :
    MemFramePreserved m (m.write16 addr v) := by
  unfold Mem.write16
  have h0 := memFramePreserved_write8 (m := m) (addr := addr + 0#64) (v.extractLsb' 0 8)
    (canWrite_at hw (k := 0) (by omega))
  have h1 := memFramePreserved_write8 (m := m.write8 (addr + 0#64) _) (addr := addr + 1#64)
    (v.extractLsb' 8 8) (h0.canWrite (canWrite_at hw (k := 1) (by omega)))
  exact h0.trans h1

theorem memFramePreserved_write32 {m : Arm64.Memory} {addr : BitVec 64} (v : BitVec 32)
    (hw : m.canWrite addr 4 = true) :
    MemFramePreserved m (m.write32 addr v) := by
  unfold Mem.write32
  have h0 := memFramePreserved_write8 (m := m) (addr := addr + 0#64) (v.extractLsb' 0 8) (canWrite_at hw (k := 0) (by omega))
  have h1 := h0.trans (memFramePreserved_write8 (addr := addr + 1#64) (v.extractLsb' 8 8) (h0.canWrite (canWrite_at hw (k := 1) (by omega))))
  have h2 := h1.trans (memFramePreserved_write8 (addr := addr + 2#64) (v.extractLsb' 16 8) (h1.canWrite (canWrite_at hw (k := 2) (by omega))))
  exact h2.trans (memFramePreserved_write8 (addr := addr + 3#64) (v.extractLsb' 24 8) (h2.canWrite (canWrite_at hw (k := 3) (by omega))))

theorem memFramePreserved_write64 {m : Arm64.Memory} {addr : BitVec 64} (v : BitVec 64)
    (hw : m.canWrite addr 8 = true) :
    MemFramePreserved m (m.write64 addr v) := by
  unfold Mem.write64
  have h0 := memFramePreserved_write8 (m := m) (addr := addr + 0#64) (v.extractLsb' 0 8) (canWrite_at hw (k := 0) (by omega))
  have h1 := h0.trans (memFramePreserved_write8 (addr := addr + 1#64) (v.extractLsb' 8 8) (h0.canWrite (canWrite_at hw (k := 1) (by omega))))
  have h2 := h1.trans (memFramePreserved_write8 (addr := addr + 2#64) (v.extractLsb' 16 8) (h1.canWrite (canWrite_at hw (k := 2) (by omega))))
  have h3 := h2.trans (memFramePreserved_write8 (addr := addr + 3#64) (v.extractLsb' 24 8) (h2.canWrite (canWrite_at hw (k := 3) (by omega))))
  have h4 := h3.trans (memFramePreserved_write8 (addr := addr + 4#64) (v.extractLsb' 32 8) (h3.canWrite (canWrite_at hw (k := 4) (by omega))))
  have h5 := h4.trans (memFramePreserved_write8 (addr := addr + 5#64) (v.extractLsb' 40 8) (h4.canWrite (canWrite_at hw (k := 5) (by omega))))
  have h6 := h5.trans (memFramePreserved_write8 (addr := addr + 6#64) (v.extractLsb' 48 8) (h5.canWrite (canWrite_at hw (k := 6) (by omega))))
  exact h6.trans (memFramePreserved_write8 (addr := addr + 7#64) (v.extractLsb' 56 8) (h6.canWrite (canWrite_at hw (k := 7) (by omega))))

theorem memFramePreserved_writeBytes {m : Arm64.Memory} {addr : BitVec 64} (bs : List (BitVec 8))
    (hw : m.canWrite addr bs.length = true) :
    MemFramePreserved m (m.writeBytes addr bs) := by
  induction bs generalizing m addr with
  | nil => exact MemFramePreserved.refl m
  | cons b rest ih =>
    rcases canWrite_split hw with ⟨h0, hrest⟩
    have hf0 := memFramePreserved_write8 b h0
    exact hf0.trans (ih (hf0.canWrite hrest))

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
  have hne : ∀ a b : Nat, a < 8 → b < 8 → a ≠ b →
      addr + BitVec.ofNat 64 a ≠ addr + BitVec.ofNat 64 b := fun a b ha hb h =>
    bv64_add_ne_of_lt (by omega) (by omega) h
  unfold Mem.write64
  match j with
  | 0 =>
    rw [write8_read8_ne _ (hne 0 7 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 0 6 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 0 5 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 0 4 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 0 3 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 0 2 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 0 1 (by omega) (by omega) (by omega)),
        write8_read8_self]
  | 1 =>
    rw [write8_read8_ne _ (hne 1 7 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 1 6 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 1 5 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 1 4 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 1 3 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 1 2 (by omega) (by omega) (by omega)),
        write8_read8_self]
  | 2 =>
    rw [write8_read8_ne _ (hne 2 7 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 2 6 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 2 5 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 2 4 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 2 3 (by omega) (by omega) (by omega)),
        write8_read8_self]
  | 3 =>
    rw [write8_read8_ne _ (hne 3 7 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 3 6 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 3 5 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 3 4 (by omega) (by omega) (by omega)),
        write8_read8_self]
  | 4 =>
    rw [write8_read8_ne _ (hne 4 7 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 4 6 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 4 5 (by omega) (by omega) (by omega)),
        write8_read8_self]
  | 5 =>
    rw [write8_read8_ne _ (hne 5 7 (by omega) (by omega) (by omega)),
        write8_read8_ne _ (hne 5 6 (by omega) (by omega) (by omega)),
        write8_read8_self]
  | 6 =>
    rw [write8_read8_ne _ (hne 6 7 (by omega) (by omega) (by omega)),
        write8_read8_self]
  | 7 => exact write8_read8_self _ _ _
  | _ + 8 => omega

theorem write64_zero_read8 {m : Arm64.Memory} {addr : BitVec 64} {j : Nat} (hj : j < 8) :
    (m.write64 addr 0#64).read8 (addr + BitVec.ofNat 64 j) = 0#8 := by
  rw [write64_read8_at m addr 0#64 hj]; apply BitVec.eq_of_toNat_eq; simp

theorem write64_read64_read8 {m : Arm64.Memory} {dst src : BitVec 64} {j : Nat} (hj : j < 8) :
    (m.write64 dst (m.read64 src)).read8 (dst + BitVec.ofNat 64 j) = m.read8 (src + BitVec.ofNat 64 j) := by
  rw [write64_read8_at m dst (m.read64 src) hj]; unfold Mem.read64
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_append, hi, decide_true, Bool.true_and]
  match j with
  | 0 => simp [hi]
  | 1 => simp [hi, show ¬ (8 + i < 8) by omega]
  | 2 => simp [hi, show ¬ (16 + i < 8) by omega, show ¬ (16 + i - 8 < 8) by omega, show 16 + i - 8 - 8 = i by omega]
  | 3 => simp [hi, show ¬ (24 + i < 8) by omega, show ¬ (24 + i - 8 < 8) by omega, show ¬ (24 + i - 8 - 8 < 8) by omega, show 24 + i - 8 - 8 - 8 = i by omega]
  | 4 => simp [hi, show ¬ (32 + i < 8) by omega, show ¬ (32 + i - 8 < 8) by omega, show ¬ (32 + i - 8 - 8 < 8) by omega, show ¬ (32 + i - 8 - 8 - 8 < 8) by omega, show 32 + i - 8 - 8 - 8 - 8 = i by omega]
  | 5 => simp [hi, show ¬ (40 + i < 8) by omega, show ¬ (40 + i - 8 < 8) by omega, show ¬ (40 + i - 8 - 8 < 8) by omega, show ¬ (40 + i - 8 - 8 - 8 < 8) by omega, show ¬ (40 + i - 8 - 8 - 8 - 8 < 8) by omega, show 40 + i - 8 - 8 - 8 - 8 - 8 = i by omega]
  | 6 => simp [hi, show ¬ (48 + i < 8) by omega, show ¬ (48 + i - 8 < 8) by omega, show ¬ (48 + i - 8 - 8 < 8) by omega, show ¬ (48 + i - 8 - 8 - 8 < 8) by omega, show ¬ (48 + i - 8 - 8 - 8 - 8 < 8) by omega, show ¬ (48 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show 48 + i - 8 - 8 - 8 - 8 - 8 - 8 = i by omega]
  | 7 => simp [show ¬ (56 + i < 8) by omega, show ¬ (56 + i - 8 < 8) by omega, show ¬ (56 + i - 8 - 8 < 8) by omega, show ¬ (56 + i - 8 - 8 - 8 < 8) by omega, show ¬ (56 + i - 8 - 8 - 8 - 8 < 8) by omega, show ¬ (56 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show ¬ (56 + i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega, show 56 + i - 8 - 8 - 8 - 8 - 8 - 8 - 8 = i by omega]
  | _ + 8 => omega

theorem write64_read8_disjoint (m : Arm64.Memory) (dst a : BitVec 64) (v : BitVec 64)
    (hdisj : ∀ k < 8, a ≠ dst + BitVec.ofNat 64 k) :
    (m.write64 dst v).read8 a = m.read8 a := by
  unfold Mem.write64
  rw [write8_read8_ne _ (hdisj 7 (by omega)),
      write8_read8_ne _ (hdisj 6 (by omega)),
      write8_read8_ne _ (hdisj 5 (by omega)),
      write8_read8_ne _ (hdisj 4 (by omega)),
      write8_read8_ne _ (hdisj 3 (by omega)),
      write8_read8_ne _ (hdisj 2 (by omega)),
      write8_read8_ne _ (hdisj 1 (by omega)),
      write8_read8_ne _ (hdisj 0 (by omega))]

theorem canWrite_split_add {m : Arm64.Memory} {addr : BitVec 64} {a b : Nat}
    (hw : m.canWrite addr (a + b) = true) :
    m.canWrite addr a = true ∧ m.canWrite (addr + BitVec.ofNat 64 a) b = true := by
  induction a generalizing addr with
  | zero => exact ⟨rfl, by simpa using hw⟩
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
    · have hadd : addr + 1#64 + BitVec.ofNat 64 k = addr + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat, Nat.add_comm]
      rwa [hadd] at hkb

theorem canRead_split_add {m : Arm64.Memory} {addr : BitVec 64} {a b : Nat}
    (hr : m.canRead addr (a + b) = true) :
    m.canRead addr a = true ∧ m.canRead (addr + BitVec.ofNat 64 a) b = true := by
  induction a generalizing addr with
  | zero => exact ⟨rfl, by simpa using hr⟩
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
    · have hadd : addr + 1#64 + BitVec.ofNat 64 k = addr + BitVec.ofNat 64 (k + 1) := by
        rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat, Nat.add_comm]
      rwa [hadd] at hkb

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

-- ============================================================================
-- 1. `fn_memzero8` (`pcAt 527`)
-- ============================================================================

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
  induction q with
  | zero =>
    intro s tr dst retPc _ hrun hpc hcode hx0 hx1 hlr _ hcont
    refine ls_cbz_true 527 532 .x1 0x14#64 hrun hpc hcode (by simpa using hx1) ?_
    refine ls_ret 532 retPc (by simp [hrun]) rfl hcode (by simp [hlr]) ?_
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
    refine ls_cbz_false 527 .x1 0x14#64 hrun hpc hcode (by rw [hx1]; exact hne) ?_
    refine ls_str64 528 .xzr .x0 0#64 dst 0#64 (by simp [hrun]) rfl hcode
      (by simp [hx0]) rfl hcwSplit.1 ?_
    have hf1 := memFramePreserved_write64 (m := s.cpu.mem) (addr := dst) 0#64 hcwSplit.1
    have hcode1 := hf1.codeLoaded hcode
    refine ls_addImm 529 .x0 .x0 8#12 false (dst + 8#64) (by simp [hrun]) rfl hcode1
      (by simp [hx0]) ?_
    refine ls_subImm 530 .x1 .x1 8#12 false (BitVec.ofNat 64 (8 * q')) (by simp [hrun]) rfl hcode1
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            show (1#5 == 31#5) = false by decide, show (1#5 == 0#5) = false by decide,
            Bool.false_eq_true, ↓reduceIte, setMem_readReg64, hx1,
            show BitVec.zeroExtend 64 8#12 = BitVec.ofNat 64 8 from rfl]
          rw [bv64_sub_ofNat (by omega) hqLt]; congr 1) ?_
    refine ls_b 531 527 0xfffffffffffffff0#64 (by simp [hrun]) rfl hcode1 ?_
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
          rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq]
          congr 2; omega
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
-- 2. `fn_memcpy8` (`pcAt 533`)
-- ============================================================================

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
  induction q with
  | zero =>
    intro s tr dst src retPc _ _ hrun hpc hcode hx0 hx1 hx2 hlr _ _ hcont
    refine ls_cbz_true 533 540 .x2 0x1c#64 hrun hpc hcode (by simpa using hx2) ?_
    refine ls_ret 540 retPc (by simp [hrun]) rfl hcode (by simp [hlr]) ?_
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
    refine ls_cbz_false 533 .x2 0x1c#64 hrun hpc hcode (by rw [hx2]; exact hne) ?_
    refine ls_ldr64 534 .x9 .x1 0#64 src (s.cpu.mem.read64 src) (by simp [hrun]) rfl hcode
      (by simp [hx1]) hcrSplit.1 rfl ?_
    refine ls_str64 535 .x9 .x0 0#64 dst (s.cpu.mem.read64 src) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx0]) (by simp [readReg64_writeReg64_gpr]) hcwSplit.1 ?_
    have hf1 := memFramePreserved_write64 (m := s.cpu.mem) (addr := dst) (s.cpu.mem.read64 src) hcwSplit.1
    have hcode1 := hf1.codeLoaded hcode
    refine ls_addImm 536 .x0 .x0 8#12 false (dst + 8#64) (by simp [hrun]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr, hx0]) ?_
    refine ls_addImm 537 .x1 .x1 8#12 false (src + 8#64) (by simp [hrun]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr, hx1]) ?_
    refine ls_subImm 538 .x2 .x2 8#12 false (BitVec.ofNat 64 (8 * q')) (by simp [hrun]) rfl hcode1
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            show (2#5 == 31#5) = false by decide,
            show (2#5 == 1#5) = false by decide, show (2#5 == 0#5) = false by decide,
            show (2#5 == 9#5) = false by decide, Bool.false_eq_true, ↓reduceIte, setMem_readReg64, hx2,
            show BitVec.zeroExtend 64 8#12 = BitVec.ofNat 64 8 from rfl]
          rw [bv64_sub_ofNat (by omega) hqLt]; congr 1) ?_
    refine ls_b 539 533 0xffffffffffffffe8#64 (by simp [hrun]) rfl hcode1 ?_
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
    · intro r hr0 hr1 hr2 hr9
      rw [hreg' r hr0 hr1 hr2 hr9, hs1]
      by_cases h31 : r = 31#5
      · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne hr0,
          beq_false_of_ne hr1, beq_false_of_ne hr2, beq_false_of_ne hr9]

end Vane.Proofs.Elf.LlmLeafLoops
