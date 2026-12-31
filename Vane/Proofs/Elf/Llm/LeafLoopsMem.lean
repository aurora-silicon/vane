module

public import Vane.Proofs.Elf.Llm.StepRules
import Vane.Proofs.Elf.Core.LeafMem
import all Vane.Proofs.Elf.Llm.StepRules

/-!
# Leaf Memory Helpers (`Vane.Proofs.Elf.LlmLeafLoopsMem`)

Shared `MemFramePreserved` frame-preservation helpers, the `memReadU16Surface` readout, and the
`fn_memzero8_spec` / `fn_memcpy8_spec` leaf specifications (`pcAt 527` / `pcAt 533`), delegated to
`Vane.Proofs.Elf.Core.LeafMem` (backed by pure-Vane `Core.VaneSep`).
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
open Vane.Proofs.Elf.LlmStepRules

public section

-- ============================================================================
-- 0. Memory Frame & Address Preservation Helpers (Delegating to `Core.LeafMem`)
-- ============================================================================

abbrev MemFramePreserved (m m' : Arm64.Memory) : Prop :=
  m.KeepsFrozen m' ∧
  (∀ a, m'.perm a = m.perm a) ∧
  (∀ a, m.metaReadable a = true → m'.metaReadable a = true)

theorem MemFramePreserved.refl (m : Arm64.Memory) : MemFramePreserved m m :=
  Core.LeafMem.MemFramePreserved.refl m

theorem MemFramePreserved.trans {m1 m2 m3 : Arm64.Memory}
    (h12 : MemFramePreserved m1 m2) (h23 : MemFramePreserved m2 m3) : MemFramePreserved m1 m3 :=
  Core.LeafMem.MemFramePreserved.trans h12 h23

theorem MemFramePreserved.canRead {m m' : Arm64.Memory} (hf : MemFramePreserved m m')
    {addr : BitVec 64} {n : Nat} (hr : m.canRead addr n = true) : m'.canRead addr n = true :=
  Core.LeafMem.MemFramePreserved.canRead hf hr

theorem MemFramePreserved.canWrite {m m' : Arm64.Memory} (hf : MemFramePreserved m m')
    {addr : BitVec 64} {n : Nat} (hw : m.canWrite addr n = true) : m'.canWrite addr n = true :=
  Core.LeafMem.MemFramePreserved.canWrite hf hw

theorem MemFramePreserved.codeLoaded {m m' : Arm64.Memory} (hf : MemFramePreserved m m')
    (hc : LlmCodeLoaded m) : LlmCodeLoaded m' :=
  hc.of_keepsFrozen hf.1

theorem memFramePreserved_write8 {m : Arm64.Memory} {addr : BitVec 64} (b : BitVec 8)
    (hw : m.canWrite addr 1 = true) : MemFramePreserved m (m.write8 addr b) :=
  Core.LeafMem.memFramePreserved_write8 b hw

theorem memFramePreserved_writeBytes {m : Arm64.Memory} {addr : BitVec 64} (bs : List (BitVec 8))
    (hw : m.canWrite addr bs.length = true) : MemFramePreserved m (m.writeBytes addr bs) :=
  Core.LeafMem.memFramePreserved_writeBytes bs hw

theorem memFramePreserved_write16 {m : Arm64.Memory} {addr : BitVec 64} (v : BitVec 16)
    (hw : m.canWrite addr 2 = true) : MemFramePreserved m (m.write16 addr v) := by
  have h16 : m.write16 addr v = m.writeBytes addr (AsmCore.leBytes16 v) := by
    unfold Mem.write16 AsmCore.leBytes16; simp only [Mem.writeBytes]; rw [BitVec.add_zero]
  rw [h16]; exact Core.LeafMem.memFramePreserved_writeBytes (AsmCore.leBytes16 v) hw

theorem memFramePreserved_write32 {m : Arm64.Memory} {addr : BitVec 64} (v : BitVec 32)
    (hw : m.canWrite addr 4 = true) : MemFramePreserved m (m.write32 addr v) :=
  Core.LeafMem.memFramePreserved_write32 v hw

theorem memFramePreserved_write64 {m : Arm64.Memory} {addr : BitVec 64} (v : BitVec 64)
    (hw : m.canWrite addr 8 = true) : MemFramePreserved m (m.write64 addr v) :=
  Core.LeafMem.memFramePreserved_write64 v hw

theorem bv64_add_ofNat_eq (base : BitVec 64) (a b : Nat) :
    base + BitVec.ofNat 64 a + BitVec.ofNat 64 b = base + BitVec.ofNat 64 (a + b) :=
  Core.LeafMem.bv64_add_ofNat_eq base a b

theorem bv64_add_ne_of_lt {base : BitVec 64} {a b : Nat}
    (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    base + BitVec.ofNat 64 a ≠ base + BitVec.ofNat 64 b :=
  Core.LeafMem.bv64_add_ne_of_lt ha hb hne

theorem canWrite_split_add {m : Arm64.Memory} {addr : BitVec 64} {a b : Nat}
    (hw : m.canWrite addr (a + b) = true) :
    m.canWrite addr a = true ∧ m.canWrite (addr + BitVec.ofNat 64 a) b = true :=
  Core.LeafMem.canWrite_split_add hw

theorem canRead_split_add {m : Arm64.Memory} {addr : BitVec 64} {a b : Nat}
    (hr : m.canRead addr (a + b) = true) :
    m.canRead addr a = true ∧ m.canRead (addr + BitVec.ofNat 64 a) b = true :=
  Core.LeafMem.canRead_split_add hr

theorem write64_read8_disjoint (m : Arm64.Memory) (dst a : BitVec 64) (v : BitVec 64)
    (hdisj : ∀ k < 8, a ≠ dst + BitVec.ofNat 64 k) :
    (m.write64 dst v).read8 a = m.read8 a :=
  read8_write64_ne m v hdisj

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
-- 1. `fn_memzero8` (`pcAt 527`) & `fn_memcpy8` (`pcAt 533`, via `Core.LeafMem`)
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
      VaneServerStepReachesTrace target done s tr :=
  fun hqLt hrun hpc hcode hx0 hx1 hlr hcw hcont =>
    Core.LeafMem.fn_memzero8_core (pcBase := 527) q hqLt hrun hpc
      (fun _ hkf =>
        let hc := hcode.of_keepsFrozen hkf
        ⟨hc.fetch_eq (by decide) rfl, hc.fetch_eq (by decide) rfl, hc.fetch_eq (by decide) rfl,
         hc.fetch_eq (by decide) rfl, hc.fetch_eq (by decide) rfl, hc.fetch_eq (by decide) rfl⟩)
      hx0 hx1 hlr hcw hcont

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
      VaneServerStepReachesTrace target done s tr :=
  fun hqLt hdisj hrun hpc hcode hx0 hx1 hx2 hlr hcw hcr hcont =>
    Core.LeafMem.fn_memcpy8_core (pcBase := 533) (scratch := 9#5) q hqLt hdisj hrun hpc
      (fun _ hkf =>
        let hc := hcode.of_keepsFrozen hkf
        ⟨hc.fetch_eq (by decide) rfl, hc.fetch_eq (by decide) rfl, hc.fetch_eq (by decide) rfl,
         hc.fetch_eq (by decide) rfl, hc.fetch_eq (by decide) rfl, hc.fetch_eq (by decide) rfl,
         hc.fetch_eq (by decide) rfl, hc.fetch_eq (by decide) rfl⟩)
      hx0 hx1 hx2 hlr hcw hcr hcont

end

end Vane.Proofs.Elf.LlmLeafLoops
