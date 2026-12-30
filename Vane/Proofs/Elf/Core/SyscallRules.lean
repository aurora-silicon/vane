module

public import Vane.Spec.Drivers.AneH17Types
import Vane.Proofs.Elf.Core.StepRules

public section

/-!
# ANE `ioctl` Memory Preservation Helpers (`Vane.Proofs.Elf.SyscallRules`)

Frozen-memory and disjoint-address preservation lemmas for the `accel/ane` `ioctl` memory writers
(`writeU32List`, `writeU64List`, `writeH16LoadExtSurfaceInfo`, `writeExecOutputSurfaces`) and
`checkExecBuffers`, reused by `ServerSyscalls` and `ServerLoadLoop`.
-/

namespace Vane.Proofs.Elf.SyscallRules

open AsmCore
open Arm64
open Vane.Hwx
open Vane.Verify
open Vane.Sections
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Proofs.Elf.StepRules

-- ============================================================================
-- 1. Frozen-Memory Preservation for ANE `ioctl` Memory Writers
-- ============================================================================

theorem writeU32List_cells_of_frozen (m : Arm64.Memory) (addr : BitVec 64)
    (ws : List (BitVec 32)) (a : BitVec 64)
    (hw : m.canWrite addr (4 * ws.length) = true) (hfr : m.Frozen a) :
    (writeU32List m addr ws).cells a = m.cells a := by
  induction ws generalizing m addr with
  | nil => rfl
  | cons w rest ih =>
    simp only [writeU32List]
    have hw4 : m.canWrite addr 4 = true := by
      simpa using canWrite_subrange hw (off := 0) (sub := 4) (by simp; omega)
    have hrest : m.canWrite (addr + 4#64) (4 * rest.length) = true :=
      canWrite_subrange hw (off := 4) (sub := 4 * rest.length) (by simp; omega)
    have hperm : ∀ x, (m.write32 addr w).perm x = m.perm x := by
      intro x; unfold Mem.write32; simp only [write8_perm]
    have hfr1 : (m.write32 addr w).Frozen a := by unfold Mem.Frozen at hfr ⊢; rw [hperm]; exact hfr
    have hrest1 : (m.write32 addr w).canWrite (addr + 4#64) (4 * rest.length) = true := by
      rw [canWrite_eq_of_perm_eq hperm]; exact hrest
    exact (ih _ _ hrest1 hfr1).trans (write32_cells_of_frozen m w hw4 hfr)

theorem writeU64List_cells_of_frozen (m : Arm64.Memory) (addr : BitVec 64)
    (ws : List (BitVec 64)) (a : BitVec 64)
    (hw : m.canWrite addr (8 * ws.length) = true) (hfr : m.Frozen a) :
    (writeU64List m addr ws).cells a = m.cells a := by
  induction ws generalizing m addr with
  | nil => rfl
  | cons w rest ih =>
    simp only [writeU64List]
    have hw8 : m.canWrite addr 8 = true := by
      simpa using canWrite_subrange hw (off := 0) (sub := 8) (by simp; omega)
    have hrest : m.canWrite (addr + 8#64) (8 * rest.length) = true :=
      canWrite_subrange hw (off := 8) (sub := 8 * rest.length) (by simp; omega)
    have hperm : ∀ x, (m.write64 addr w).perm x = m.perm x := by
      intro x; unfold Mem.write64; simp only [write8_perm]
    have hfr1 : (m.write64 addr w).Frozen a := by unfold Mem.Frozen at hfr ⊢; rw [hperm]; exact hfr
    have hrest1 : (m.write64 addr w).canWrite (addr + 8#64) (8 * rest.length) = true := by
      rw [canWrite_eq_of_perm_eq hperm]; exact hrest
    exact (ih _ _ hrest1 hfr1).trans (write64_cells_of_frozen m w hw8 hfr)

theorem writeH16LoadExtSurfaceInfo_cells_of_frozen (m : Arm64.Memory)
    (argPtr : BitVec 64) (surfaces : Array ValidatedSurface) (a : BitVec 64)
    (hw : m.canWrite argPtr H16_LOAD_EXT_ARGS_SIZE = true) (hfr : m.Frozen a) :
    (writeH16LoadExtSurfaceInfo m argPtr surfaces).cells a = m.cells a := by
  unfold writeH16LoadExtSurfaceInfo
  dsimp only []
  have hw0 : m.canWrite (argPtr + 0x20#64) 4 = true := canWrite_subrange hw (by decide)
  have hw1 : m.canWrite (argPtr + 0x28#64) 32 = true := canWrite_subrange hw (by decide)
  have hw2 : m.canWrite (argPtr + 0x48#64) 16 = true := canWrite_subrange hw (by decide)
  have hw3 : m.canWrite (argPtr + 0x58#64) 96 = true := canWrite_subrange hw (by decide)
  have hw4 : m.canWrite (argPtr + 0xb8#64) 48 = true := canWrite_subrange hw (by decide)
  have hp_w32 : ∀ (m' : Arm64.Memory) p v x, (m'.write32 p v).perm x = m'.perm x := by
    intro m' p v x; unfold Mem.write32; simp only [write8_perm]
  have hp_w64 : ∀ (m' : Arm64.Memory) p v x, (m'.write64 p v).perm x = m'.perm x := by
    intro m' p v x; unfold Mem.write64; simp only [write8_perm]
  have hp_u32 : ∀ (m' : Arm64.Memory) p ws x, (writeU32List m' p ws).perm x = m'.perm x := by
    intro m' p ws x; induction ws generalizing m' p with
    | nil => rfl | cons w r ih => rw [writeU32List, ih, hp_w32]
  have hp_u64 : ∀ (m' : Arm64.Memory) p ws x, (writeU64List m' p ws).perm x = m'.perm x := by
    intro m' p ws x; induction ws generalizing m' p with
    | nil => rfl | cons w r ih => rw [writeU64List, ih, hp_w64]
  let m1 := m.write32 (argPtr + 0x20#64) (BitVec.ofNat 32 surfaces.toList.length)
  have hp1 : ∀ x, m1.perm x = m.perm x := fun x => hp_w32 m _ _ x
  have hc1 : m1.cells a = m.cells a := write32_cells_of_frozen m _ hw0 hfr
  let primSpan := (surfaces.toList.take ANE_MAX_SURFACES).map (fun s => BitVec.ofNat 64 s.span.toNat)
  let p1 := primSpan ++ List.replicate (ANE_MAX_SURFACES - primSpan.length) 0#64
  let m2 := writeU64List m1 (argPtr + 0x28#64) p1
  have hp2 : ∀ x, m2.perm x = m.perm x := fun x => (hp_u64 m1 _ _ x).trans (hp1 x)
  have hc2 : m2.cells a = m.cells a :=
    (writeU64List_cells_of_frozen m1 (argPtr + 0x28#64) p1 a
      (by rw [canWrite_eq_of_perm_eq hp1, show 8 * p1.length = 32 by simp [p1, primSpan, ANE_MAX_SURFACES]; omega]; exact hw1)
      (by unfold Mem.Frozen at hfr ⊢; rw [hp1]; exact hfr)).trans hc1
  let primDir := (surfaces.toList.take ANE_MAX_SURFACES).map (fun s => BitVec.ofNat 32 s.direction.toUInt32.toNat)
  let p2 := primDir ++ List.replicate (ANE_MAX_SURFACES - primDir.length) 0#32
  let m3 := writeU32List m2 (argPtr + 0x48#64) p2
  have hp3 : ∀ x, m3.perm x = m.perm x := fun x => (hp_u32 m2 _ _ x).trans (hp2 x)
  have hc3 : m3.cells a = m.cells a :=
    (writeU32List_cells_of_frozen m2 (argPtr + 0x48#64) p2 a
      (by rw [canWrite_eq_of_perm_eq hp2, show 4 * p2.length = 16 by simp [p2, primDir, ANE_MAX_SURFACES]; omega]; exact hw2)
      (by unfold Mem.Frozen at hfr ⊢; rw [hp2]; exact hfr)).trans hc2
  let extSpan := ((surfaces.toList.drop ANE_MAX_SURFACES).take ANE_MAX_SURFACES_EXT).map (fun s => BitVec.ofNat 64 s.span.toNat)
  let p3 := extSpan ++ List.replicate (ANE_MAX_SURFACES_EXT - extSpan.length) 0#64
  let m4 := writeU64List m3 (argPtr + 0x58#64) p3
  have hp4 : ∀ x, m4.perm x = m.perm x := fun x => (hp_u64 m3 _ _ x).trans (hp3 x)
  have hc4 : m4.cells a = m.cells a :=
    (writeU64List_cells_of_frozen m3 (argPtr + 0x58#64) p3 a
      (by rw [canWrite_eq_of_perm_eq hp3, show 8 * p3.length = 96 by simp [p3, extSpan, ANE_MAX_SURFACES_EXT]; omega]; exact hw3)
      (by unfold Mem.Frozen at hfr ⊢; rw [hp3]; exact hfr)).trans hc3
  let extDir := ((surfaces.toList.drop ANE_MAX_SURFACES).take ANE_MAX_SURFACES_EXT).map (fun s => BitVec.ofNat 32 s.direction.toUInt32.toNat)
  let p4 := extDir ++ List.replicate (ANE_MAX_SURFACES_EXT - extDir.length) 0#32
  exact (writeU32List_cells_of_frozen m4 (argPtr + 0xb8#64) p4 a
      (by rw [canWrite_eq_of_perm_eq hp4, show 4 * p4.length = 48 by simp [p4, extDir, ANE_MAX_SURFACES_EXT]; omega]; exact hw4)
      (by unfold Mem.Frozen at hfr ⊢; rw [hp4]; exact hfr)).trans hc4

theorem checkExecBuffers_writeBytes_ok (m : Arm64.Memory) (base : BitVec 64)
    (bs : List (BitVec 8)) (ps : List (ValidatedSurface × H16Buffer))
    (h : checkExecBuffers m ps = .ok) :
    checkExecBuffers (m.writeBytes base bs) ps = .ok := by
  induction ps with
  | nil => rfl
  | cons pair rest ih =>
    rcases pair with ⟨surf, buf⟩
    unfold checkExecBuffers at h ⊢
    by_cases h1 : (buf.size.toNat != surf.span.toNat) = true
    · simp [h1] at h
    by_cases h2 : (!userRangeOk buf.ptr buf.size.toNat) = true
    · simp [h1, h2] at h
    simp only [h1, h2] at h ⊢
    cases hdir : surf.direction with
    | input =>
      simp only [hdir] at h ⊢
      by_cases hr : m.canRead buf.ptr buf.size.toNat = true
      · simp only [hr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
        have hr' := writeBytes_canRead_of_canRead m base bs buf.ptr buf.size.toNat hr
        simp only [hr', Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        exact ih h
      · have hrF : m.canRead buf.ptr buf.size.toNat = false := by
          cases hc : m.canRead buf.ptr buf.size.toNat <;> simp [hc] at hr ⊢
        simp [hrF] at h
    | output =>
      simp only [hdir, writeBytes_canWrite] at h ⊢
      by_cases hw : m.canWrite buf.ptr buf.size.toNat = true
      · simp only [hw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact ih h
      · have hwF : m.canWrite buf.ptr buf.size.toNat = false := by
          cases hc : m.canWrite buf.ptr buf.size.toNat <;> simp [hc] at hw ⊢
        simp [hwF] at h

theorem writeExecOutputSurfaces_cells_of_frozen (m m' : Arm64.Memory)
    (pairs : List (ValidatedSurface × H16Buffer)) (outs : List (Surface UInt16))
    (hchk : checkExecBuffers m pairs = .ok)
    (hwr : writeExecOutputSurfaces m pairs outs = some m') :
    ∀ a, m.Frozen a → m'.cells a = m.cells a := by
  induction pairs generalizing m outs with
  | nil =>
    cases outs with
    | nil => simp [writeExecOutputSurfaces] at hwr; subst hwr; intro _ _; rfl
    | cons _ _ => simp [writeExecOutputSurfaces] at hwr
  | cons pair rest ih =>
    rcases pair with ⟨surf, buf⟩
    unfold checkExecBuffers at hchk
    by_cases h1 : (buf.size.toNat != surf.span.toNat) = true
    · simp [h1] at hchk
    by_cases h2 : (!userRangeOk buf.ptr buf.size.toNat) = true
    · simp [h1, h2] at hchk
    simp only [h1, h2] at hchk
    cases hdir : surf.direction with
    | input =>
      simp only [hdir] at hchk
      by_cases hacc : (!m.canRead buf.ptr buf.size.toNat) = true
      · simp [hacc] at hchk
      simp only [hacc] at hchk
      simp only [writeExecOutputSurfaces, hdir] at hwr
      exact ih m outs hchk hwr
    | output =>
      simp only [hdir] at hchk
      by_cases hacc : (!m.canWrite buf.ptr buf.size.toNat) = true
      · simp [hacc] at hchk
      have hcw : m.canWrite buf.ptr buf.size.toNat = true := by
        cases hc : m.canWrite buf.ptr buf.size.toNat <;> simp [hc] at hacc ⊢
      simp only [hacc] at hchk
      simp only [writeExecOutputSurfaces, hdir] at hwr
      cases outs with
      | nil => cases hwr
      | cons outSurf restOuts =>
        by_cases hlen : ((byteArrayToBytes (bytesOfSurface outSurf)).length == buf.size.toNat) = true
        · simp only [hlen, ↓reduceIte] at hwr
          have hlenEq : (byteArrayToBytes (bytesOfSurface outSurf)).length = buf.size.toNat :=
            beq_iff_eq.mp hlen
          have hchk1 := checkExecBuffers_writeBytes_ok m buf.ptr (byteArrayToBytes (bytesOfSurface outSurf)) rest hchk
          intro a hfr
          have hfr1 : (m.writeBytes buf.ptr (byteArrayToBytes (bytesOfSurface outSurf))).Frozen a := by
            unfold Mem.Frozen at hfr ⊢; rw [writeBytes_perm]; exact hfr
          have htail := ih _ restOuts hchk1 hwr a hfr1
          have hhead := writeBytes_cells_of_frozen m (byteArrayToBytes (bytesOfSurface outSurf))
            (by rw [hlenEq]; exact hcw) hfr
          exact htail.trans hhead
        · simp [hlen] at hwr

theorem read8_writeU32List_ne (m : Arm64.Memory) {addr a : Nat} (ws : List (BitVec 32))
    (hdisj : a < addr ∨ addr + 4 * ws.length ≤ a) (h1 : addr + 4 * ws.length < 2 ^ 64) (h2 : a < 2 ^ 64) :
    (writeU32List m (BitVec.ofNat 64 addr) ws).read8 (BitVec.ofNat 64 a) = m.read8 (BitVec.ofNat 64 a) := by
  have hadd : ∀ x y : Nat, BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) := fun x y =>
    BitVec.eq_of_toNat_eq (by simp [Nat.add_mod])
  induction ws generalizing m addr with
  | nil => rfl
  | cons w rest ih =>
    simp only [writeU32List]
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, hadd]
    have hrest := ih (m.write32 (BitVec.ofNat 64 addr) w) (addr := addr + 4)
      (by simp at hdisj; omega) (by simp at h1; omega)
    rw [hrest]
    apply read8_write32_ne; intro k hk
    rw [hadd]
    exact bss_addr_ne_of_disjoint (by simp at hdisj; omega) h2 (by simp at h1; omega)

theorem read8_writeU64List_ne (m : Arm64.Memory) {addr a : Nat} (ws : List (BitVec 64))
    (hdisj : a < addr ∨ addr + 8 * ws.length ≤ a) (h1 : addr + 8 * ws.length < 2 ^ 64) (h2 : a < 2 ^ 64) :
    (writeU64List m (BitVec.ofNat 64 addr) ws).read8 (BitVec.ofNat 64 a) = m.read8 (BitVec.ofNat 64 a) := by
  have hadd : ∀ x y : Nat, BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) := fun x y =>
    BitVec.eq_of_toNat_eq (by simp [Nat.add_mod])
  induction ws generalizing m addr with
  | nil => rfl
  | cons w rest ih =>
    simp only [writeU64List]
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hadd]
    have hrest := ih (m.write64 (BitVec.ofNat 64 addr) w) (addr := addr + 8)
      (by simp at hdisj; omega) (by simp at h1; omega)
    rw [hrest]
    apply read8_write64_ne; intro k hk
    rw [hadd]
    exact bss_addr_ne_of_disjoint (by simp at hdisj; omega) h2 (by simp at h1; omega)

theorem read8_writeH16LoadExtSurfaceInfo_ne (m : Arm64.Memory) {argPtr a : Nat}
    (surfaces : Array ValidatedSurface)
    (hdisj : a < argPtr ∨ argPtr + H16_LOAD_EXT_ARGS_SIZE ≤ a)
    (h1 : argPtr + H16_LOAD_EXT_ARGS_SIZE < 2 ^ 64) (h2 : a < 2 ^ 64) :
    (Vane.Spec.Drivers.AneH17.writeH16LoadExtSurfaceInfo m (BitVec.ofNat 64 argPtr) surfaces).read8 (BitVec.ofNat 64 a) =
      m.read8 (BitVec.ofNat 64 a) := by
  have hadd : ∀ x y : Nat, BitVec.ofNat 64 x + BitVec.ofNat 64 y = BitVec.ofNat 64 (x + y) := fun x y =>
    BitVec.eq_of_toNat_eq (by simp [Nat.add_mod])
  unfold Vane.Spec.Drivers.AneH17.writeH16LoadExtSurfaceInfo; dsimp only []
  have hsz : H16_LOAD_EXT_ARGS_SIZE = 248 := rfl
  have hl1 : (((surfaces.toList.take ANE_MAX_SURFACES).map fun s => BitVec.ofNat 64 s.span.toNat) ++
      List.replicate (ANE_MAX_SURFACES - ((surfaces.toList.take ANE_MAX_SURFACES).map fun s => BitVec.ofNat 64 s.span.toNat).length) 0#64).length = 4 := by
    simp [ANE_MAX_SURFACES]; omega
  have hl2 : (((surfaces.toList.take ANE_MAX_SURFACES).map fun s => BitVec.ofNat 32 s.direction.toUInt32.toNat) ++
      List.replicate (ANE_MAX_SURFACES - ((surfaces.toList.take ANE_MAX_SURFACES).map fun s => BitVec.ofNat 32 s.direction.toUInt32.toNat).length) 0#32).length = 4 := by
    simp [ANE_MAX_SURFACES]; omega
  have hl3 : ((((surfaces.toList.drop ANE_MAX_SURFACES).take ANE_MAX_SURFACES_EXT).map fun s => BitVec.ofNat 64 s.span.toNat) ++
      List.replicate (ANE_MAX_SURFACES_EXT - (((surfaces.toList.drop ANE_MAX_SURFACES).take ANE_MAX_SURFACES_EXT).map fun s => BitVec.ofNat 64 s.span.toNat).length) 0#64).length = 12 := by
    simp [ANE_MAX_SURFACES_EXT]; omega
  have hl4 : ((((surfaces.toList.drop ANE_MAX_SURFACES).take ANE_MAX_SURFACES_EXT).map fun s => BitVec.ofNat 32 s.direction.toUInt32.toNat) ++
      List.replicate (ANE_MAX_SURFACES_EXT - (((surfaces.toList.drop ANE_MAX_SURFACES).take ANE_MAX_SURFACES_EXT).map fun s => BitVec.ofNat 32 s.direction.toUInt32.toNat).length) 0#32).length = 12 := by
    simp [ANE_MAX_SURFACES_EXT]; omega
  simp only [hadd]
  rw [read8_writeU32List_ne _ _ (by rw [hl4]; omega) (by rw [hl4]; omega) h2,
      read8_writeU64List_ne _ _ (by rw [hl3]; omega) (by rw [hl3]; omega) h2,
      read8_writeU32List_ne _ _ (by rw [hl2]; omega) (by rw [hl2]; omega) h2,
      read8_writeU64List_ne _ _ (by rw [hl1]; omega) (by rw [hl1]; omega) h2]
  apply read8_write32_ne; intro k hk
  rw [hadd]
  exact bss_addr_ne_of_disjoint (by omega) h2 (by omega)

end Vane.Proofs.Elf.SyscallRules
