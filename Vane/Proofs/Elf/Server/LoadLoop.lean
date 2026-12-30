module

public import Vane.Proofs.Elf.Server.Loader
import Vane.Proofs.Elf.Server.Rodata
import Vane.Proofs.Elf.Server.ExecBridge
import Vane.Proofs.Elf.Server.Syscalls
import Vane.Proofs.Elf.ServerStepComb
import all Vane.Proofs.Elf.Server.Loader
import Vane.Proofs.Elf.Core.SyscallRules
import all Vane.UnifiedChain
import all Vane.Sections
import all Vane.Hwx

public section

/-!
# Persistent `VaneServer` Startup Load Loop (`Vane.Proofs.Elf.ServerLoadLoop`)

Proves Phase 0 (`srv_startup_open_run`, `pcAt 0 → 9`) and Phase 1 (`srvLoadLoop_run`, `pcAt 9 → 48`),
opening `/dev/accel/accel0` and invoking `IOCTL_ANE_H16_LOAD_EXT` once per program slot while
preserving `ServerMemOk`, `perm`, and zero-initialized `.bss` above `inBaseBssOff`.
-/

namespace Vane.Proofs.Elf.ServerLoadLoop

open AsmCore
open Arm64
open Vane.Hwx
open Vane.Verify
open Vane.VerifiedHwx
open Vane.Sections
open Vane.UnifiedChain
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.SyscallRules
open Vane.Proofs.Elf.ServerDecode
open Vane.Proofs.Elf.ServerLayout
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerSyscalls
open Vane.Proofs.Elf.ServerRodata
open Vane.Proofs.Elf.ServerExecBridge

-- ============================================================================
-- 1. Trace Count, `writeLoadExtInfo`, & `.rodata` Section Readout Helpers
-- ============================================================================

theorem aneOpenCount_append (a b : List VaneEffect) :
    aneOpenCount (a ++ b) = aneOpenCount a + aneOpenCount b := by
  induction a with
  | nil => simp [aneOpenCount]
  | cons e rest ih => cases e with | ane ev => cases ev <;> simp [aneOpenCount, ih] <;> omega

theorem aneLoadCount_append (a b : List VaneEffect) :
    aneLoadCount (a ++ b) = aneLoadCount a + aneLoadCount b := by
  induction a with
  | nil => simp [aneLoadCount]
  | cons e rest ih => cases e with | ane ev => cases ev <;> simp [aneLoadCount, ih] <;> omega

theorem aneCloseCount_append (a b : List VaneEffect) :
    aneCloseCount (a ++ b) = aneCloseCount a + aneCloseCount b := by
  induction a with
  | nil => simp [aneCloseCount]
  | cons e rest ih => cases e with | ane ev => cases ev <;> simp [aneCloseCount, ih] <;> omega

private theorem srvMemOk_writeU32s {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (h : ServerMemOk P ctx m)
    {base : BitVec 64} (ws : List (BitVec 32)) (hw : m.canWrite base (4 * ws.length) = true) :
    ServerMemOk P ctx (writeU32List m base ws) ∧ ∀ a, (writeU32List m base ws).perm a = m.perm a := by
  induction ws generalizing m base with
  | nil => exact ⟨h, fun _ => rfl⟩
  | cons w rest ih =>
    have hlen : 4 * (w :: rest).length = 4 + 4 * rest.length := by simp; omega
    have h4 : m.canWrite base 4 = true := by
      have h0 := canWrite_subrange (len := 4 * (w :: rest).length) hw (off := 0) (sub := 4) (by simp; omega)
      simpa using h0
    have hr : m.canWrite (base + 4#64) (4 * rest.length) = true :=
      canWrite_subrange (len := 4 * (w :: rest).length) hw (off := 4) (sub := 4 * rest.length) (by omega)
    have hp : ∀ a, (m.write32 base w).perm a = m.perm a := fun _ => by unfold Mem.write32; simp only [write8_perm]
    have hrec := ih (h.write32 w h4) (by rw [canWrite_eq_of_perm_eq hp]; exact hr)
    exact ⟨hrec.1, fun a => (hrec.2 a).trans (hp a)⟩

private theorem srvMemOk_writeU64s {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (h : ServerMemOk P ctx m)
    {base : BitVec 64} (ws : List (BitVec 64)) (hw : m.canWrite base (8 * ws.length) = true) :
    ServerMemOk P ctx (writeU64List m base ws) ∧ ∀ a, (writeU64List m base ws).perm a = m.perm a := by
  induction ws generalizing m base with
  | nil => exact ⟨h, fun _ => rfl⟩
  | cons w rest ih =>
    have hlen : 8 * (w :: rest).length = 8 + 8 * rest.length := by simp; omega
    have h8 : m.canWrite base 8 = true := by
      have h0 := canWrite_subrange (len := 8 * (w :: rest).length) hw (off := 0) (sub := 8) (by simp; omega)
      simpa using h0
    have hr : m.canWrite (base + 8#64) (8 * rest.length) = true :=
      canWrite_subrange (len := 8 * (w :: rest).length) hw (off := 8) (sub := 8 * rest.length) (by omega)
    have hp : ∀ a, (m.write64 base w).perm a = m.perm a := fun _ => by unfold Mem.write64; simp only [write8_perm]
    have hrec := ih (h.write64 w h8) (by rw [canWrite_eq_of_perm_eq hp]; exact hr)
    exact ⟨hrec.1, fun a => (hrec.2 a).trans (hp a)⟩

private theorem srvMemOk_writeLoadExtInfo {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (h : ServerMemOk P ctx m)
    {argPtr : BitVec 64} (surfaces : Array ValidatedSurface)
    (hw : m.canWrite argPtr H16_LOAD_EXT_ARGS_SIZE = true) :
    ServerMemOk P ctx (writeH16LoadExtSurfaceInfo m argPtr surfaces) ∧
    ∀ a, (writeH16LoadExtSurfaceInfo m argPtr surfaces).perm a = m.perm a := by
  unfold writeH16LoadExtSurfaceInfo; dsimp only []
  let p1 := (surfaces.toList.take ANE_MAX_SURFACES).map (fun s => BitVec.ofNat 64 s.span.toNat) ++
    List.replicate (ANE_MAX_SURFACES - ((surfaces.toList.take ANE_MAX_SURFACES).map fun s => BitVec.ofNat 64 s.span.toNat).length) 0#64
  let p2 := (surfaces.toList.take ANE_MAX_SURFACES).map (fun s => BitVec.ofNat 32 s.direction.toUInt32.toNat) ++
    List.replicate (ANE_MAX_SURFACES - ((surfaces.toList.take ANE_MAX_SURFACES).map fun s => BitVec.ofNat 32 s.direction.toUInt32.toNat).length) 0#32
  let p3 := ((surfaces.toList.drop ANE_MAX_SURFACES).take ANE_MAX_SURFACES_EXT).map (fun s => BitVec.ofNat 64 s.span.toNat) ++
    List.replicate (ANE_MAX_SURFACES_EXT - (((surfaces.toList.drop ANE_MAX_SURFACES).take ANE_MAX_SURFACES_EXT).map fun s => BitVec.ofNat 64 s.span.toNat).length) 0#64
  let p4 := ((surfaces.toList.drop ANE_MAX_SURFACES).take ANE_MAX_SURFACES_EXT).map (fun s => BitVec.ofNat 32 s.direction.toUInt32.toNat) ++
    List.replicate (ANE_MAX_SURFACES_EXT - (((surfaces.toList.drop ANE_MAX_SURFACES).take ANE_MAX_SURFACES_EXT).map fun s => BitVec.ofNat 32 s.direction.toUInt32.toNat).length) 0#32
  have h1 := h.write32 (BitVec.ofNat 32 surfaces.toList.length) (canWrite_subrange hw (off := 0x20) (sub := 4) (by decide))
  have hp1 : ∀ a, (m.write32 (argPtr + 0x20#64) (BitVec.ofNat 32 surfaces.toList.length)).perm a = m.perm a :=
    fun _ => by unfold Mem.write32; simp only [write8_perm]
  obtain ⟨h2, hp2⟩ := srvMemOk_writeU64s h1 p1 (by
    rw [canWrite_eq_of_perm_eq hp1, show 8 * p1.length = 32 by simp [p1, ANE_MAX_SURFACES]; omega]
    exact canWrite_subrange hw (off := 0x28) (sub := 32) (by decide))
  have hp2' : ∀ a, _ = m.perm a := fun a => (hp2 a).trans (hp1 a)
  obtain ⟨h3, hp3⟩ := srvMemOk_writeU32s h2 p2 (by
    rw [canWrite_eq_of_perm_eq hp2', show 4 * p2.length = 16 by simp [p2, ANE_MAX_SURFACES]; omega]
    exact canWrite_subrange hw (off := 0x48) (sub := 16) (by decide))
  have hp3' : ∀ a, _ = m.perm a := fun a => (hp3 a).trans (hp2' a)
  obtain ⟨h4, hp4⟩ := srvMemOk_writeU64s h3 p3 (by
    rw [canWrite_eq_of_perm_eq hp3', show 8 * p3.length = 96 by simp [p3, ANE_MAX_SURFACES_EXT]; omega]
    exact canWrite_subrange hw (off := 0x58) (sub := 96) (by decide))
  have hp4' : ∀ a, _ = m.perm a := fun a => (hp4 a).trans (hp3' a)
  obtain ⟨h5, hp5⟩ := srvMemOk_writeU32s h4 p4 (by
    rw [canWrite_eq_of_perm_eq hp4', show 4 * p4.length = 48 by simp [p4, ANE_MAX_SURFACES_EXT]; omega]
    exact canWrite_subrange hw (off := 0xb8) (sub := 48) (by decide))
  exact ⟨h5, fun a => (hp5 a).trans (hp4' a)⟩

private theorem sealHwxWithTarget_target {t : TaskStream.Target} {vh : VerifiedHwx}
    (h : sealHwxWithTarget t vh.hwx vh.sections = .ok vh) :
    vh.info.target = t := by
  unfold sealHwxWithTarget at h
  cases hs : sealHwx vh.hwx vh.sections with
  | error e => simp [hs, bind, Except.bind] at h
  | ok v =>
    simp only [hs, bind, Except.bind] at h
    by_cases hne : (v.info.target != t) = true
    · simp [hne] at h
    · simp only [hne, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at h
      subst h
      cases h1 : v.info.target <;> cases h2 : t
      · rfl
      · rw [h1, h2] at hne; exact absurd hne (by decide)
      · rw [h1, h2] at hne; exact absurd hne (by decide)
      · rfl

private theorem foldl_count_output_eq_filter_len (xs : List ValidatedSurface) (acc : Nat) :
    xs.foldl (fun n sf => if sf.direction == .output then n + 1 else n) acc =
      acc + (xs.filter (·.direction == .output)).length := by
  induction xs generalizing acc with
  | nil => simp
  | cons sf rest ih =>
    simp only [List.foldl_cons, List.filter_cons]
    cases (sf.direction == .output)
    · simpa using ih acc
    · simp only [↓reduceIte, List.length_cons]
      rw [ih (acc + 1)]; omega

private theorem srvRodata_read32 {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {off n : Nat} (h : BytesAt srv.elfBytes off (u32NatBytesLE n)) :
    m.read32 (rodataAddr off) = BitVec.ofNat 32 n := by
  have hrb := (srv_seg0_bytesAt_mem hmem h).1
  have h8 : ∀ k (hk : k < 4), m.read8 (rodataAddr off + BitVec.ofNat 64 k) = (u32NatBytesLE n)[k]'(by simp [u32NatBytesLE]; omega) := by
    intro k hk
    have hkL : k < (u32NatBytesLE n).length := by simp [u32NatBytesLE]; omega
    have hget := congrArg (fun l => l[k]?) hrb
    rw [List.getElem?_eq_getElem (by rw [readBytes_len]; exact hkL),
        List.getElem?_eq_getElem hkL, Option.some.injEq] at hget
    unfold rodataAddr
    rw [readBytes_getElem m (BitVec.ofNat 64 (SEG0_VADDR + off)) _ k hkL] at hget
    exact hget
  unfold Mem.read32
  rw [h8 0 (by omega), h8 1 (by omega), h8 2 (by omega), h8 3 (by omega)]
  unfold u32NatBytesLE; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
    Nat.testBit_and, Nat.testBit_shiftRight]
  have hmask : ∀ j < 8, (0xff : Nat).testBit j = true := fun j hj => by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 by omega) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  by_cases h1 : i < 8
  · simp [h1, hmask i h1]
  · by_cases h2 : i < 16
    · have ha : i - 8 < 8 := by omega
      simp [h1, ha, hmask (i - 8) ha, show 8 + (i - 8) = i by omega]
    · by_cases h3 : i < 24
      · have ha : ¬(i - 8 < 8) := by omega
        have hb : i - 8 - 8 < 8 := by omega
        simp [h1, ha, hb, hmask (i - 8 - 8) hb, show 16 + (i - 8 - 8) = i by omega]
      · have ha : ¬(i - 8 < 8) := by omega
        have hb : ¬(i - 8 - 8 < 8) := by omega
        have hc : i - 8 - 8 - 8 < 8 := by omega
        simp [h1, ha, hb, hc, hmask (i - 8 - 8 - 8) hc, show 24 + (i - 8 - 8 - 8) = i by omega]

private theorem srvReadH16Section_of_bytesAt {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m) {off kind sz ptr : Nat}
    (h : BytesAt srv.elfBytes off (h16SectionBytes kind sz ptr)) :
    readH16Section m (rodataAddr off) =
      { kind := BitVec.ofNat 32 kind, size := BitVec.ofNat 32 sz, dataPtr := BitVec.ofNat 64 ptr } := by
  have h0 : BytesAt srv.elfBytes off (u32NatBytesLE kind) := by
    have hs : BytesAt (h16SectionBytes kind sz ptr) 0 (u32NatBytesLE kind) := by
      unfold h16SectionBytes; simp only [List.append_assoc]
      exact (show BytesAt _ 0 _ from ⟨by simp, fun _ _ => by simp⟩).append_left
    simpa using h.trans hs
  have h4 : BytesAt srv.elfBytes (off + 4) (u32NatBytesLE sz) := by
    have hs : BytesAt (h16SectionBytes kind sz ptr) 4 (u32NatBytesLE sz) := by
      unfold h16SectionBytes
      have := (BytesAt.self_right (u32NatBytesLE kind) (u32NatBytesLE sz)).append_left (b := u64BytesLE ptr)
      simpa [u32NatBytesLE, List.append_assoc] using this
    exact h.trans hs
  have h8 : BytesAt srv.elfBytes (off + 8) (u64BytesLE ptr) := by
    have hs : BytesAt (h16SectionBytes kind sz ptr) 8 (u64BytesLE ptr) := by
      unfold h16SectionBytes
      have := BytesAt.self_right (u32NatBytesLE kind ++ u32NatBytesLE sz) (u64BytesLE ptr)
      simpa [u32NatBytesLE, List.append_assoc] using this
    exact h.trans hs
  have r0 := srvRodata_read32 hmem h0
  have r4 := srvRodata_read32 hmem h4
  have r8 := (srvRodata_read64 hmem h8).1
  unfold readH16Section rodataAddr at *
  simp only [bv64_add_ofNat, Nat.add_assoc, r0, r4, r8]

private theorem srvReadLoadSections_of_slot {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m) {k : Nat} (hk : k < P.L.numSlots) :
    let lay := P.L.slots[k]'(P.L.slots_len.symm ▸ hk)
    let vh := chain.stageHwx[k]'(P.L.numSlots_eq ▸ hk)
    userRangeOk (rodataAddr lay.secTableOff) (4 * H16_SECTION_SIZE) = true ∧
    m.canRead (rodataAddr lay.secTableOff) (4 * H16_SECTION_SIZE) = true ∧
    readLoadSections m (readH16Sections m (rodataAddr lay.secTableOff) 4) = .ok vh.sections := by
  have hkS : k < P.L.slots.length := P.L.slots_len.symm ▸ hk
  have hkH : k < chain.stageHwx.size := P.L.numSlots_eq ▸ hk
  let lay := P.L.slots[k]'hkS
  let vh := chain.stageHwx[k]'hkH
  rcases P.L.slot_blobs_at k hkS hkH with ⟨_, hGenSz, hOpSz, hProcSz, hTpropSz, _, hGenAt, hOpAt, hProcAt, hTpropAt, hSecAt⟩
  rcases P.stage_plan k hk with ⟨_, _, _, _, hGenV, hOpV, hProcV, hTpropV, _⟩
  have hSeg0Len : srv.elfBytes.length = P.L.seg0Len := by rw [P.L.elfBytes_eq, baBytes_length, P.L.buf_size]
  have hSecLen : (h16SectionBytes 1 lay.genSize (SEG0_VADDR + lay.genOff) ++
      h16SectionBytes 2 lay.opSize (SEG0_VADDR + lay.opOff) ++
      h16SectionBytes 3 lay.procSize (SEG0_VADDR + lay.procOff) ++
      h16SectionBytes 4 lay.tpropSize (SEG0_VADDR + lay.tpropOff)).length = 64 := rfl
  have hSecRng : userRangeOk (rodataAddr lay.secTableOff) (4 * H16_SECTION_SIZE) = true :=
    srvRodata_userRangeOk P.L (by have := hSecAt.1; rw [hSeg0Len, hSecLen] at this; unfold H16_SECTION_SIZE; omega)
  have hSecRd : m.canRead (rodataAddr lay.secTableOff) (4 * H16_SECTION_SIZE) = true := by
    have hrb := (srv_seg0_bytesAt_mem hmem hSecAt).2.1
    rw [hSecLen] at hrb; exact hrb
  have hS0 : BytesAt srv.elfBytes lay.secTableOff (h16SectionBytes 1 lay.genSize (SEG0_VADDR + lay.genOff)) := by
    have hs : BytesAt (h16SectionBytes 1 lay.genSize (SEG0_VADDR + lay.genOff) ++
        h16SectionBytes 2 lay.opSize (SEG0_VADDR + lay.opOff) ++
        h16SectionBytes 3 lay.procSize (SEG0_VADDR + lay.procOff) ++
        h16SectionBytes 4 lay.tpropSize (SEG0_VADDR + lay.tpropOff)) 0
        (h16SectionBytes 1 lay.genSize (SEG0_VADDR + lay.genOff)) := by
      simp only [List.append_assoc]; exact (show BytesAt _ 0 _ from ⟨by simp, fun _ _ => by simp⟩).append_left
    simpa using hSecAt.trans hs
  have hS1 : BytesAt srv.elfBytes (lay.secTableOff + 16) (h16SectionBytes 2 lay.opSize (SEG0_VADDR + lay.opOff)) := by
    have hs : BytesAt (h16SectionBytes 1 lay.genSize (SEG0_VADDR + lay.genOff) ++
        h16SectionBytes 2 lay.opSize (SEG0_VADDR + lay.opOff) ++
        h16SectionBytes 3 lay.procSize (SEG0_VADDR + lay.procOff) ++
        h16SectionBytes 4 lay.tpropSize (SEG0_VADDR + lay.tpropOff)) 16
        (h16SectionBytes 2 lay.opSize (SEG0_VADDR + lay.opOff)) := by
      have := (BytesAt.self_right (h16SectionBytes 1 lay.genSize (SEG0_VADDR + lay.genOff))
        (h16SectionBytes 2 lay.opSize (SEG0_VADDR + lay.opOff))).append_left
        (b := h16SectionBytes 3 lay.procSize (SEG0_VADDR + lay.procOff) ++
              h16SectionBytes 4 lay.tpropSize (SEG0_VADDR + lay.tpropOff))
      simpa [h16SectionBytes, u32NatBytesLE, u64BytesLE, List.append_assoc] using this
    exact hSecAt.trans hs
  have hS2 : BytesAt srv.elfBytes (lay.secTableOff + 32) (h16SectionBytes 3 lay.procSize (SEG0_VADDR + lay.procOff)) := by
    have hs : BytesAt (h16SectionBytes 1 lay.genSize (SEG0_VADDR + lay.genOff) ++
        h16SectionBytes 2 lay.opSize (SEG0_VADDR + lay.opOff) ++
        h16SectionBytes 3 lay.procSize (SEG0_VADDR + lay.procOff) ++
        h16SectionBytes 4 lay.tpropSize (SEG0_VADDR + lay.tpropOff)) 32
        (h16SectionBytes 3 lay.procSize (SEG0_VADDR + lay.procOff)) := by
      have := (BytesAt.self_right (h16SectionBytes 1 lay.genSize (SEG0_VADDR + lay.genOff) ++
        h16SectionBytes 2 lay.opSize (SEG0_VADDR + lay.opOff))
        (h16SectionBytes 3 lay.procSize (SEG0_VADDR + lay.procOff))).append_left
        (b := h16SectionBytes 4 lay.tpropSize (SEG0_VADDR + lay.tpropOff))
      simpa [h16SectionBytes, u32NatBytesLE, u64BytesLE, List.append_assoc] using this
    exact hSecAt.trans hs
  have hS3 : BytesAt srv.elfBytes (lay.secTableOff + 48) (h16SectionBytes 4 lay.tpropSize (SEG0_VADDR + lay.tpropOff)) := by
    have hs : BytesAt (h16SectionBytes 1 lay.genSize (SEG0_VADDR + lay.genOff) ++
        h16SectionBytes 2 lay.opSize (SEG0_VADDR + lay.opOff) ++
        h16SectionBytes 3 lay.procSize (SEG0_VADDR + lay.procOff) ++
        h16SectionBytes 4 lay.tpropSize (SEG0_VADDR + lay.tpropOff)) 48
        (h16SectionBytes 4 lay.tpropSize (SEG0_VADDR + lay.tpropOff)) := by
      have := BytesAt.self_right (h16SectionBytes 1 lay.genSize (SEG0_VADDR + lay.genOff) ++
        h16SectionBytes 2 lay.opSize (SEG0_VADDR + lay.opOff) ++
        h16SectionBytes 3 lay.procSize (SEG0_VADDR + lay.procOff))
        (h16SectionBytes 4 lay.tpropSize (SEG0_VADDR + lay.tpropOff))
      simpa [h16SectionBytes, u32NatBytesLE, u64BytesLE, List.append_assoc] using this
    exact hSecAt.trans hs
  have hList : readH16Sections m (rodataAddr lay.secTableOff) 4 =
      [ { kind := 1#32, size := BitVec.ofNat 32 lay.genSize, dataPtr := rodataAddr lay.genOff },
        { kind := 2#32, size := BitVec.ofNat 32 lay.opSize, dataPtr := rodataAddr lay.opOff },
        { kind := 3#32, size := BitVec.ofNat 32 lay.procSize, dataPtr := rodataAddr lay.procOff },
        { kind := 4#32, size := BitVec.ofNat 32 lay.tpropSize, dataPtr := rodataAddr lay.tpropOff } ] := by
    simp only [readH16Sections, rodataAddr_add]
    rw [srvReadH16Section_of_bytesAt hmem hS0, srvReadH16Section_of_bytesAt hmem hS1,
        srvReadH16Section_of_bytesAt hmem hS2, srvReadH16Section_of_bytesAt hmem hS3]; rfl
  have hFind : ∀ (ba : ByteArray) (secOff secSz : Nat) (kind : BitVec 32),
      secSz = ba.size → SectionBytesValid ba → BytesAt srv.elfBytes secOff (baBytes ba) →
      ∀ (l : List H16Section),
        l.find? (fun s => s.kind == kind) = some { kind := kind, size := BitVec.ofNat 32 secSz, dataPtr := rodataAddr secOff } →
        findSectionByKind m l kind = .ok ba := by
    intro ba secOff secSz kind hsz hv hat l hf
    obtain ⟨hrd, hcr, _⟩ := srv_seg0_bytesAt_mem hmem hat
    rw [baBytes_length] at hrd hcr
    unfold findSectionByKind; rw [hf]; dsimp only []
    rcases hv with ⟨hmin, hmax, hmod⟩
    have hmax32 : ba.size < 2 ^ 32 := by unfold maxSectionSize at hmax; omega
    have htoNat : (BitVec.ofNat 32 secSz).toNat = ba.size := by rw [hsz, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmax32]
    have hbad : (decide (ba.size < minSectionSize) || decide (ba.size > maxSectionSize) || ba.size % 4 != 0) = false := by
      simp [show ¬(ba.size < minSectionSize) by omega, show ¬(ba.size > maxSectionSize) by omega, hmod]
    have hrng : userRangeOk (rodataAddr secOff) ba.size = true :=
      srvRodata_userRangeOk P.L (by have := hat.1; rw [hSeg0Len, baBytes_length] at this; omega)
    unfold rodataAddr at hrng ⊢
    simp only [htoNat, hbad, hrng, hcr, Bool.not_true, Bool.or_false, Bool.false_eq_true, ↓reduceIte, hrd,
      bytesToByteArray_baBytes]
  refine ⟨hSecRng, hSecRd, ?_⟩
  unfold readLoadSections; rw [hList]
  rw [hFind vh.sections.generic lay.genOff lay.genSize SECTION_GENERIC hGenSz hGenV hGenAt _ rfl,
      hFind vh.sections.operation lay.opOff lay.opSize SECTION_OPERATION hOpSz hOpV hOpAt _ rfl,
      hFind vh.sections.procedure lay.procOff lay.procSize SECTION_PROCEDURE hProcSz hProcV hProcAt _ rfl,
      hFind vh.sections.textProperties lay.tpropOff lay.tpropSize SECTION_TEXT_PROPERTIES hTpropSz hTpropV hTpropAt _ rfl]

private theorem srvReadH16LoadExtArgs_populated {chain buf srv} (P : CompiledServerPlan chain buf srv)
    {m : Arm64.Memory} {off : Nat} (hbound : off + 248 ≤ P.L.seg1MemSz)
    (hzero : ∀ k < 248, m.read8 (srvBssAddr P.L (off + k)) = 0#8)
    (hwxPtr hwxSize sectionsPtr : BitVec 64) :
    let base := srvBssAddr P.L off
    let m4 := (((m.write64 base hwxPtr).write64 (base + 8#64) hwxSize).write64
      (base + 16#64) sectionsPtr).write64 (base + 24#64) 4#64
    let args := readH16LoadExtArgs m4 base
    args.hwxPtr = hwxPtr ∧ args.hwxSize = hwxSize ∧ args.sectionsPtr = sectionsPtr ∧
    args.sectionCount = SECTIONS_COUNT ∧ args.flags = 0#32 ∧
    args.bankCount = 0#8 ∧ args.reserved = [0#8, 0#8, 0#8] ∧
    args.externalSurfacesPtr = 0#64 ∧ args.externalSurfaceCount = 0#32 ∧ args.externalPad = 0#32 := by
  intro base m4 args
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hbase : base = BitVec.ofNat 64 (P.L.seg1Vaddr + off) := rfl
  have hb8 : base + 8#64 = BitVec.ofNat 64 (P.L.seg1Vaddr + off + 8) := srvBssAddr_add P.L off 8
  have hb16 : base + 16#64 = BitVec.ofNat 64 (P.L.seg1Vaddr + off + 16) := srvBssAddr_add P.L off 16
  have hb24 : base + 24#64 = BitVec.ofNat 64 (P.L.seg1Vaddr + off + 24) := srvBssAddr_add P.L off 24
  have htail8 : ∀ k, 32 ≤ k → k < 248 → m4.read8 (base + BitVec.ofNat 64 k) = 0#8 := by
    intro k hk1 hk2
    rw [srvBssAddr_add]
    have hm4 : m4 = (((m.write64 (BitVec.ofNat 64 (P.L.seg1Vaddr + off)) hwxPtr).write64
        (BitVec.ofNat 64 (P.L.seg1Vaddr + off + 8)) hwxSize).write64
        (BitVec.ofNat 64 (P.L.seg1Vaddr + off + 16)) sectionsPtr).write64
        (BitVec.ofNat 64 (P.L.seg1Vaddr + off + 24)) 4#64 := by
      simp only [m4]; rw [hb8, hb16, hb24, hbase]
    rw [hm4]
    rw [read8_write64_ne _ _ (fun j hj => by rw [bv64_add_ofNat]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)),
        read8_write64_ne _ _ (fun j hj => by rw [bv64_add_ofNat]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)),
        read8_write64_ne _ _ (fun j hj => by rw [bv64_add_ofNat]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)),
        read8_write64_ne _ _ (fun j hj => by rw [bv64_add_ofNat]; exact bss_addr_ne_of_disjoint (by omega) (by omega) (by omega))]
    exact hzero k hk2
  have hTail64 : ∀ k, 32 ≤ k → k + 8 ≤ 248 → m4.read64 (base + BitVec.ofNat 64 k) = 0#64 := by
    intro k hk1 hk2; unfold Mem.read64
    have ha : ∀ j < 8, base + BitVec.ofNat 64 k + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (k + j) :=
      fun j _ => by rw [BitVec.add_assoc, bv64_add_ofNat]
    rw [ha 0 (by omega), ha 1 (by omega), ha 2 (by omega), ha 3 (by omega),
        ha 4 (by omega), ha 5 (by omega), ha 6 (by omega), ha 7 (by omega),
        htail8 (k + 0) (by omega) (by omega), htail8 (k + 1) (by omega) (by omega),
        htail8 (k + 2) (by omega) (by omega), htail8 (k + 3) (by omega) (by omega),
        htail8 (k + 4) (by omega) (by omega), htail8 (k + 5) (by omega) (by omega),
        htail8 (k + 6) (by omega) (by omega), htail8 (k + 7) (by omega) (by omega)]; rfl
  have hTail32 : ∀ k, 32 ≤ k → k + 4 ≤ 248 → m4.read32 (base + BitVec.ofNat 64 k) = 0#32 := by
    intro k hk1 hk2; unfold Mem.read32
    have ha : ∀ j < 4, base + BitVec.ofNat 64 k + BitVec.ofNat 64 j = base + BitVec.ofNat 64 (k + j) :=
      fun j _ => by rw [BitVec.add_assoc, bv64_add_ofNat]
    rw [ha 0 (by omega), ha 1 (by omega), ha 2 (by omega), ha 3 (by omega),
        htail8 (k + 0) (by omega) (by omega), htail8 (k + 1) (by omega) (by omega),
        htail8 (k + 2) (by omega) (by omega), htail8 (k + 3) (by omega) (by omega)]; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [args, readH16LoadExtArgs, m4]; rw [hb8, hb16, hb24, hbase]
    rw [read64_write64_disjoint _ _ (by omega) (by omega) (by omega),
        read64_write64_disjoint _ _ (by omega) (by omega) (by omega),
        read64_write64_disjoint _ _ (by omega) (by omega) (by omega), read64_write64_self]
  · simp only [args, readH16LoadExtArgs, m4]; rw [hb8, hb16, hb24, hbase]
    rw [read64_write64_disjoint _ _ (by omega) (by omega) (by omega),
        read64_write64_disjoint _ _ (by omega) (by omega) (by omega), read64_write64_self]
  · simp only [args, readH16LoadExtArgs, m4]; rw [hb8, hb16, hb24, hbase]
    rw [read64_write64_disjoint _ _ (by omega) (by omega) (by omega), read64_write64_self]
  · simp only [args, readH16LoadExtArgs, m4]; rw [read32_write64_lo]; rfl
  · simp only [args, readH16LoadExtArgs, m4]
    have h28 : base + 28#64 = base + 24#64 + 4#64 := by rw [BitVec.add_assoc]; rfl
    rw [h28, read32_write64_hi]; rfl
  · exact htail8 36 (by omega) (by omega)
  · simp only [args, readH16LoadExtArgs, Mem.readBytes]
    have h38 : base + 37#64 + 1#64 = base + BitVec.ofNat 64 38 := by rw [BitVec.add_assoc]; rfl
    have h39 : base + 37#64 + 1#64 + 1#64 = base + BitVec.ofNat 64 39 := by simp [BitVec.add_assoc]
    rw [h39, h38, htail8 37 (by omega) (by omega), htail8 38 (by omega) (by omega), htail8 39 (by omega) (by omega)]
  · exact hTail64 232 (by omega) (by omega)
  · exact hTail32 240 (by omega) (by omega)
  · exact hTail32 244 (by omega) (by omega)

-- ============================================================================
-- 2. `zero_load_args` (`pcAt 26 → 30`), `load_loop` (`pcAt 9 → 48`), & Phase 0
-- ============================================================================

private theorem srvZeroLoadArgsLoop {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop}
    (rem : Nat) (hremPos : 0 < rem) :
    ∀ {off : Nat} {s : VaneState} {tr : List VaneEffect},
      off + 8 * rem ≤ P.L.seg1MemSz →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 26 →
      ServerMemOk P ctx s.cpu.mem →
      s.cpu.readReg64 Reg.x9 = srvBssAddr P.L off →
      s.cpu.readReg64 Reg.x11 = BitVec.ofNat 64 rem →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = pcAt 30 →
        ServerMemOk P ctx s'.cpu.mem →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ a, s'.cpu.mem.perm a = s.cpu.mem.perm a) →
        (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 11#5 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        (∀ k < 8 * rem, s'.cpu.mem.read8 (srvBssAddr P.L (off + k)) = 0#8) →
        (∀ bOff < P.L.seg1MemSz, (bOff < off ∨ off + 8 * rem ≤ bOff) →
          s'.cpu.mem.read8 (srvBssAddr P.L bOff) = s.cpu.mem.read8 (srvBssAddr P.L bOff)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  induction rem with
  | zero => omega
  | succ r ih =>
    intro off s tr hbound hrun hpc hmem hx9 hx11 hcont
    have hw8 : s.cpu.mem.canWrite (srvBssAddr P.L off) 8 = true := hmem.canWrite_bss (by omega)
    have hmem1 : ServerMemOk P ctx (s.cpu.mem.write64 (srvBssAddr P.L off) 0#64) := hmem.write64 0#64 hw8
    have hp1 : ∀ a, (s.cpu.mem.write64 (srvBssAddr P.L off) 0#64).perm a = s.cpu.mem.perm a :=
      fun _ => by unfold Mem.write64; simp only [write8_perm]
    refine ss_str64 26 .xzr .x9 0#64 (srvBssAddr P.L off) 0#64 hrun hpc hmem
      (by rw [hx9, BitVec.add_zero]) rfl hw8 ?_
    refine ss_addImm 27 .x9 .x9 8#12 false (srvBssAddr P.L (off + 8)) hrun rfl hmem1
      (by change s.cpu.readReg64 Reg.x9 + 8#64 = _; rw [hx9]; exact srvBssAddr_add P.L off 8) ?_
    refine ss_subImm 28 .x11 .x11 1#12 false (BitVec.ofNat 64 r) hrun rfl hmem1
      (by simp [readReg64_writeReg64_gpr, hx11]; exact bv64_sub_ofNat (a := r + 1) (b := 1) (by omega) (by omega)) ?_
    cases r with
    | zero =>
      refine ss_cbnz_false 29 .x11 0xfffffffffffffff4#64 hrun rfl hmem1 (by simp [readReg64_writeReg64_gpr]) ?_
      apply srv_with_state; intro s' hs'
      have hm' : s'.cpu.mem = s.cpu.mem.write64 (srvBssAddr P.L off) 0#64 := by rw [hs']; rfl
      refine hcont s' (by rw [hs']; exact hrun) (by rw [hs']; rfl) (hm' ▸ hmem1)
        (by rw [hs']; rfl) (by rw [hs']) (by rw [hm']; exact hp1)
        (fun r h9 h11 => by
          rw [hs']; by_cases h31 : r = 31#5; · subst h31; rfl
          · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9, beq_false_of_ne h11]) ?_ ?_
      · intro k hk; rw [hm', ← srvBssAddr_add, read8_write64_at _ _ _ (by omega)]
        apply BitVec.eq_of_getLsbD_eq; intro i _; simp
      · intro bOff hb hdisj; rw [hm']; exact srvRead8_write64_outside_bss _ 0#64 (by omega) hb (by omega)
    | succ r' =>
      have hne0 : BitVec.ofNat 64 (r' + 1) ≠ 0#64 :=
        bss_addr_ne_of_disjoint (a := r' + 1) (b := 0) (by omega) (by omega) (by decide)
      refine ss_cbnz_true 29 26 .x11 0xfffffffffffffff4#64 hrun rfl hmem1
        (by simp [readReg64_writeReg64_gpr]; exact hne0) ?_
      apply srv_with_state; intro s1 hs1
      have h1_mem : s1.cpu.mem = s.cpu.mem.write64 (srvBssAddr P.L off) 0#64 := by rw [hs1]; rfl
      refine ih (by omega) (off := off + 8) (s := s1) (by omega) (by rw [hs1]; exact hrun)
        (by rw [hs1]; rfl) (h1_mem ▸ hmem1) (by rw [hs1]; simp [readReg64_writeReg64_gpr])
        (by rw [hs1]; simp [readReg64_writeReg64_gpr]) ?_
      intro s' hrun' hpc' hmem' hos' hdev' hp' hreg' hzero' hpres'
      refine hcont s' hrun' hpc' hmem' (hos'.trans (by rw [hs1]; rfl)) (hdev'.trans (by rw [hs1]))
        (fun a => (hp' a).trans (by rw [h1_mem]; exact hp1 a))
        (fun r h9 h11 => (hreg' r h9 h11).trans (by
          rw [hs1]; by_cases h31 : r = 31#5; · subst h31; rfl
          · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9, beq_false_of_ne h11])) ?_ ?_
      · intro k hk
        by_cases hk8 : k < 8
        · rw [hpres' (off + k) (by omega) (Or.inl (by omega)), h1_mem, ← srvBssAddr_add, read8_write64_at _ _ _ hk8]
          apply BitVec.eq_of_getLsbD_eq; intro i _; simp
        · simpa [show off + 8 + (k - 8) = off + k by omega] using hzero' (k - 8) (by omega)
      · intro bOff hb hdisj
        rw [hpres' bOff hb (by omega), h1_mem]
        exact srvRead8_write64_outside_bss _ 0#64 (by omega) hb (by omega)

/-- Pre-`mmap` startup invariant after loading `loaded ≤ numSlots` slots. -/
structure PreMmapInv {chain buf srv} (P : CompiledServerPlan chain buf srv)
    (ctx : ServerLoadedCtx P) (s : VaneState) (tr : List VaneEffect) (loaded : Nat) (shm : ShmSlotState) : Prop where
  running : s.cpu.status = .Running
  memOk : ServerMemOk P ctx s.cpu.mem
  permEq : ∀ a, s.cpu.mem.perm a = ctx.s0.mem.perm a
  loadedLe : loaded ≤ P.L.numSlots
  x19 : s.cpu.readReg64 Reg.x19 = BitVec.ofNat 64 CFG_VADDR
  x20 : s.cpu.readReg64 Reg.x20 = srvBssAddr P.L P.L.slotFdsBssOff
  x21 : s.cpu.readReg64 Reg.x21 = BitVec.ofNat 64 loaded
  x23 : s.cpu.readReg64 Reg.x23 = srvBssAddr P.L P.L.loadArgsBssOff
  x24 : s.cpu.readReg64 Reg.x24 = BitVec.ofNat 64 P.L.numSlots
  x25 : s.cpu.readReg64 Reg.x25 = BitVec.ofNat 64 P.L.numSlots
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
  slotFdsMem : ∀ j < loaded, s.cpu.mem.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) = BitVec.ofNat 64 (4 + j)
  inBssZero : ∀ off, P.L.inBaseBssOff ≤ off → off < P.L.seg1MemSz → s.cpu.mem.read8 (srvBssAddr P.L off) = 0#8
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

private theorem srvLoadLoop_after_ioctl {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {sL : VaneState} {tr : List VaneEffect}
    {k : Nat} (hrun : sL.cpu.status = .Running) (hpc : sL.cpu.pc = pcAt 44)
    (hmem : ServerMemOk P ctx sL.cpu.mem) (hx0 : sL.cpu.readReg64 .x0 = 0#64)
    (hx26 : sL.cpu.readReg64 .x26 = rodataAddr (P.L.slotTableOff + 32 * k))
    (hcont : ∀ sEnd : VaneState,
      sEnd.cpu.status = .Running → sEnd.cpu.pc = pcAt 9 →
      sEnd.cpu.mem = sL.cpu.mem → sEnd.cpu.os = sL.cpu.os → sEnd.dev = sL.dev →
      sEnd.cpu.readReg64 .x26 = rodataAddr (P.L.slotTableOff + 32 * (k + 1)) →
      (∀ r : BitVec 5, r ≠ 26#5 → sEnd.cpu.readReg64 (.gpr r) = sL.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done sEnd tr) :
    VaneServerStepReachesTrace target done sL tr := by
  refine ss_cmpImm 44 .x0 0#12 false hrun hpc hmem ?_
  refine ss_bCond_false 45 .LT 0x35c#64 hrun rfl hmem
    (by simp only [CpuState.setPC, CpuState.setPState, Bool.false_eq_true, ↓reduceIte, hx0]
        exact condHolds_lt_of_lt_2_63 (v := 0#64) (by decide)) ?_
  refine ss_addImm 46 .x26 .x26 32#12 false (rodataAddr (P.L.slotTableOff + 32 * (k + 1))) hrun rfl hmem
    (by
      change sL.cpu.readReg64 .x26 + (if false = true then BitVec.zeroExtend 64 32#12 <<< 12 else BitVec.zeroExtend 64 32#12) = _
      rw [hx26, show (if false = true then BitVec.zeroExtend 64 32#12 <<< 12 else BitVec.zeroExtend 64 32#12) = BitVec.ofNat 64 32 by decide, rodataAddr_add]
      exact congrArg rodataAddr (by omega)) ?_
  refine ss_b 47 9 0xffffffffffffff68#64 hrun rfl hmem ?_
  refine hcont _ hrun rfl rfl rfl rfl (by simp [readReg64_writeReg64_gpr]) ?_
  intro r hr; by_cases h31 : r = 31#5
  · subst h31; rfl
  · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne hr]

private theorem srvLoadLoop_open_and_zero {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P} {shm : ShmSlotState}
    {done : VaneState → List VaneEffect → Prop} {k : Nat} {s : VaneState} {tr : List VaneEffect}
    (hk : k < P.L.numSlots) (hpc : s.cpu.pc = pcAt 9) (hinv : PreMmapInv P ctx s tr k shm)
    (hcont : ∀ sZ : VaneState,
      sZ.cpu.status = .Running → sZ.cpu.pc = pcAt 30 → ServerMemOk P ctx sZ.cpu.mem →
      sZ.cpu.os = s.cpu.os.setFs (s.cpu.os.fs.setFd (BitVec.ofNat 64 (4 + k))
        (some { path := ANE_DEV_PATH, accMode := .rdwr, append := false,
                cloexec := ((0x80002#64 : BitVec 64).truncate 32 &&& AsmCore.O_CLOEXEC_W32) != 0#32,
                offset := 0, kind := .custom ANE_FD_TAG })) →
      sZ.dev = s.dev.setAne (s.dev.ane.setSlot (BitVec.ofNat 64 (4 + k)) (some none)) →
      (∀ a, sZ.cpu.mem.perm a = ctx.s0.mem.perm a) →
      (∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨ r = 26#5 ∨ r = 28#5 →
        sZ.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      sZ.cpu.readReg64 .x10 = BitVec.ofNat 64 (4 + k) →
      sZ.cpu.readReg64 .x21 = BitVec.ofNat 64 (k + 1) →
      (∀ j < 248, sZ.cpu.mem.read8 (srvBssAddr P.L (P.L.loadArgsBssOff + j)) = 0#8) →
      (∀ bOff < P.L.seg1MemSz, bOff < P.L.loadArgsBssOff ∨ P.L.loadArgsBssOff + 248 ≤ bOff →
        sZ.cpu.mem.read8 (srvBssAddr P.L bOff) =
          (s.cpu.mem.write64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * k)) (BitVec.ofNat 64 (4 + k))).read8 (srvBssAddr P.L bOff)) →
      VaneServerStepReachesTrace target done sZ (tr ++ [.ane (.aneOpen (BitVec.ofNat 64 (4 + k)))])) :
    VaneServerStepReachesTrace target done s tr := by
  have hB := srvBss_bounds P; have hSlotsLe := P.L.numSlots_le; unfold MAX_SERVER_PROGRAM_SLOTS at hSlotsLe
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  refine ss_cmpReg 9 .x21 .x24 hinv.running hpc hinv.memOk ?_
  have hcsFalse : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 k) (~~~BitVec.ofNat 64 P.L.numSlots) true).2 = false := by
    rw [(condHolds_after_cmp64 _ _).2.2.1]
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show P.L.numSlots < 2 ^ 64 by omega), decide_eq_false_iff_not]; omega
  refine ss_bCond_false 10 .CS 0x98#64 hinv.running rfl hinv.memOk
    (by simp only [CpuState.setPC, CpuState.setPState, hinv.x21, hinv.x24]; exact hcsFalse) ?_
  have hDevCfg := srvCfg_read64_at hinv.memOk 0 (SEG0_VADDR + P.L.devPathOff)
  refine ss_movn 11 .x0 99#16 0 (~~~99#64) hinv.running rfl hinv.memOk ?_
  refine ss_ldr64 12 .x1 .x19 0#64 (BitVec.ofNat 64 CFG_VADDR) (rodataAddr P.L.devPathOff)
    hinv.running rfl hinv.memOk (by simp [readReg64_writeReg64_gpr, hinv.x19]) hDevCfg.2 hDevCfg.1 ?_
  refine ss_movz 13 .x2 0x0002#16 0 0x0002#64 hinv.running rfl hinv.memOk ?_
  refine ss_movk 14 .x2 0x0008#16 16 0x80002#64 hinv.running rfl hinv.memOk (by simp [readReg64_writeReg64_gpr]) ?_
  refine ss_movz 15 .x3 0#16 0 0#64 hinv.running rfl hinv.memOk ?_
  refine ss_movz 16 .x8 56#16 0 SYS_OPENAT hinv.running rfl hinv.memOk ?_
  apply srv_with_state; intro sPreO hsPreO
  have hAlloc : sPreO.cpu.os.fs.allocFd = some (BitVec.ofNat 64 (4 + k)) := by
    have hosEq : sPreO.cpu.os = s.cpu.os := by rw [hsPreO]; rfl
    rw [hosEq, show (4 + k : Nat) = 3 + (k + 1) by omega]
    apply allocFd_eq_of_prefix (by unfold AsmCore.FsState.maxOpenFds; omega)
    · intro j hj hnone
      cases j with
      | zero => rcases hinv.fd3 with ⟨d3, hd3, _⟩; simp [hd3] at hnone
      | succ j' =>
        have ha := hinv.aneOpen j' (by omega); unfold isAneFd at ha
        rw [show 3 + (j' + 1) = 4 + j' by omega] at hnone; rw [hnone] at ha; cases ha
    · exact hinv.fdsFree (3 + (k + 1)) (by omega) (by unfold AsmCore.FsState.maxOpenFds; omega)
  refine step_srv_openat_ok (idx := 17) (fd := BitVec.ofNat 64 (4 + k))
    (by rw [hsPreO]; exact hinv.running) (by rw [hsPreO]; rfl)
    (by rw [hsPreO]; exact fetch_serverStart_eq hinv.memOk (idx := 17) (by decide) rfl)
    (by rw [hsPreO]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPreO]; simp [readReg64_writeReg64_gpr]; exact srvRodata_readCString_devPath hinv.memOk)
    (by rw [hsPreO]; exact hinv.deviceFaultNone)
    (by rw [hsPreO]; simp [readReg64_writeReg64_gpr]; decide)
    (by rw [hsPreO]; exact hasClosedFreeStdioSlot_of_zero hinv.stdioClosed0) hAlloc ?_
  intro sve1 _
  apply srv_with_state; intro sO hsO
  have hO_run : sO.cpu.status = .Running := by rw [hsO]; simp [hsPreO, hinv.running]
  have hO_memEq : sO.cpu.mem = s.cpu.mem := by rw [hsO, hsPreO]; rfl
  have hO_mem : ServerMemOk P ctx sO.cpu.mem := hO_memEq ▸ hinv.memOk
  have hO_x0 : sO.cpu.readReg64 .x0 = BitVec.ofNat 64 (4 + k) := by rw [hsO]; simp [syscallRetState_readReg64]
  have hO_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 8#5 →
      sO.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h3 h8 => by
    rw [hsO, hsPreO]; by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
        beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h8]
  refine ss_cmpImm 18 .x0 0#12 false hO_run (by rw [hsO]; rfl) hO_mem ?_
  refine ss_bCond_false 19 .LT 0x3c4#64 hO_run rfl hO_mem
    (by simp only [CpuState.setPC, CpuState.setPState, Bool.false_eq_true, ↓reduceIte, hO_x0]
        exact condHolds_lt_of_lt_2_63 (v := BitVec.ofNat 64 (4 + k))
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)) ?_
  refine ss_addRegLsl 20 .x9 .x20 .x21 3 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * k)) hO_run rfl hO_mem
    (by
      simp only [setPC_readReg64, setPState_readReg64,
        hO_reg 20#5 (by decide) (by decide) (by decide) (by decide) (by decide),
        hO_reg 21#5 (by decide) (by decide) (by decide) (by decide) (by decide), hinv.x20, hinv.x21]
      have hsh : BitVec.ofNat 64 k <<< (3 % 64) = BitVec.ofNat 64 (8 * k) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega), Nat.shiftLeft_eq]
        rw [show 2 ^ (3 % 64) = 8 by decide, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [hsh, srvBssAddr_add]) ?_
  have hwFd : sO.cpu.mem.canWrite (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * k)) 8 = true :=
    hO_mem.canWrite_bss (by omega)
  let mFd : Arm64.Memory := sO.cpu.mem.write64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * k)) (BitVec.ofNat 64 (4 + k))
  have hmemFd : ServerMemOk P ctx mFd := hO_mem.write64 _ hwFd
  refine ss_str64 21 .x0 .x9 0#64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * k)) (BitVec.ofNat 64 (4 + k))
    hO_run rfl hO_mem (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr, hO_x0]) hwFd ?_
  refine ss_movReg 22 .x10 .x0 (BitVec.ofNat 64 (4 + k)) hO_run rfl hmemFd
    (by simp [readReg64_writeReg64_gpr, hO_x0]) ?_
  refine ss_addImm 23 .x21 .x21 1#12 false (BitVec.ofNat 64 (k + 1)) hO_run rfl hmemFd
    (by simp [readReg64_writeReg64_gpr, hO_reg 21#5 (by decide) (by decide) (by decide) (by decide) (by decide), hinv.x21]
        apply BitVec.eq_of_toNat_eq; simp) ?_
  refine ss_movReg 24 .x9 .x23 (srvBssAddr P.L P.L.loadArgsBssOff) hO_run rfl hmemFd
    (by simp [readReg64_writeReg64_gpr, hO_reg 23#5 (by decide) (by decide) (by decide) (by decide) (by decide), hinv.x23]) ?_
  refine ss_movz 25 .x11 31#16 0 31#64 hO_run rfl hmemFd ?_
  apply srv_with_state; intro sPreZ hsPreZ
  have hPreZ_mem : sPreZ.cpu.mem = mFd := by rw [hsPreZ]; rfl
  refine srvZeroLoadArgsLoop 31 (by omega) (off := P.L.loadArgsBssOff) (s := sPreZ) (by omega)
    (by rw [hsPreZ]; exact hO_run) (by rw [hsPreZ]; rfl) (hPreZ_mem ▸ hmemFd)
    (by rw [hsPreZ]; simp [readReg64_writeReg64_gpr]) (by rw [hsPreZ]; simp [readReg64_writeReg64_gpr]) ?_
  intro sZ hZ_run hZ_pc hZ_mem hZ_os hZ_dev hZ_perm hZ_reg hZ_zero hZ_pres
  refine hcont sZ hZ_run hZ_pc hZ_mem ?_ ?_ ?_ ?_ ?_ ?_ hZ_zero ?_
  · rw [hZ_os, hsPreZ, hsO]; simp [hsPreO, readReg64_writeReg64_gpr]
  · rw [hZ_dev, hsPreZ, hsO, hsPreO]
  · intro a; rw [hZ_perm, hPreZ_mem]; unfold mFd Mem.write64; simp only [write8_perm, hO_memEq, hinv.permEq]
  · intro r hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [hZ_reg, hsPreZ, readReg64_writeReg64_gpr, hO_reg]
  · rw [hZ_reg 10#5 (by decide) (by decide), hsPreZ]; simp [readReg64_writeReg64_gpr]
  · rw [hZ_reg 21#5 (by decide) (by decide), hsPreZ]; simp [readReg64_writeReg64_gpr]
  · intro bOff h1 h2; rw [hZ_pres bOff h1 h2, hPreZ_mem]; simp only [mFd, hO_memEq]

private theorem srvLoadLoop_populate_args {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {k : Nat} {sZ : VaneState} {tr : List VaneEffect}
    (hkS : k < P.L.slots.length) (hrun : sZ.cpu.status = .Running) (hpc : sZ.cpu.pc = pcAt 30)
    (hmem : ServerMemOk P ctx sZ.cpu.mem)
    (hx23 : sZ.cpu.readReg64 .x23 = srvBssAddr P.L P.L.loadArgsBssOff)
    (hx26 : sZ.cpu.readReg64 .x26 = rodataAddr (P.L.slotTableOff + 32 * k))
    (hcont : ∀ sA4 : VaneState,
      sA4.cpu.status = .Running → sA4.cpu.pc = pcAt 38 →
      sA4.cpu.mem = ((((sZ.cpu.mem.write64 (srvBssAddr P.L P.L.loadArgsBssOff) (rodataAddr (P.L.slots[k]'hkS).hwxOff)).write64
        (srvBssAddr P.L P.L.loadArgsBssOff + 8#64) (BitVec.ofNat 64 (P.L.slots[k]'hkS).hwxSize)).write64
        (srvBssAddr P.L P.L.loadArgsBssOff + 16#64) (rodataAddr (P.L.slots[k]'hkS).secTableOff)).write64
        (srvBssAddr P.L P.L.loadArgsBssOff + 24#64) 4#64) →
      ServerMemOk P ctx sA4.cpu.mem → sA4.cpu.os = sZ.cpu.os → sA4.dev = sZ.dev →
      (∀ r : BitVec 5, r ≠ 9#5 → sA4.cpu.readReg64 (.gpr r) = sZ.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done sA4 tr) :
    VaneServerStepReachesTrace target done sZ tr := by
  have hB := srvBss_bounds P; let lay := P.L.slots[k]'hkS
  have hS0 := (srvRodata_read_slotEntry hmem hkS).1
  refine ss_ldr64 30 .x9 .x26 0#64 (rodataAddr (P.L.slotTableOff + 32 * k)) (rodataAddr lay.hwxOff)
    hrun hpc hmem (by rw [hx26, BitVec.add_zero]) hS0.2 hS0.1 ?_
  have hwA0 : sZ.cpu.mem.canWrite (srvBssAddr P.L P.L.loadArgsBssOff) 8 = true := hmem.canWrite_bss (by omega)
  let mA1 := sZ.cpu.mem.write64 (srvBssAddr P.L P.L.loadArgsBssOff) (rodataAddr lay.hwxOff)
  have hmemA1 : ServerMemOk P ctx mA1 := hmem.write64 _ hwA0
  refine ss_str64 31 .x9 .x23 0#64 (srvBssAddr P.L P.L.loadArgsBssOff) (rodataAddr lay.hwxOff)
    hrun rfl hmem (by simp [readReg64_writeReg64_gpr, hx23]) (by simp [readReg64_writeReg64_gpr]) hwA0 ?_
  have hS8 := (srvRodata_read_slotEntry hmemA1 hkS).2.1
  refine ss_ldr64 32 .x9 .x26 8#64 (rodataAddr (P.L.slotTableOff + 32 * k + 8)) (BitVec.ofNat 64 lay.hwxSize)
    hrun rfl hmemA1 (by simp [readReg64_writeReg64_gpr, hx26, rodataAddr_add]) hS8.2 hS8.1 ?_
  have hwA8 : mA1.canWrite (srvBssAddr P.L P.L.loadArgsBssOff + 8#64) 8 = true := by
    rw [srvBssAddr_add]; exact hmemA1.canWrite_bss (by omega)
  let mA2 := mA1.write64 (srvBssAddr P.L P.L.loadArgsBssOff + 8#64) (BitVec.ofNat 64 lay.hwxSize)
  have hmemA2 : ServerMemOk P ctx mA2 := hmemA1.write64 _ hwA8
  refine ss_str64 33 .x9 .x23 8#64 (srvBssAddr P.L P.L.loadArgsBssOff + 8#64) (BitVec.ofNat 64 lay.hwxSize)
    hrun rfl hmemA1 (by simp [readReg64_writeReg64_gpr, hx23]) (by simp [readReg64_writeReg64_gpr]) hwA8 ?_
  have hS16 := (srvRodata_read_slotEntry hmemA2 hkS).2.2
  refine ss_ldr64 34 .x9 .x26 16#64 (rodataAddr (P.L.slotTableOff + 32 * k + 16)) (rodataAddr lay.secTableOff)
    hrun rfl hmemA2 (by simp [readReg64_writeReg64_gpr, hx26, rodataAddr_add]) hS16.2 hS16.1 ?_
  have hwA16 : mA2.canWrite (srvBssAddr P.L P.L.loadArgsBssOff + 16#64) 8 = true := by
    rw [srvBssAddr_add]; exact hmemA2.canWrite_bss (by omega)
  let mA3 := mA2.write64 (srvBssAddr P.L P.L.loadArgsBssOff + 16#64) (rodataAddr lay.secTableOff)
  have hmemA3 : ServerMemOk P ctx mA3 := hmemA2.write64 _ hwA16
  refine ss_str64 35 .x9 .x23 16#64 (srvBssAddr P.L P.L.loadArgsBssOff + 16#64) (rodataAddr lay.secTableOff)
    hrun rfl hmemA2 (by simp [readReg64_writeReg64_gpr, hx23]) (by simp [readReg64_writeReg64_gpr]) hwA16 ?_
  refine ss_movz 36 .x9 4#16 0 4#64 hrun rfl hmemA3 ?_
  have hwA24 : mA3.canWrite (srvBssAddr P.L P.L.loadArgsBssOff + 24#64) 8 = true := by
    rw [srvBssAddr_add]; exact hmemA3.canWrite_bss (by omega)
  let mA4 := mA3.write64 (srvBssAddr P.L P.L.loadArgsBssOff + 24#64) 4#64
  have hmemA4 : ServerMemOk P ctx mA4 := hmemA3.write64 _ hwA24
  refine ss_str64 37 .x9 .x23 24#64 (srvBssAddr P.L P.L.loadArgsBssOff + 24#64) 4#64
    hrun rfl hmemA3 (by simp [readReg64_writeReg64_gpr, hx23]) (by simp [readReg64_writeReg64_gpr]) hwA24 ?_
  refine hcont _ hrun rfl rfl hmemA4 rfl rfl ?_
  intro r h9; by_cases h31 : r = 31#5
  · subst h31; rfl
  · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9]

/-- Phase 1 load loop (`load_loop`, `pcAt 9 → 48`): opens `/dev/accel/accel0` and calls
    `IOCTL_ANE_H16_LOAD_EXT` for all remaining `rem` program slots. -/
theorem srvLoadLoop_run {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P} {shm : ShmSlotState}
    {done : VaneState → List VaneEffect → Prop}
    (hTarget : P.vc.prog.graph.target = target ∧ P.vc.part.target = target)
    (rem : Nat) :
    ∀ {loaded : Nat} {s : VaneState} {tr : List VaneEffect},
      loaded + rem = P.L.numSlots →
      s.cpu.pc = pcAt 9 →
      PreMmapInv P ctx s tr loaded shm →
      (∀ s' tr',
        PreMmapInv P ctx s' tr' P.L.numSlots shm →
        s'.cpu.pc = pcAt 48 →
        VaneServerStepReachesTrace target done s' tr') →
      VaneServerStepReachesTrace target done s tr := by
  have hB := srvBss_bounds P; have hSlotsLe := P.L.numSlots_le; unfold MAX_SERVER_PROGRAM_SLOTS at hSlotsLe
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hSeg0Len : srv.elfBytes.length = P.L.seg0Len := by rw [P.L.elfBytes_eq, baBytes_length, P.L.buf_size]
  induction rem with
  | zero =>
    intro loaded s tr hsum hpc hinv hcont
    have hEq : loaded = P.L.numSlots := by omega
    subst hEq
    refine ss_cmpReg 9 .x21 .x24 hinv.running hpc hinv.memOk ?_
    refine ss_bCond_true 10 48 .CS 0x98#64 hinv.running rfl hinv.memOk
      (by simp only [CpuState.setPC, CpuState.setPState, hinv.x21, hinv.x24]; rw [(condHolds_after_cmp64 _ _).2.2.1]; simp) ?_
    exact hcont _ tr { hinv with } rfl
  | succ rem' ih =>
    intro k s tr hsum hpc hinv hcont
    have hk : k < P.L.numSlots := by omega
    have hkS : k < P.L.slots.length := P.L.slots_len.symm ▸ hk
    have hkH : k < chain.stageHwx.size := P.L.numSlots_eq ▸ hk
    let lay := P.L.slots[k]'hkS
    let vh := chain.stageHwx[k]'hkH
    refine srvLoadLoop_open_and_zero hk hpc hinv ?_
    intro sZ hZ_run hZ_pc hZ_mem hZ_os hZ_dev hZ_perm hZ_regS hZ_x10 hZ_x21 hZ_zero hZ_pres
    let mFd : Arm64.Memory := s.cpu.mem.write64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * k)) (BitVec.ofNat 64 (4 + k))
    let mA1 := sZ.cpu.mem.write64 (srvBssAddr P.L P.L.loadArgsBssOff) (rodataAddr lay.hwxOff)
    let mA2 := mA1.write64 (srvBssAddr P.L P.L.loadArgsBssOff + 8#64) (BitVec.ofNat 64 lay.hwxSize)
    let mA3 := mA2.write64 (srvBssAddr P.L P.L.loadArgsBssOff + 16#64) (rodataAddr lay.secTableOff)
    let mA4 := mA3.write64 (srvBssAddr P.L P.L.loadArgsBssOff + 24#64) 4#64
    refine srvLoadLoop_populate_args hkS hZ_run hZ_pc hZ_mem
      (by rw [show Reg.x23 = Reg.gpr 23#5 from rfl, hZ_regS 23#5 (by simp)]; exact hinv.x23)
      (by rw [show Reg.x26 = Reg.gpr 26#5 from rfl, hZ_regS 26#5 (by simp)]; exact hinv.x26) ?_
    intro sA4 hA4_run hA4_pc hA4_memEq hA4_mem hA4_os hA4_dev hA4_reg
    have hmemA4 : ServerMemOk P ctx mA4 := by
      change ServerMemOk P ctx ((((sZ.cpu.mem.write64 _ _).write64 _ _).write64 _ _).write64 _ _)
      rw [← hA4_memEq]; exact hA4_mem
    refine ss_movReg 38 .x0 .x10 (BitVec.ofNat 64 (4 + k)) hA4_run hA4_pc hA4_mem
      (by rw [hA4_reg 10#5 (by decide), hZ_x10]) ?_
    refine ss_movz 39 .x1 0x6447#16 0 0x6447#64 hA4_run rfl hA4_mem ?_
    refine ss_movk 40 .x1 0xc0f8#16 16 0xc0f86447#64 hA4_run rfl hA4_mem (by simp [readReg64_writeReg64_gpr]) ?_
    refine ss_movReg 41 .x2 .x23 (srvBssAddr P.L P.L.loadArgsBssOff) hA4_run rfl hA4_mem
      (by simp [readReg64_writeReg64_gpr, hA4_reg 23#5 (by decide), hZ_regS 23#5 (by simp), hinv.x23]) ?_
    refine ss_movz 42 .x8 29#16 0 SYS_IOCTL hA4_run rfl hA4_mem ?_
    apply srv_with_state; intro sPreL hsPreL
    have hPreL_run : sPreL.cpu.status = .Running := by rw [hsPreL]; exact hA4_run
    have hPreL_pc : sPreL.cpu.pc = pcAt 43 := by rw [hsPreL]; rfl
    have hPreL_memEq : sPreL.cpu.mem = mA4 := by rw [hsPreL]; exact hA4_memEq
    have hPreL_osEq : sPreL.cpu.os = sZ.cpu.os := by rw [hsPreL]; exact hA4_os
    have hPreL_devEq : sPreL.dev = sZ.dev := by rw [hsPreL]; exact hA4_dev
    rcases srvReadH16LoadExtArgs_populated P (off := P.L.loadArgsBssOff) (by omega) hZ_zero
      (rodataAddr lay.hwxOff) (BitVec.ofNat 64 lay.hwxSize) (rodataAddr lay.secTableOff) with
      ⟨hAp1, hAp2, hAp3, hAp4, hAp5, hAp6, hAp7, hAp8, hAp9, hAp10⟩
    rcases P.L.slot_blobs_at k hkS hkH with ⟨hHwxSzEq, _, _, _, _, hHwxAt, _, _, _, _, _⟩
    rcases P.stage_plan k hk with ⟨hSurfLo, hSurfHi, hHwxPos, hHwxMax, _⟩
    obtain ⟨hHwxRd, hHwxCanRd, _⟩ := srv_seg0_bytesAt_mem hmemA4 hHwxAt
    rw [baBytes_length] at hHwxRd hHwxCanRd
    rcases srvReadLoadSections_of_slot hmemA4 hk with ⟨hSecRng, hSecRd, hLoadSecs⟩
    have hSeal := chain.stageHwxSealed k hkH
    rcases sealHwxWithTarget_parts hSeal with ⟨hValHwx, ⟨fps, hVerFps⟩, hValSecs⟩
    have hVhTgt : vh.info.target = target := by
      have h1 := sealHwxWithTarget_target hSeal
      have h2 : chain.kind.target = P.vc.prog.graph.target := by
        rw [P.kind_eq]; rfl
      exact h1.trans (h2.trans hTarget.1)
    have hH16Ok : (target == .h16 && decide (sPreL.dev.ane.loadsTotal > 0)) = false := by
      rw [hPreL_devEq, hZ_dev]
      change (target == .h16 && decide (s.dev.ane.loadsTotal > 0)) = false
      rw [hinv.loadsTotalEq]
      cases ht : target with
      | h16 =>
        have h1 := P.h16_single_stage (hTarget.2.trans ht)
        have hk0 : k = 0 := by omega
        rw [hk0]; rfl
      | h17 => rfl
    have hOut1 : vh.info.surfaces.toList.foldl (fun n sf => if sf.direction == .output then n + 1 else n) 0 = 1 := by
      rcases srvStage_single_output_surface P hk with ⟨out0, hFilt, _⟩
      rw [foldl_count_output_eq_filter_len, Nat.zero_add]
      have h1 : (vh.info.surfaces.toList.filter (·.direction == .output)).length =
          (vh.info.surfaces.filter (·.direction == .output)).size := by
        rw [← Array.toList_filter, Array.length_toList]
      rw [h1, hFilt]; rfl
    have hMaxFileLt : maxFileSize < 2 ^ 64 := by decide
    have hHwxSzToNat : (BitVec.ofNat 64 lay.hwxSize).toNat = vh.hwx.size := by
      rw [hHwxSzEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hHwxRng : userRangeOk (rodataAddr lay.hwxOff) vh.hwx.size = true :=
      srvRodata_userRangeOk P.L (by have := hHwxAt.1; rw [hSeg0Len, baBytes_length] at this; omega)
    have hHwxBA : bytesToByteArray (mA4.readBytes (rodataAddr lay.hwxOff) vh.hwx.size) = vh.hwx := by
      unfold rodataAddr; rw [hHwxRd, bytesToByteArray_baBytes]
    have hArgWr : mA4.canWrite (srvBssAddr P.L P.L.loadArgsBssOff) H16_LOAD_EXT_ARGS_SIZE = true :=
      hmemA4.canWrite_bss (by unfold H16_LOAD_EXT_ARGS_SIZE; omega)
    have hArgRd : mA4.canRead (srvBssAddr P.L P.L.loadArgsBssOff) H16_LOAD_EXT_ARGS_SIZE = true :=
      hmemA4.canRead_bss (by unfold H16_LOAD_EXT_ARGS_SIZE; omega)
    have hArgRng : userRangeOk (srvBssAddr P.L P.L.loadArgsBssOff) H16_LOAD_EXT_ARGS_SIZE = true :=
      srvBss_userRangeOk P.L (by unfold H16_LOAD_EXT_ARGS_SIZE; omega)
    have hFdNonneg : ((BitVec.ofNat 64 (4 + k)).truncate 32).slt 0#32 = false := by
      have heq : (BitVec.ofNat 64 (4 + k)).truncate 32 = BitVec.ofNat 32 (4 + k) := by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
      rw [heq]; simp only [BitVec.slt, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 4 + k < 2 ^ 32 by omega), show 2 * (4 + k) < 2 ^ 32 by omega, ↓reduceIte,
        decide_eq_false_iff_not]; omega
    have hFdZE : ((BitVec.ofNat 64 (4 + k)).truncate 32).zeroExtend 64 = BitVec.ofNat 64 (4 + k) := by
      apply BitVec.eq_of_toNat_eq; simp only [BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show 4 + k < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 4 + k < 2 ^ 32 by omega)]
    have hPreL_x0 : sPreL.cpu.readReg64 .x0 = BitVec.ofNat 64 (4 + k) := by rw [hsPreL]; simp [readReg64_writeReg64_gpr]
    refine step_srv_ioctl_load_ext (idx := 43) (fd := BitVec.ofNat 64 (4 + k))
      (argPtr := srvBssAddr P.L P.L.loadArgsBssOff) (secs := vh.sections) (hwxBytes := vh.hwx)
      (info := vh.info) (summary := vh.summary) (fps := fps)
      hPreL_run hPreL_pc (hPreL_pc ▸ fetch_serverStart_eq (hPreL_memEq ▸ hmemA4) (idx := 43) (by decide) rfl)
      (by rw [hsPreL]; simp [readReg64_writeReg64_gpr])
      (by rw [hPreL_x0]; exact hFdNonneg) (by rw [hPreL_x0]; exact hFdZE)
      (by rw [hPreL_osEq, hZ_os]; unfold isAneFd
          simp [AsmCore.LinuxOsState.setFs, AsmCore.FsState.setFd]; decide)
      (by rw [hsPreL]; simp [readReg64_writeReg64_gpr]; decide)
      (by rw [hsPreL]; simp [readReg64_writeReg64_gpr])
      (by rw [hPreL_devEq, hZ_dev]; simp [VaneDeviceState.setAne, AneDeviceState.setSlot])
      hH16Ok hArgRng (hPreL_memEq ▸ hArgRd) (hPreL_memEq ▸ hArgWr)
      (by
        rw [hPreL_memEq]
        refine ⟨hAp5, hAp7, hAp8, hAp9, hAp10, by rw [hAp6]; decide, hAp4, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hAp2, hHwxSzToNat]; exact hHwxPos
        · rw [hAp2, hHwxSzToNat]; exact hHwxMax
        · rw [hAp1, hAp2, hHwxSzToNat]; exact hHwxRng
        · rw [hAp1, hAp2, hHwxSzToNat]; exact hHwxCanRd
        · rw [hAp3]; exact hSecRng
        · rw [hAp3]; exact hSecRd)
      (by rw [hPreL_memEq, hAp3]; exact hLoadSecs)
      (by rw [hPreL_memEq, hAp1, hAp2, hHwxSzToNat, hHwxBA])
      hValHwx hVhTgt hSurfLo (by unfold ANE_MAX_SURFACES; omega) hOut1 hVerFps hValSecs ?_
    intro sve2 _
    rcases srvMemOk_writeLoadExtInfo hmemA4 vh.info.surfaces hArgWr with ⟨hmemL, hpL⟩
    apply srv_with_state; intro sL hsL
    have hL_run : sL.cpu.status = .Running := by rw [hsL]; exact hPreL_run
    have hL_memEq : sL.cpu.mem = writeH16LoadExtSurfaceInfo mA4 (srvBssAddr P.L P.L.loadArgsBssOff) vh.info.surfaces := by
      rw [hsL]; simp [hPreL_memEq]
    have hL_mem : ServerMemOk P ctx sL.cpu.mem := hL_memEq ▸ hmemL
    have hL_x0 : sL.cpu.readReg64 .x0 = 0#64 := by rw [hsL]; simp [syscallRetState_readReg64]
    have hL_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 →
        sL.cpu.readReg64 (.gpr r) = sZ.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h8 h9 => by
      rw [hsL, hsPreL]; by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31,
          beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h8, hA4_reg r h9]
    have hL26 : sL.cpu.readReg64 .x26 = rodataAddr (P.L.slotTableOff + 32 * k) := by
      rw [show Reg.x26 = Reg.gpr 26#5 from rfl,
          hL_reg 26#5 (by decide) (by decide) (by decide) (by decide) (by decide),
          hZ_regS 26#5 (by simp)]; exact hinv.x26
    refine srvLoadLoop_after_ioctl (k := k) hL_run (by rw [hsL]; rfl) hL_mem hL_x0 hL26 ?_
    intro sEnd hEnd_run hEnd_pc hEnd_memL hEnd_osL hEnd_devL hEnd_x26 hEnd_regL
    have hEnd_mem : sEnd.cpu.mem = writeH16LoadExtSurfaceInfo mA4 (srvBssAddr P.L P.L.loadArgsBssOff) vh.info.surfaces :=
      hEnd_memL.trans hL_memEq
    have hEnd_perm : ∀ a, sEnd.cpu.mem.perm a = ctx.s0.mem.perm a := fun a => by
      have hpW64 : ∀ (m : Arm64.Memory) p v, (m.write64 p v).perm a = m.perm a :=
        fun _ _ _ => by unfold Mem.write64; simp only [write8_perm]
      have hpA4 : mA4.perm a = mA3.perm a := hpW64 _ _ _
      have hpA3 : mA3.perm a = mA2.perm a := hpW64 _ _ _
      have hpA2 : mA2.perm a = mA1.perm a := hpW64 _ _ _
      have hpA1 : mA1.perm a = sZ.cpu.mem.perm a := hpW64 _ _ _
      rw [hEnd_mem, hpL, hpA4, hpA3, hpA2, hpA1, hZ_perm]
    have hEnd_os : sEnd.cpu.os = s.cpu.os.setFs (s.cpu.os.fs.setFd (BitVec.ofNat 64 (4 + k))
        (some { path := ANE_DEV_PATH, accMode := .rdwr, append := false,
                cloexec := ((0x80002#64 : BitVec 64).truncate 32 &&& AsmCore.O_CLOEXEC_W32) != 0#32,
                offset := 0, kind := .custom ANE_FD_TAG })) := by
      rw [hEnd_osL, hsL, hPreL_osEq, hZ_os]; rfl
    have hEnd_read8_outside_load : ∀ off < P.L.seg1MemSz,
        (off < P.L.loadArgsBssOff ∨ P.L.loadArgsBssOff + 248 ≤ off) →
        sEnd.cpu.mem.read8 (srvBssAddr P.L off) = mFd.read8 (srvBssAddr P.L off) := fun off hoff hout => by
      rw [hEnd_mem]
      have h1 := read8_writeH16LoadExtSurfaceInfo_ne mA4 vh.info.surfaces (argPtr := P.L.seg1Vaddr + P.L.loadArgsBssOff)
        (a := P.L.seg1Vaddr + off) (by unfold H16_LOAD_EXT_ARGS_SIZE; omega)
        (by unfold H16_LOAD_EXT_ARGS_SIZE; omega) (by omega)
      change (writeH16LoadExtSurfaceInfo mA4 (BitVec.ofNat 64 (P.L.seg1Vaddr + P.L.loadArgsBssOff)) vh.info.surfaces).read8
          (BitVec.ofNat 64 (P.L.seg1Vaddr + off)) = _
      rw [h1]
      have h4 := srvRead8_write64_outside_bss mA3 4#64 (wOff := P.L.loadArgsBssOff + 24) (by omega) hoff (by omega)
      have h3 := srvRead8_write64_outside_bss mA2 (rodataAddr lay.secTableOff) (wOff := P.L.loadArgsBssOff + 16) (by omega) hoff (by omega)
      have h2 := srvRead8_write64_outside_bss mA1 (BitVec.ofNat 64 lay.hwxSize) (wOff := P.L.loadArgsBssOff + 8) (by omega) hoff (by omega)
      have h0 := srvRead8_write64_outside_bss sZ.cpu.mem (rodataAddr lay.hwxOff) (wOff := P.L.loadArgsBssOff) (by omega) hoff (by omega)
      have hmA : mA4.read8 (srvBssAddr P.L off) = sZ.cpu.mem.read8 (srvBssAddr P.L off) := by
        have e4 : mA4 = mA3.write64 (srvBssAddr P.L (P.L.loadArgsBssOff + 24)) 4#64 := by simp only [mA4, srvBssAddr_add]
        have e3 : mA3 = mA2.write64 (srvBssAddr P.L (P.L.loadArgsBssOff + 16)) (rodataAddr lay.secTableOff) := by simp only [mA3, srvBssAddr_add]
        have e2 : mA2 = mA1.write64 (srvBssAddr P.L (P.L.loadArgsBssOff + 8)) (BitVec.ofNat 64 lay.hwxSize) := by simp only [mA2, srvBssAddr_add]
        rw [e4, h4, e3, h3, e2, h2]; exact h0
      change mA4.read8 (srvBssAddr P.L off) = _
      rw [hmA, hZ_pres off hoff (by omega)]
    have hEnd_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ 9#5 → r ≠ 26#5 →
        sEnd.cpu.readReg64 (.gpr r) = sZ.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h8 h9 h26 =>
      (hEnd_regL r h26).trans (hL_reg r h0 h1 h2 h8 h9)
    have hEnd_ane : sEnd.dev.ane =
        (s.dev.ane.setSlot (BitVec.ofNat 64 (4 + k)) (some none)).withLoadedProg (BitVec.ofNat 64 (4 + k))
          { hwx := vh.hwx, info := vh.info, summary := vh.summary, fps := fps, sections := vh.sections } := by
      rw [hEnd_devL, hsL, hPreL_devEq, hZ_dev]; rfl
    have hInvNext : PreMmapInv P ctx sEnd ((tr ++ [.ane (.aneOpen (BitVec.ofNat 64 (4 + k)))]) ++ [.ane (.aneLoad (BitVec.ofNat 64 (4 + k)) vh.hwx)]) (k + 1) shm := {
      running := hEnd_run
      memOk := hEnd_mem ▸ hmemL
      permEq := hEnd_perm
      loadedLe := by omega
      x19 := by rw [hEnd_reg 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hZ_regS 19#5 (by simp), hinv.x19]
      x20 := by rw [hEnd_reg 20#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hZ_regS 20#5 (by simp), hinv.x20]
      x21 := by rw [hEnd_reg 21#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hZ_x21]
      x23 := by rw [hEnd_reg 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hZ_regS 23#5 (by simp), hinv.x23]
      x24 := by rw [hEnd_reg 24#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hZ_regS 24#5 (by simp), hinv.x24]
      x25 := by rw [hEnd_reg 25#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hZ_regS 25#5 (by simp), hinv.x25]
      x26 := hEnd_x26
      x28 := by rw [hEnd_reg 28#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hZ_regS 28#5 (by simp), hinv.x28]
      traceNil := by rw [hEnd_os]; exact hinv.traceNil
      stdinPos0 := by rw [hEnd_os]; simp [AsmCore.LinuxOsState.setFs, AsmCore.FsState.setFd, hinv.stdinPos0]
      stdioClosed0 := by rw [hEnd_os]; simp [AsmCore.LinuxOsState.setFs, AsmCore.FsState.setFd, hinv.stdioClosed0]
      stdinQueueNil := by rw [hEnd_os]; simp [AsmCore.LinuxOsState.setFs, AsmCore.FsState.setFd, hinv.stdinQueueNil]
      fd0 := by
        rcases hinv.fd0 with ⟨d0, hd0, h1, h2⟩
        have hne : (0#64 : BitVec 64) ≠ BitVec.ofNat 64 (4 + k) := bss_addr_ne_of_disjoint (by omega) (by decide) (by omega)
        exact ⟨d0, by rw [hEnd_os]; simp [AsmCore.LinuxOsState.setFs, AsmCore.FsState.setFd, hne, hd0], h1, h2⟩
      fd1 := by
        rcases hinv.fd1 with ⟨d1, hd1, h1, h2⟩
        have hne : (1#64 : BitVec 64) ≠ BitVec.ofNat 64 (4 + k) := bss_addr_ne_of_disjoint (by omega) (by decide) (by omega)
        exact ⟨d1, by rw [hEnd_os]; simp [AsmCore.LinuxOsState.setFs, AsmCore.FsState.setFd, hne, hd1], h1, h2⟩
      fd3 := by
        rcases hinv.fd3 with ⟨d3, hd3, h1⟩
        have hne : (3#64 : BitVec 64) ≠ BitVec.ofNat 64 (4 + k) := bss_addr_ne_of_disjoint (by omega) (by decide) (by omega)
        exact ⟨d3, by rw [hEnd_os]; simp [AsmCore.LinuxOsState.setFs, AsmCore.FsState.setFd, hne, hd3], h1⟩
      aneOpen := fun j hj => by
        rw [hEnd_os]; unfold isAneFd; simp only [AsmCore.LinuxOsState.setFs, AsmCore.FsState.setFd]
        by_cases hjk : j = k
        · subst hjk; simp; decide
        · have hne : BitVec.ofNat 64 (4 + j) ≠ BitVec.ofNat 64 (4 + k) := bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)
          simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]; exact hinv.aneOpen j (by omega)
      fdsFree := fun n h1 h2 => by
        have hMaxF : AsmCore.FsState.maxOpenFds = 1024 := rfl
        have hne : BitVec.ofNat 64 n ≠ BitVec.ofNat 64 (4 + k) := bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)
        rw [hEnd_os]; simp only [AsmCore.LinuxOsState.setFs, AsmCore.FsState.setFd, beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
        exact hinv.fdsFree n (by omega) h2
      slotFdsMem := fun j hj => by
        have hr64 : sEnd.cpu.mem.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) =
            mFd.read64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * j)) := by
          apply read64_eq_of_read8; intro b hb
          rw [srvBssAddr_add]; exact hEnd_read8_outside_load _ (by omega) (Or.inl (by omega))
        rw [hr64]
        by_cases hjk : j = k
        · subst hjk; exact read64_write64_self _ _ _
        · rw [show mFd = s.cpu.mem.write64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * k)) (BitVec.ofNat 64 (4 + k)) from rfl]
          rw [srvRead64_write64_disjoint_bss _ _ (by omega) (by omega) (by omega)]
          exact hinv.slotFdsMem j (by omega)
      inBssZero := fun off hlo hhi => by
        rw [hEnd_read8_outside_load off hhi (Or.inr (by omega))]
        rw [show mFd = s.cpu.mem.write64 (srvBssAddr P.L (P.L.slotFdsBssOff + 8 * k)) (BitVec.ofNat 64 (4 + k)) from rfl]
        rw [srvRead8_write64_outside_bss _ _ (by omega) hhi (Or.inr (by omega))]
        exact hinv.inBssZero off hlo hhi
      aneSlots := fun j hj => by
        rw [hEnd_ane]; unfold AneDeviceState.withLoadedProg AneDeviceState.setSlot; dsimp only []
        by_cases hjk : j = k
        · subst hjk
          exact ⟨{ hwx := vh.hwx, info := vh.info, summary := vh.summary, fps := fps, sections := vh.sections },
            by simp, rfl, rfl, rfl, hVerFps⟩
        · have hne : BitVec.ofNat 64 (4 + j) ≠ BitVec.ofNat 64 (4 + k) := bss_addr_ne_of_disjoint (by omega) (by omega) (by omega)
          simp [beq_false_of_ne hne]; exact hinv.aneSlots j (by omega)
      slotsNoneOut := fun fd hnot => by
        rw [hEnd_ane]; unfold AneDeviceState.withLoadedProg AneDeviceState.setSlot; dsimp only []
        have hne : fd ≠ BitVec.ofNat 64 (4 + k) := hnot k (by omega)
        simp [beq_false_of_ne hne]; exact hinv.slotsNoneOut fd (fun j hj => hnot j (by omega))
      dmabufsNone := by rw [hEnd_ane]; exact hinv.dmabufsNone
      fencesNone := by rw [hEnd_ane]; exact hinv.fencesNone
      shmEq := by rw [hEnd_ane]; exact hinv.shmEq
      weightsNone := by rw [hEnd_ane]; exact hinv.weightsNone
      deviceFaultNone := by rw [hEnd_ane]; exact hinv.deviceFaultNone
      loadsTotalEq := by rw [hEnd_ane]; change s.dev.ane.loadsTotal + 1 = k + 1; rw [hinv.loadsTotalEq]
      openCnt := by rw [aneOpenCount_append, aneOpenCount_append, hinv.openCnt]; rfl
      loadCnt := by rw [aneLoadCount_append, aneLoadCount_append, hinv.loadCnt]; rfl
      closeCnt := by rw [aneCloseCount_append, aneCloseCount_append, hinv.closeCnt]; rfl
      execCnt := by rw [accelExecCount_append, accelExecCount_append, hinv.execCnt]; rfl
    }
    exact ih (by omega) hEnd_pc hInvNext hcont

/-- Phase 0 config loads (`pcAt 0 → 9`). -/
theorem srv_startup_open_run {target : TaskStream.Target} {chain buf srv}
    {P : CompiledServerPlan chain buf srv} {ctx : ServerLoadedCtx P}
    {done : VaneState → List VaneEffect → Prop} {s0 : VaneState}
    (hrun : s0.cpu.status = .Running)
    (hpc : s0.cpu.pc = BitVec.ofNat 64 ENTRY_VADDR)
    (hmem : ServerMemOk P ctx s0.cpu.mem)
    (hcont : ∀ s1,
      s1.cpu.status = .Running →
      s1.cpu.pc = pcAt 9 →
      s1.cpu.mem = s0.cpu.mem →
      s1.cpu.os = s0.cpu.os →
      s1.dev = s0.dev →
      s1.cpu.readReg64 Reg.x19 = BitVec.ofNat 64 CFG_VADDR →
      s1.cpu.readReg64 Reg.x20 = srvBssAddr P.L P.L.slotFdsBssOff →
      s1.cpu.readReg64 Reg.x21 = 0#64 →
      s1.cpu.readReg64 Reg.x23 = srvBssAddr P.L P.L.loadArgsBssOff →
      s1.cpu.readReg64 Reg.x24 = BitVec.ofNat 64 P.L.numSlots →
      s1.cpu.readReg64 Reg.x25 = BitVec.ofNat 64 P.L.numSlots →
      s1.cpu.readReg64 Reg.x26 = rodataAddr P.L.slotTableOff →
      s1.cpu.readReg64 Reg.x28 = 0#64 →
      VaneServerStepReachesTrace target done s1 []) :
    VaneServerStepReachesTrace target done s0 [] := by
  have hcfg12 := srvCfg_read64_at hmem 12 (P.L.seg1Vaddr + P.L.slotFdsBssOff)
  have hcfg13 := srvCfg_read64_at hmem 13 (P.L.seg1Vaddr + P.L.loadArgsBssOff)
  have hcfg1 := srvCfg_read64_at hmem 1 P.L.numSlots
  have hcfg3 := srvCfg_read64_at hmem 3 P.L.steps.length
  have hcfg2 := srvCfg_read64_at hmem 2 (SEG0_VADDR + P.L.slotTableOff)
  have hpc0 : s0.cpu.pc = pcAt 0 := by rw [hpc]; rfl
  refine ss_movz 0 .x19 0x0800#16 0 0x0800#64 hrun hpc0 hmem ?_
  refine ss_movk 1 .x19 0x0040#16 16 (BitVec.ofNat 64 CFG_VADDR) hrun rfl hmem
    (by simp [readReg64_writeReg64_gpr]; unfold CFG_VADDR; decide) ?_
  refine ss_ldr64 2 .x20 .x19 0x60#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 12)) (srvBssAddr P.L P.L.slotFdsBssOff)
    hrun rfl hmem (by simp [readReg64_writeReg64_gpr]; unfold CFG_VADDR; decide) hcfg12.2 hcfg12.1 ?_
  refine ss_movz 3 .x21 0#16 0 0#64 hrun rfl hmem ?_
  refine ss_ldr64 4 .x23 .x19 0x68#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 13)) (srvBssAddr P.L P.L.loadArgsBssOff)
    hrun rfl hmem (by simp [readReg64_writeReg64_gpr]; unfold CFG_VADDR; decide) hcfg13.2 hcfg13.1 ?_
  refine ss_ldr64 5 .x24 .x19 0x08#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 1)) (BitVec.ofNat 64 P.L.numSlots)
    hrun rfl hmem (by simp [readReg64_writeReg64_gpr]; unfold CFG_VADDR; decide) hcfg1.2 hcfg1.1 ?_
  refine ss_ldr64 6 .x25 .x19 0x18#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 3)) (BitVec.ofNat 64 P.L.numSlots)
    hrun rfl hmem (by simp [readReg64_writeReg64_gpr]; unfold CFG_VADDR; decide) hcfg3.2 (P.steps_len ▸ hcfg3.1) ?_
  refine ss_ldr64 7 .x26 .x19 0x10#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 2)) (rodataAddr P.L.slotTableOff)
    hrun rfl hmem (by simp [readReg64_writeReg64_gpr]; unfold CFG_VADDR; decide) hcfg2.2 hcfg2.1 ?_
  refine ss_movz 8 .x28 0#16 0 0#64 hrun rfl hmem ?_
  apply srv_with_state; intro s1 hs1
  exact hcont s1 (by rw [hs1]; exact hrun) (by rw [hs1]; rfl) (by rw [hs1]; rfl) (by rw [hs1]; rfl) (by rw [hs1])
    (by rw [hs1]; simp [readReg64_writeReg64_gpr]) (by rw [hs1]; simp [readReg64_writeReg64_gpr])
    (by rw [hs1]; simp [readReg64_writeReg64_gpr]) (by rw [hs1]; simp [readReg64_writeReg64_gpr])
    (by rw [hs1]; simp [readReg64_writeReg64_gpr]) (by rw [hs1]; simp [readReg64_writeReg64_gpr])
    (by rw [hs1]; simp [readReg64_writeReg64_gpr]) (by rw [hs1]; simp [readReg64_writeReg64_gpr])

end Vane.Proofs.Elf.ServerLoadLoop
