module

public import Vane.Proofs.Elf.Server.Loader

import Vane.Proofs.Elf.Core.Loader
import Vane.Proofs.Elf.Core.Padding
import all Vane.Proofs.Elf.Server.Loader
import Vane.Proofs.Elf.Core.StepRules

public section

/-!
# `VaneServer` `.rodata` Descriptor Readouts & Copy Separation (`Vane.Proofs.Elf.ServerRodata`)

Proves:
1. User-range & `.bss` byte-slice helpers (`srvRodata_userRangeOk`, `srvBss_userRangeOk`,
   `srvReadBytes_append_bss`, `srvReadBytes_subrange_bss`, `srvRead8_write64_outside_bss`,
   `srvRead64_write64_disjoint_bss`).
2. `.rodata` descriptor readouts under `ServerMemOk`: `srvRodata_read_copyOp`,
   `srvRodata_read_slotEntry`, `srvRodata_read_stepEntry`, `srvRodata_read_h16Buffers`,
   and `srvRodata_readBytes_constSlice`.
3. Leaf ordering & copy-op separation (`srvLeafBss_lt_stageOut`, `srvInLayout_bounds_bss`,
   `srvPackedSlots_copies_props`, `srvStageSurfs_copies_props`, `srvStage_copies_separated`,
   `srvGather_copies_separated`).
-/

namespace Vane.Proofs.Elf.ServerRodata

open AsmCore
open Arm64
open Vane.Hwx
open Vane.Backend.Partition
open Vane.UnifiedChain
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Loader
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.Padding
open Vane.Proofs.Elf.ServerLayout
open Vane.Proofs.Elf.ServerLoader

-- ============================================================================
-- 1. User-Range & `.bss` Memory Helpers
-- ============================================================================

theorem srvRodata_userRangeOk {chain buf srv} (L : CompiledServerLayout chain buf srv)
    {off len : Nat} (hfit : off + len ≤ L.seg0Len) :
    userRangeOk (rodataAddr off) len = true := by
  have hSeg1 : SEG0_VADDR + L.seg0Len ≤ L.seg1Vaddr := by
    rw [L.seg1Vaddr_eq]; exact alignUp_ge _ _
  have hMax := L.userEnd_le
  have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  unfold userRangeOk rodataAddr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [decide_eq_true_eq]; omega

theorem srvBss_userRangeOk {chain buf srv} (L : CompiledServerLayout chain buf srv)
    {off len : Nat} (hfit : off + len ≤ L.seg1MemSz) :
    userRangeOk (srvBssAddr L off) len = true := by
  have hMax := L.userEnd_le
  have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  unfold userRangeOk srvBssAddr
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [decide_eq_true_eq]; omega

theorem srvReadBytes_append_bss {chain buf srv} {P : CompiledServerPlan chain buf srv}
    (m : Arm64.Memory) {off n1 n2 : Nat} :
    m.readBytes (srvBssAddr P.L off) (n1 + n2) =
      m.readBytes (srvBssAddr P.L off) n1 ++ m.readBytes (srvBssAddr P.L (off + n1)) n2 := by
  induction n1 generalizing off with
  | zero => simp [Mem.readBytes]
  | succ k ih =>
    rw [Nat.succ_add]
    simp only [Mem.readBytes, show srvBssAddr P.L off + 1#64 = srvBssAddr P.L (off + 1) from srvBssAddr_add P.L off 1,
      List.cons_append]
    congr 1
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using ih (off := off + 1)

theorem srvReadBytes_subrange_bss {chain buf srv} {P : CompiledServerPlan chain buf srv}
    (m : Arm64.Memory) {base rel len tot : Nat} (hfit : rel + len ≤ tot) :
    m.readBytes (srvBssAddr P.L (base + rel)) len =
      ((m.readBytes (srvBssAddr P.L base) tot).drop rel).take len := by
  have htot : tot = rel + (len + (tot - (rel + len))) := by omega
  have hlen1 : (m.readBytes (srvBssAddr P.L base) rel).length = rel := readBytes_len _ _ _
  have hlen2 : (m.readBytes (srvBssAddr P.L (base + rel)) len).length = len := readBytes_len _ _ _
  rw [htot, srvReadBytes_append_bss m, List.drop_append_of_le_length (by omega),
      List.drop_eq_nil_of_le (by omega), List.nil_append,
      srvReadBytes_append_bss m, List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]

theorem srvRead8_write64_outside_bss {chain buf srv} {P : CompiledServerPlan chain buf srv}
    (m : Arm64.Memory) {wOff off : Nat} (v : BitVec 64)
    (hw : wOff + 8 ≤ P.L.seg1MemSz) (ho : off < P.L.seg1MemSz)
    (hdisj : off < wOff ∨ wOff + 8 ≤ off) :
    (m.write64 (srvBssAddr P.L wOff) v).read8 (srvBssAddr P.L off) = m.read8 (srvBssAddr P.L off) := by
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  refine read8_write64_ne m v (fun k hk heq => ?_)
  rw [srvBssAddr_add] at heq
  have htn := congrArg BitVec.toNat heq; unfold srvBssAddr at htn
  simp only [BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show P.L.seg1Vaddr + off < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show P.L.seg1Vaddr + (wOff + k) < 2 ^ 64 by omega)] at htn
  omega

theorem srvRead64_write64_disjoint_bss {chain buf srv} {P : CompiledServerPlan chain buf srv}
    (m : Arm64.Memory) {wOff rOff : Nat} (v : BitVec 64)
    (hw : wOff + 8 ≤ P.L.seg1MemSz) (hr : rOff + 8 ≤ P.L.seg1MemSz)
    (hdisj : rOff + 8 ≤ wOff ∨ wOff + 8 ≤ rOff) :
    (m.write64 (srvBssAddr P.L wOff) v).read64 (srvBssAddr P.L rOff) = m.read64 (srvBssAddr P.L rOff) := by
  have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  exact read64_write64_disjoint m v (a := P.L.seg1Vaddr + wOff) (b := P.L.seg1Vaddr + rOff)
    (by omega) (by omega) (by omega)

-- ============================================================================
-- 2. `.rodata` Descriptor Readouts under `ServerMemOk`
-- ============================================================================

theorem srvRodata_read_copyOp {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {off : Nat} {cp : ElfCopyOp}
    (hba : BytesAt srv.elfBytes off (copyOpEntryBytes P.L.seg1Vaddr cp)) :
    (m.read64 (rodataAddr off) = srvBssAddr P.L cp.dstBssOff ∧ m.canRead (rodataAddr off) 8 = true) ∧
    (m.read64 (rodataAddr (off + 8)) = srvBssAddr P.L cp.srcBssOff ∧ m.canRead (rodataAddr (off + 8)) 8 = true) ∧
    (m.read64 (rodataAddr (off + 16)) = BitVec.ofNat 64 cp.byteLen ∧ m.canRead (rodataAddr (off + 16)) 8 = true) := by
  let xs : List Nat := [P.L.seg1Vaddr + cp.dstBssOff, P.L.seg1Vaddr + cp.srcBssOff, cp.byteLen, 0]
  have hflat : BytesAt srv.elfBytes off (xs.flatMap u64BytesLE) := by
    simpa [xs, copyOpEntryBytes, List.append_assoc] using hba
  have h0 := srvRodata_read64 hmem (bytesAt_u64_chunk hflat (k := 0) (by simp [xs]))
  have h1 := srvRodata_read64 hmem (bytesAt_u64_chunk hflat (k := 1) (by simp [xs]))
  have h2 := srvRodata_read64 hmem (bytesAt_u64_chunk hflat (k := 2) (by simp [xs]))
  exact ⟨by simpa [xs, rodataAddr, srvBssAddr] using h0,
         by simpa [xs, rodataAddr, srvBssAddr] using h1,
         by simpa [xs, rodataAddr] using h2⟩

theorem srvRodata_read_slotEntry {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {i : Nat} (hi : i < P.L.slots.length) :
    let lay := P.L.slots[i]'hi
    let base := P.L.slotTableOff + 32 * i
    (m.read64 (rodataAddr base) = rodataAddr lay.hwxOff ∧ m.canRead (rodataAddr base) 8 = true) ∧
    (m.read64 (rodataAddr (base + 8)) = BitVec.ofNat 64 lay.hwxSize ∧ m.canRead (rodataAddr (base + 8)) 8 = true) ∧
    (m.read64 (rodataAddr (base + 16)) = rodataAddr lay.secTableOff ∧ m.canRead (rodataAddr (base + 16)) 8 = true) := by
  intro lay base
  have hba := P.L.slotTable_at i hi
  let xs : List Nat := [SEG0_VADDR + lay.hwxOff, lay.hwxSize, SEG0_VADDR + lay.secTableOff, 0]
  have hflat : BytesAt srv.elfBytes base (xs.flatMap u64BytesLE) := by
    simpa [xs, slotTableEntryBytes, lay, base, List.append_assoc] using hba
  have h0 := srvRodata_read64 hmem (bytesAt_u64_chunk hflat (k := 0) (by simp [xs]))
  have h1 := srvRodata_read64 hmem (bytesAt_u64_chunk hflat (k := 1) (by simp [xs]))
  have h2 := srvRodata_read64 hmem (bytesAt_u64_chunk hflat (k := 2) (by simp [xs]))
  exact ⟨by simpa [xs, rodataAddr] using h0,
         by simpa [xs, rodataAddr] using h1,
         by simpa [xs, rodataAddr] using h2⟩

theorem srvRodata_read_stepEntry {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {i : Nat} (hi : i < P.L.steps.length) :
    let lay := P.L.steps[i]'hi
    let base := P.L.stepTableOff + 48 * i
    (m.read64 (rodataAddr base) = BitVec.ofNat 64 lay.slotIdx ∧ m.canRead (rodataAddr base) 8 = true) ∧
    (m.read64 (rodataAddr (base + 8)) = rodataAddr lay.bufTableOff ∧ m.canRead (rodataAddr (base + 8)) 8 = true) ∧
    (m.read64 (rodataAddr (base + 16)) = BitVec.ofNat 64 lay.bufCount ∧ m.canRead (rodataAddr (base + 16)) 8 = true) ∧
    (m.read64 (rodataAddr (base + 24)) =
      (if lay.copyCount == 0 then 0#64 else rodataAddr lay.copyTableOff) ∧
      m.canRead (rodataAddr (base + 24)) 8 = true) ∧
    (m.read64 (rodataAddr (base + 32)) = BitVec.ofNat 64 lay.copyCount ∧ m.canRead (rodataAddr (base + 32)) 8 = true) := by
  intro lay base
  have hba := P.L.stepTable_at i hi
  let xs : List Nat :=
    [lay.slotIdx, SEG0_VADDR + lay.bufTableOff, lay.bufCount,
     if lay.copyCount == 0 then 0 else SEG0_VADDR + lay.copyTableOff, lay.copyCount, 0]
  have hflat : BytesAt srv.elfBytes base (xs.flatMap u64BytesLE) := by
    simpa [xs, stepTableEntryBytes, lay, base, List.append_assoc] using hba
  have h0 := srvRodata_read64 hmem (bytesAt_u64_chunk hflat (k := 0) (by simp [xs]))
  have h1 := srvRodata_read64 hmem (bytesAt_u64_chunk hflat (k := 1) (by simp [xs]))
  have h2 := srvRodata_read64 hmem (bytesAt_u64_chunk hflat (k := 2) (by simp [xs]))
  have h3 := srvRodata_read64 hmem (bytesAt_u64_chunk hflat (k := 3) (by simp [xs]))
  have h4 := srvRodata_read64 hmem (bytesAt_u64_chunk hflat (k := 4) (by simp [xs]))
  refine ⟨by simpa [xs, rodataAddr] using h0,
          by simpa [xs, rodataAddr] using h1,
          by simpa [xs, rodataAddr] using h2,
          ?_,
          by simpa [xs, rodataAddr] using h4⟩
  cases hc : (lay.copyCount == 0) <;> simpa [xs, hc, rodataAddr] using h3

private theorem canRead_append {m : Arm64.Memory} {a : BitVec 64} {n1 n2 : Nat}
    (h1 : m.canRead a n1 = true) (h2 : m.canRead (a + BitVec.ofNat 64 n1) n2 = true) :
    m.canRead a (n1 + n2) = true := by
  unfold Mem.canRead at h1 h2 ⊢
  simp only [Bool.and_eq_true] at h1 h2 ⊢
  have hap : ∀ (p : Option Perm → Bool) (x : BitVec 64) (k1 k2 : Nat),
      m.allPerm p x k1 = true → m.allPerm p (x + BitVec.ofNat 64 k1) k2 = true →
      m.allPerm p x (k1 + k2) = true := by
    intro p x k1 k2; induction k1 generalizing x with
    | zero => simp [Mem.allPerm]
    | succ m1 ihm =>
      intro ha hb; rw [Nat.succ_add]; unfold Mem.allPerm at ha ⊢
      simp only [Bool.and_eq_true] at ha ⊢
      refine ⟨ha.1, ihm (x + 1#64) ha.2 ?_⟩
      have hadd : x + 1#64 + BitVec.ofNat 64 m1 = x + BitVec.ofNat 64 (m1 + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rwa [hadd]
  have ham : ∀ (x : BitVec 64) (k1 k2 : Nat),
      m.allMetaReadable x k1 = true → m.allMetaReadable (x + BitVec.ofNat 64 k1) k2 = true →
      m.allMetaReadable x (k1 + k2) = true := by
    intro x k1 k2; induction k1 generalizing x with
    | zero => simp [Mem.allMetaReadable]
    | succ m1 ihm =>
      intro ha hb; rw [Nat.succ_add]; unfold Mem.allMetaReadable at ha ⊢
      simp only [Bool.and_eq_true] at ha ⊢
      refine ⟨ha.1, ihm (x + 1#64) ha.2 ?_⟩
      have hadd : x + 1#64 + BitVec.ofNat 64 m1 = x + BitVec.ofNat 64 (m1 + 1) := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp; omega
      rwa [hadd]
  exact ⟨hap _ a n1 n2 h1.1 h2.1, ham a n1 n2 h1.2 h2.2⟩

theorem srvRodata_read_h16Buffers {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {i : Nat} (hi : i < P.L.steps.length) :
    let lay := P.L.steps[i]'hi
    userRangeOk (rodataAddr lay.bufTableOff) (lay.bufs.length * H16_BUFFER_SIZE) = true ∧
    m.canRead (rodataAddr lay.bufTableOff) (lay.bufs.length * H16_BUFFER_SIZE) = true ∧
    readH16Buffers m (rodataAddr lay.bufTableOff) lay.bufs.length =
      lay.bufs.map (srvBufSpecToH16Buffer P.L) := by
  intro lay
  have hpay := P.L.step_payloads_at i hi
  have hElfLen : srv.elfBytes.length = P.L.seg0Len := by
    rw [P.L.elfBytes_eq, baBytes_length, P.L.buf_size]
  have hBufAt : ∀ j (hj : j < lay.bufs.length),
      let b := lay.bufs[j]'hj
      let off := lay.bufTableOff + 16 * j
      readH16Buffer m (rodataAddr off) = srvBufSpecToH16Buffer P.L b ∧
      m.canRead (rodataAddr off) 16 = true ∧
      off + 16 ≤ P.L.seg0Len := by
    intro j hj
    have hba := hpay.2.2.1 j hj
    let b := lay.bufs[j]'hj
    let ptrNat := if b.inRodata then SEG0_VADDR + b.offset else P.L.seg1Vaddr + b.offset
    let xs : List Nat := [ptrNat, b.size]
    have hflat : BytesAt srv.elfBytes (lay.bufTableOff + 16 * j) (xs.flatMap u64BytesLE) := by
      simpa [xs, ptrNat, bufSpecEntryBytes, b, List.append_assoc] using hba
    have h0 := srvRodata_read64 hmem (bytesAt_u64_chunk hflat (k := 0) (by simp [xs]))
    have h1 := srvRodata_read64 hmem (bytesAt_u64_chunk hflat (k := 1) (by simp [xs]))
    have h16 : (bufSpecEntryBytes P.L.seg1Vaddr b).length = 16 := by simp [bufSpecEntryBytes, u64BytesLE]
    have hBnd : lay.bufTableOff + 16 * j + 16 ≤ P.L.seg0Len := by
      have := hba.1; rw [h16, hElfLen] at this; omega
    have hRd16 : m.canRead (rodataAddr (lay.bufTableOff + 16 * j)) 16 = true := by
      have hseg := (srv_seg0_bytesAt_mem hmem hba).2.1
      rwa [h16] at hseg
    refine ⟨?_, hRd16, hBnd⟩
    unfold readH16Buffer srvBufSpecToH16Buffer
    simp only [rodataAddr_add, H16Buffer.mk.injEq]
    constructor
    · cases hb : b.inRodata <;> simpa [xs, ptrNat, hb, rodataAddr, srvBssAddr] using h0.1
    · simpa [xs, rodataAddr] using h1.1
  have hRec : ∀ (bs : List ElfBufSpec) (off : Nat),
      (∀ j (hj : j < bs.length),
        readH16Buffer m (rodataAddr (off + 16 * j)) = srvBufSpecToH16Buffer P.L (bs[j]'hj) ∧
        m.canRead (rodataAddr (off + 16 * j)) 16 = true ∧
        off + 16 * j + 16 ≤ P.L.seg0Len) →
      m.canRead (rodataAddr off) (bs.length * 16) = true ∧
      readH16Buffers m (rodataAddr off) bs.length = bs.map (srvBufSpecToH16Buffer P.L) ∧
      (bs ≠ [] → off + bs.length * 16 ≤ P.L.seg0Len) := by
    intro bs
    induction bs with
    | nil => intro _ _; exact ⟨rfl, rfl, fun h => absurd rfl h⟩
    | cons b rest ih =>
      intro off hall
      rcases hall 0 (by simp) with ⟨hb0, hrd0, hbnd0⟩
      simp only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero] at hb0 hrd0 hbnd0
      have hrest : ∀ j (hj : j < rest.length),
          readH16Buffer m (rodataAddr (off + 16 + 16 * j)) = srvBufSpecToH16Buffer P.L (rest[j]'hj) ∧
          m.canRead (rodataAddr (off + 16 + 16 * j)) 16 = true ∧
          off + 16 + 16 * j + 16 ≤ P.L.seg0Len := by
        intro j hj
        have h := hall (j + 1) (by simpa using Nat.succ_lt_succ hj)
        simpa [show off + 16 * (j + 1) = off + 16 + 16 * j by omega] using h
      rcases ih (off + 16) hrest with ⟨hrdR, hbufR, hbndR⟩
      refine ⟨?_, ?_, ?_⟩
      · have hlen : (b :: rest).length * 16 = 16 + rest.length * 16 := by simp [Nat.add_mul]; omega
        rw [hlen]
        exact canRead_append hrd0 (by rw [rodataAddr_add]; exact hrdR)
      · simp only [List.length_cons, readH16Buffers, List.map_cons, hb0, rodataAddr_add, hbufR]
      · intro _
        cases rest with
        | nil => simpa using hbnd0
        | cons _ _ => have := hbndR (by simp); simp only [List.length_cons] at this ⊢; omega
  rcases hRec lay.bufs lay.bufTableOff hBufAt with ⟨hrd, hbufs, hbnd⟩
  have h16 : H16_BUFFER_SIZE = 16 := rfl
  rw [h16]
  have hne : lay.bufs ≠ [] := by
    have hsp := (P.stage_plan i (P.steps_len ▸ hi)).1
    intro hem
    have hsm := (P.stage_plan i (P.steps_len ▸ hi)).2.2.2.2.2.2.2.2.2.2.2.2.2.2
    rw [hem] at hsm
    cases hs : (chain.stageHwx[i]'(P.L.numSlots_eq ▸ P.steps_len ▸ hi)).info.surfaces.toList with
    | nil =>
      have hlen0 : (chain.stageHwx[i]'(P.L.numSlots_eq ▸ P.steps_len ▸ hi)).info.surfaces.size = 0 := by
        simpa [Array.length_toList] using congrArg List.length hs
      omega
    | cons _ _ => rw [hs] at hsm; exact False.elim hsm
  exact ⟨srvRodata_userRangeOk P.L (hbnd hne), hrd, hbufs⟩

theorem srvRodata_readBytes_constSlice {chain buf srv} {P : CompiledServerPlan chain buf srv}
    {ctx : ServerLoadedCtx P} {m : Arm64.Memory} (hmem : ServerMemOk P ctx m)
    {off bytes : Nat} (hfit : off + bytes ≤ P.vc.part.constantsBlob.size) :
    userRangeOk (rodataAddr (P.L.constRodataOff + off)) bytes = true ∧
    m.canRead (rodataAddr (P.L.constRodataOff + off)) bytes = true ∧
    bytesToByteArray (m.readBytes (rodataAddr (P.L.constRodataOff + off)) bytes) =
      P.vc.part.constantsBlob.extract off (off + bytes) := by
  have hblob := P.L.constBlob_at
  rw [P.constantsBlob_eq] at hblob
  let sub := byteArrayToBytes (P.vc.part.constantsBlob.extract off (off + bytes))
  have hSubLen : sub.length = bytes := by
    simp only [sub, byteArrayToBytes_length, ByteArray.size_extract]; omega
  have hba : BytesAt srv.elfBytes (P.L.constRodataOff + off) sub := by
    refine ⟨by have := hblob.1; rw [baBytes_length] at this; omega, fun k hk => ?_⟩
    have hk' : k < bytes := hSubLen ▸ hk
    have h := hblob.2 (off + k) (by rw [baBytes_length]; omega)
    simp only [← Nat.add_assoc] at h
    rw [h]
    have h1 : (baBytes P.vc.part.constantsBlob)[off + k]'(by rw [baBytes_length]; omega) =
        BitVec.ofNat 8 (P.vc.part.constantsBlob[off + k]'(by omega)).toNat := by
      unfold baBytes; rw [List.getElem_map, Array.getElem_toList]; rfl
    have h2 : sub[k]'hk =
        BitVec.ofNat 8 ((P.vc.part.constantsBlob.extract off (off + bytes))[k]'(by
          rw [ByteArray.size_extract]; omega)).toNat := by
      simp only [sub, byteArrayToBytes, List.getElem_map, Array.getElem_toList]; rfl
    rw [h1, h2]; congr 1; congr 1
    exact (ByteArray.getElem_extract (i := k) (b := P.vc.part.constantsBlob) (start := off) (stop := off + bytes)
      (by rw [ByteArray.size_extract]; omega)).symm
  have hElfLen : srv.elfBytes.length = P.L.seg0Len := by
    rw [P.L.elfBytes_eq, baBytes_length, P.L.buf_size]
  rcases srv_seg0_bytesAt_mem hmem hba with ⟨hseg1, hseg2, _⟩
  rw [hSubLen] at hseg1 hseg2
  refine ⟨srvRodata_userRangeOk P.L (by have := hba.1; omega), hseg2, ?_⟩
  unfold rodataAddr; rw [hseg1]
  exact bytesToByteArray_byteArrayToBytes _

-- ============================================================================
-- 3. Leaf Ordering & `CopyOpsSeparated` for `CompiledServerPlan`
-- ============================================================================

theorem srvLeafBss_lt_stageOut {chain buf srv} (P : CompiledServerPlan chain buf srv)
    {i : Nat} (hi : i < P.L.numSlots) {leaf : StageInputLeafRef} {bssOff sz : Nat}
    (hl : LeafBssResolved P.inLayout P.vc.part.stages P.stageOutBss i leaf bssOff sz) :
    P.L.inBaseBssOff ≤ bssOff ∧ bssOff + sz ≤ (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).1 := by
  have hMono := srvStageBounds_mono P
  have hBndI := hMono.1 i hi
  cases leaf with
  | graphInput gi =>
    rcases hl with ⟨hgi, hEq⟩
    have hgi' : gi < P.vc.part.inputs.size := P.inLayout_len ▸ hgi
    have hspec := P.inLayout_spec gi hgi'
    have hSumLe : ((P.inLayout.take gi).map Prod.snd).sum + (P.inLayout[gi]'hgi).2 ≤ (P.inLayout.map Prod.snd).sum := by
      have htk : P.inLayout.take (gi + 1) = P.inLayout.take gi ++ [P.inLayout[gi]'hgi] :=
        List.take_succ_eq_append_getElem hgi
      have hsp : P.inLayout = P.inLayout.take (gi + 1) ++ P.inLayout.drop (gi + 1) := (List.take_append_drop _ _).symm
      calc ((P.inLayout.take gi).map Prod.snd).sum + (P.inLayout[gi]'hgi).2
          = ((P.inLayout.take (gi + 1)).map Prod.snd).sum := by rw [htk, List.map_append, List.sum_append]; simp
        _ ≤ ((P.inLayout.take (gi + 1)).map Prod.snd).sum + ((P.inLayout.drop (gi + 1)).map Prod.snd).sum := Nat.le_add_right _ _
        _ = (P.inLayout.map Prod.snd).sum := by conv => rhs; rw [hsp]; rw [List.map_append, List.sum_append]
    have hTot := P.totalInputBytes_eq
    have h1 : bssOff = (P.inLayout[gi]'hgi).1 := congrArg Prod.fst hEq.symm
    have h2 : sz = (P.inLayout[gi]'hgi).2 := congrArg Prod.snd hEq.symm
    omega
  | stageOutput srcStage srcOut =>
    rcases hl with ⟨hSrcLt, _, hb, _, _, _, _, hFit, hOffEq, hSzEq⟩
    have hSrcBnd := hMono.1 srcStage (P.stageOutBss_len ▸ hb)
    have hOrd := hMono.2 srcStage i (P.stageOutBss_len ▸ hb) hi hSrcLt
    simp only [List.get_eq_getElem] at hFit hOffEq
    omega

theorem srvInLayout_bounds_bss {chain buf srv} (P : CompiledServerPlan chain buf srv)
    {gi : Nat} (hgi : gi < P.vc.part.inputs.size) :
    let p := P.inLayout[gi]'(P.inLayout_len ▸ hgi)
    P.L.inBaseBssOff ≤ p.1 ∧ p.1 + p.2 ≤ (P.stageOutBss[0]'(P.stageOutBss_len ▸ P.L.numSlots_pos)).1 ∧
    p.1 + p.2 ≤ P.afterStagesBss := by
  have hl := srvLeafBss_lt_stageOut P P.L.numSlots_pos (leaf := .graphInput gi) ⟨P.inLayout_len ▸ hgi, rfl⟩
  have hB0 := (srvStageBounds_mono P).1 0 P.L.numSlots_pos
  simp only [List.get_eq_getElem] at hl hB0
  exact ⟨hl.1, hl.2, by omega⟩

theorem srvPackedSlots_copies_props {chain buf srv} (P : CompiledServerPlan chain buf srv)
    {i : Nat} (hi : i < P.L.numSlots) {packOff physBytes prevEnd : Nat}
    (hpackLo : (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).1 + (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).2 ≤ packOff)
    (hpackHi : packOff + physBytes ≤ P.L.seg1MemSz) :
    ∀ {slots : List StageInputSlot} {cps : List ElfCopyOp},
      PackedSlotsMatched P.inLayout P.vc.part.stages P.stageOutBss i packOff physBytes prevEnd slots cps →
      CopyOpsSeparated P.L.seg1MemSz
        ((P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).1 + (P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)).2) cps ∧
      (∀ cp ∈ cps, packOff + prevEnd ≤ cp.dstBssOff ∧ cp.dstBssOff + cp.byteLen ≤ packOff + physBytes ∧
        P.L.inBaseBssOff ≤ cp.srcBssOff)
  | [], [], _ => ⟨trivial, fun _ h => by cases h⟩
  | sl :: rest, cp :: restCps, h => by
    rcases h with ⟨_, _, hMod8, hPrev, hFit, hLeaf, hDstEq, hLenEq, hRec⟩
    rcases srvPackedSlots_copies_props P hi hpackLo hpackHi hRec with ⟨hSepR, hBndR⟩
    have hLeafBnd := srvLeafBss_lt_stageOut P hi hLeaf
    refine ⟨⟨hLenEq ▸ hMod8, by omega, by omega, by omega, fun cp' hcp' => ?_, hSepR⟩, fun c hc => ?_⟩
    · have := hBndR cp' hcp'; omega
    · rcases List.mem_cons.mp hc with rfl | hIn
      · omega
      · have := hBndR c hIn; omega
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

theorem srvStageSurfs_copies_props {chain buf srv} (P : CompiledServerPlan chain buf srv)
    {i : Nat} (hi : i < P.L.numSlots) {outOff outSpan endOff : Nat}
    (hOutEq : P.stageOutBss[i]'(P.stageOutBss_len ▸ hi) = (outOff, outSpan))
    (hEndLe : endOff ≤ P.L.seg1MemSz) :
    ∀ {surfs : List ValidatedSurface} {inIdx outCount curBss : Nat}
      {bufs : List ElfBufSpec} {copies : List ElfCopyOp},
      outOff + outSpan ≤ curBss →
      StageSurfsMatched P.L.constRodataOff P.vc.part.constantsBlob.size P.inLayout
        P.vc.part.stages P.stageOutBss i outOff outSpan
        (P.vc.part.stages[i]'(P.stages_size ▸ hi)).inputRefs
        surfs inIdx outCount curBss endOff bufs copies →
      CopyOpsSeparated P.L.seg1MemSz (outOff + outSpan) copies ∧
      (∀ cp ∈ copies, curBss ≤ cp.dstBssOff ∧ cp.dstBssOff + cp.byteLen ≤ endOff ∧
        P.L.inBaseBssOff ≤ cp.srcBssOff)
  | [], _, _, _, [], [], _, _ => ⟨trivial, fun _ h => by cases h⟩
  | sf :: rest, inIdx, outCount, curBss, buf :: restBufs, copies, hCurGe, h => by
    rcases h with ⟨_, _, hdir⟩
    cases hd : sf.direction with
    | output =>
      rw [hd] at hdir; rcases hdir with ⟨_, _, _, hrec⟩
      exact srvStageSurfs_copies_props P hi hOutEq hEndLe hCurGe hrec
    | input =>
      rw [hd] at hdir; rcases hdir with ⟨hIn, hrf⟩
      cases hget : (P.vc.part.stages[i]'(P.stages_size ▸ hi)).inputRefs[inIdx]'hIn with
      | graphInput gi =>
        rw [hget] at hrf; rcases hrf with ⟨_, _, _, hrec⟩
        exact srvStageSurfs_copies_props P hi hOutEq hEndLe hCurGe hrec
      | stageOutput ss so =>
        rw [hget] at hrf; rcases hrf with ⟨_, _, _, hrec⟩
        exact srvStageSurfs_copies_props P hi hOutEq hEndLe hCurGe hrec
      | staticConst off bytes =>
        rw [hget] at hrf; rcases hrf with ⟨_, _, _, _, hrec⟩
        exact srvStageSurfs_copies_props P hi hOutEq hEndLe hCurGe hrec
      | packed physBytes slots =>
        rw [hget] at hrf; rcases hrf with ⟨_, _, _, sc, rc, hcpEq, hpk, hrec⟩
        have hAlGe : curBss ≤ alignUp curBss 64 := alignUp_ge curBss 64
        have hEndGe : alignUp curBss 64 + physBytes ≤ endOff := stageSurfs_curBss_le_end hrec
        rcases srvPackedSlots_copies_props P hi (by rw [hOutEq]; omega) (by omega) hpk with ⟨hSepSc, hBndSc⟩
        rw [hOutEq] at hSepSc
        rcases srvStageSurfs_copies_props P hi hOutEq hEndLe (by omega) hrec with ⟨hSepRc, hBndRc⟩
        rw [hcpEq]
        refine ⟨copyOpsSeparated_append hSepRc (copyOpsSeparated_reverse hSepSc) (fun x hx y hy => ?_), fun c hc => ?_⟩
        · have hxB := hBndRc x hx; have hyB := hBndSc y (List.mem_reverse.mp hy); omega
        · rcases List.mem_append.mp hc with h1 | h2
          · have := hBndRc c h1; omega
          · have := hBndSc c (List.mem_reverse.mp h2); omega
  | [], _, _, _, _ :: _, _, _, h | [], _, _, _, [], _ :: _, _, h | _ :: _, _, _, _, [], _, _, h => False.elim h

theorem srvStage_copies_separated {chain buf srv} (P : CompiledServerPlan chain buf srv)
    {i : Nat} (hi : i < P.L.numSlots) :
    let (outOff, outSpan) := P.stageOutBss[i]'(P.stageOutBss_len ▸ hi)
    let endOff := P.stageEndBss[i]'(P.stageEndBss_len ▸ hi)
    let lay := P.L.steps[i]'(P.steps_len ▸ hi)
    CopyOpsSeparated P.L.seg1MemSz (outOff + outSpan) lay.copies ∧
    (∀ cp ∈ lay.copies, outOff + outSpan ≤ cp.dstBssOff ∧ cp.dstBssOff + cp.byteLen ≤ endOff ∧
      P.L.inBaseBssOff ≤ cp.srcBssOff) := by
  have hB := srvBss_bounds P
  have hBnd := (srvStageBounds_mono P).1 i hi
  have hMatch := (P.stage_plan i hi).2.2.2.2.2.2.2.2.2.2.2.2.2.2
  exact srvStageSurfs_copies_props P hi rfl (by omega) (Nat.le_refl _) hMatch

theorem srvGather_copies_separated {chain buf srv} (P : CompiledServerPlan chain buf srv)
    {dstBase acc tot : Nat} {outs : List ChainOutputRef} {cps : List ElfCopyOp}
    (hBaseGe : P.afterStagesBss ≤ dstBase)
    (hTotLe : dstBase + tot ≤ P.L.seg1MemSz)
    (hm : GatherOutputsMatched P.vc.part.stages P.stageOutBss dstBase acc outs cps tot) :
    CopyOpsSeparated P.L.seg1MemSz P.afterStagesBss cps ∧
    (∀ cp ∈ cps, dstBase + acc ≤ cp.dstBssOff ∧ cp.dstBssOff + cp.byteLen ≤ dstBase + tot) := by
  induction outs generalizing acc cps with
  | nil =>
    cases cps with
    | nil => exact ⟨trivial, fun _ h => by cases h⟩
    | cons _ _ => exact False.elim hm
  | cons o rest ih =>
    cases cps with
    | nil => exact False.elim hm
    | cons cp restCps =>
      rcases hm with ⟨hs, hb, ho, _, hSzPos, hSzMod, hFit, hCpEq, hRec⟩
      have hRecTot := gatherOutputs_acc_le hRec
      rcases ih hRec with ⟨hSepR, hBndR⟩
      have hStageB := (srvStageBounds_mono P).1 o.stageIdx (P.stageOutBss_len ▸ hb)
      simp only [List.get_eq_getElem] at hFit hCpEq
      subst hCpEq
      refine ⟨⟨by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, by dsimp only; omega, fun cp' hcp' => ?_, hSepR⟩, fun c hc => ?_⟩
      · have := hBndR cp' hcp'; dsimp only; omega
      · rcases List.mem_cons.mp hc with rfl | hIn
        · dsimp only; omega
        · have := hBndR c hIn; omega


theorem bytesToByteArray_baBytes (ba : ByteArray) :
    bytesToByteArray (baBytes ba) = ba := by
  cases ba with | mk data =>
  unfold bytesToByteArray baBytes
  congr 1
  simp only [List.map_map]
  have hfn : ((fun b : BitVec 8 => b.toNat.toUInt8) ∘ (fun b : UInt8 => BitVec.ofNat 8 b.toNat)) = id := by
    funext u
    simp only [Function.comp_apply, id_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt u.toNat_lt]
    exact UInt8.ofNat_toNat
  rw [hfn, List.map_id, Array.toArray_toList]

end Vane.Proofs.Elf.ServerRodata
