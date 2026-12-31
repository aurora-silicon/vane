module

public import Vane.Proofs.Elf.Core.StepRules
public import Vane.Proofs.Elf.Core.LeafMem
import Vane.Proofs.Elf.Core.SyscallComb
import Vane.Proofs.Elf.Core.StepComb
import Vane.Proofs.Elf.Core.SyscallRules

public section

/-!
# Shared ELF Startup Phase 0, `.rodata` Section Readout, & Load-Loop Combinators
(`Vane.Proofs.Elf.Core.LoadLoopComb`)

Server-agnostic proofs shared across `Vane.Proofs.Elf.Server.LoadLoop`,
`Vane.Proofs.Elf.Spatial.Load`, `Vane.Proofs.Elf.Llm.StartupShutdownLoadLoop`,
`Vane.Proofs.Elf.Server.Syscalls`, and `Vane.Proofs.Elf.Core.StartupComb`:
1. Shared load-loop OS/device/memory helpers (`bv64_ofNat_ne`, `aneFds_after_open`,
   `aneSlots_after_load`, `slotFdsMem_after_load`) and private `.rodata` section/slot readout.
2. Core single-syscall symbolic step rules (`step_openat_ok`, `step_openat_fault`,
   `step_ioctl_load_ext`).
3. Phase 0 config-load combinator (`OnnxPhase0InitFetches`, `onnxPhase0Init_core`) for
   `ServerCommonAsm.onnxPhase0InitAsm`.
4. `ServerCommonAsm.serverOpenAneFdAsm` combinators (`ServerOpenAneFdFetches`,
   `serverOpenAneFd_done_core`, `serverOpenAneFd_ok_core`, `serverOpenAneFd_fault_core`)
   shared across all 3 servers.
5. `ServerCommonAsm.serverIoctlH16LoadExtAsm` (`ServerIoctlH16LoadExtFetches`,
   `serverIoctlH16LoadExt_and_loop_core`) and full ONNX load-iteration combinator
   (`OnnxPopulateLoadArgsFetches`, `onnxLoadSlot_core`).
-/

namespace Vane.Proofs.Elf.Core.LoadLoopComb

open AsmCore AsmCore.Process Arm64 Vane.Hwx Vane.Verify Vane.VerifiedHwx Vane.Sections
open Vane.Spec Vane.Spec.Drivers.AneH17 Vane.Spec.VaneMachine Vane.Elf
open Vane.Proofs.Elf.Layout Vane.Proofs.Elf.Plan Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.SyscallRules Vane.Proofs.Elf.Core.StepComb
open Vane.Proofs.Elf.Core.LeafMem Vane.Proofs.Elf.Core.SyscallComb

-- ============================================================================
-- 1. `.rodata` Section/Slot Readout & Load-Loop OS/Device/Memory Helpers
-- ============================================================================

private theorem readBytes_byte_eq {m : Arm64.Memory} {base : BitVec 64} {n : Nat} {bs : List (BitVec 8)}
    (hr : m.readBytes base n = bs) (k : Nat) (hk : k < n) :
    m.read8 (base + BitVec.ofNat 64 k) = bs[k]'(by rw [← hr, readBytes_len]; exact hk) := by
  have hg := congrArg (fun l => l[k]?) hr
  rw [List.getElem?_eq_getElem (by rw [readBytes_len]; exact hk),
      List.getElem?_eq_getElem (by rw [← hr, readBytes_len]; exact hk), Option.some.injEq,
      readBytes_getElem m base n k hk] at hg
  exact hg

private theorem getLsbD_byte_of_nat (v k i : Nat) (hi : i < 8) :
    (BitVec.ofNat 8 ((v >>> (8 * k)) &&& 0xff)).getLsbD i = v.testBit (8 * k + i) := by
  have hff : (0xff : Nat).testBit i = true := by match i with | 0|1|2|3|4|5|6|7 => rfl | _ + 8 => omega
  rw [BitVec.getLsbD_ofNat, Nat.testBit_and, Nat.testBit_shiftRight, hff, Bool.and_true]; simp [hi]

private theorem read32_of_u32NatBytesLE {m : Arm64.Memory} {base : BitVec 64} {n : Nat}
    (hr : m.readBytes base 4 = u32NatBytesLE n) : m.read32 base = BitVec.ofNat 32 n := by
  unfold Mem.read32
  rw [readBytes_byte_eq hr 0 (by omega), readBytes_byte_eq hr 1 (by omega),
      readBytes_byte_eq hr 2 (by omega), readBytes_byte_eq hr 3 (by omega)]
  unfold u32NatBytesLE; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_append]
  have hb : ∀ k, i < 8 * (k + 1) → 8 * k ≤ i →
      (BitVec.ofNat 8 ((n >>> (8 * k)) &&& 0xff)).getLsbD (i - 8 * k) = (BitVec.ofNat 32 n).getLsbD i :=
    fun k _ _ => by rw [getLsbD_byte_of_nat n k (i - 8 * k) (by omega), show 8 * k + (i - 8 * k) = i by omega, BitVec.getLsbD_ofNat]; simp [hi]
  split; · exact hb 0 (by omega) (by omega)
  split; · exact hb 1 (by omega) (by omega)
  split; · simpa [Nat.sub_sub] using hb 2 (by omega) (by omega)
  simpa [Nat.sub_sub] using hb 3 (by omega) (by omega)

private theorem read64_of_u64BytesLE {m : Arm64.Memory} {base : BitVec 64} {n : Nat}
    (hr : m.readBytes base 8 = u64BytesLE n) : m.read64 base = BitVec.ofNat 64 n := by
  unfold Mem.read64
  rw [readBytes_byte_eq hr 0 (by omega), readBytes_byte_eq hr 1 (by omega),
      readBytes_byte_eq hr 2 (by omega), readBytes_byte_eq hr 3 (by omega),
      readBytes_byte_eq hr 4 (by omega), readBytes_byte_eq hr 5 (by omega),
      readBytes_byte_eq hr 6 (by omega), readBytes_byte_eq hr 7 (by omega)]
  unfold u64BytesLE; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_append]
  have hb : ∀ k, i < 8 * (k + 1) → 8 * k ≤ i →
      (BitVec.ofNat 8 ((n >>> (8 * k)) &&& 0xff)).getLsbD (i - 8 * k) = (BitVec.ofNat 64 n).getLsbD i :=
    fun k _ _ => by rw [getLsbD_byte_of_nat n k (i - 8 * k) (by omega), show 8 * k + (i - 8 * k) = i by omega, BitVec.getLsbD_ofNat]; simp [hi]
  split; · exact hb 0 (by omega) (by omega)
  split; · exact hb 1 (by omega) (by omega)
  split; · simpa [Nat.sub_sub] using hb 2 (by omega) (by omega)
  split; · simpa [Nat.sub_sub] using hb 3 (by omega) (by omega)
  split; · simpa [Nat.sub_sub] using hb 4 (by omega) (by omega)
  split; · simpa [Nat.sub_sub] using hb 5 (by omega) (by omega)
  split; · simpa [Nat.sub_sub] using hb 6 (by omega) (by omega)
  simpa [Nat.sub_sub] using hb 7 (by omega) (by omega)

private theorem readH16Section_of_bytesAt {elfBytes : List (BitVec 8)} {m : Arm64.Memory}
    (hSeg0 : ∀ off bs, BytesAt elfBytes off bs →
      m.readBytes (rodataAddr off) bs.length = bs ∧ m.canRead (rodataAddr off) bs.length = true)
    {off kind sz ptr : Nat} (h : BytesAt elfBytes off (h16SectionBytes kind sz ptr)) :
    readH16Section m (rodataAddr off) =
      { kind := BitVec.ofNat 32 kind, size := BitVec.ofNat 32 sz, dataPtr := BitVec.ofNat 64 ptr } := by
  have h0 : BytesAt elfBytes off (u32NatBytesLE kind) := by
    have hs : BytesAt (h16SectionBytes kind sz ptr) 0 (u32NatBytesLE kind) := by
      unfold h16SectionBytes; simp only [List.append_assoc]; exact (show BytesAt (u32NatBytesLE kind) 0 (u32NatBytesLE kind) from ⟨by simp, fun _ _ => by simp⟩).append_left
    simpa using h.trans hs
  have h4 : BytesAt elfBytes (off + 4) (u32NatBytesLE sz) := h.trans (by
    unfold h16SectionBytes; simpa [u32NatBytesLE, List.append_assoc] using (BytesAt.self_right (u32NatBytesLE kind) (u32NatBytesLE sz)).append_left (b := u64BytesLE ptr))
  have h8 : BytesAt elfBytes (off + 8) (u64BytesLE ptr) := h.trans (by
    unfold h16SectionBytes; simpa [u32NatBytesLE, List.append_assoc] using BytesAt.self_right (u32NatBytesLE kind ++ u32NatBytesLE sz) (u64BytesLE ptr))
  unfold readH16Section rodataAddr at *
  simp only [bv64_add_ofNat, Nat.add_assoc, read32_of_u32NatBytesLE (hSeg0 _ _ h0).1,
    read32_of_u32NatBytesLE (hSeg0 _ _ h4).1, read64_of_u64BytesLE (hSeg0 _ _ h8).1]

private theorem readSlotTableEntry_of_bytesAt {elfBytes : List (BitVec 8)} {m : Arm64.Memory}
    (hSeg0 : ∀ off bs, BytesAt elfBytes off bs →
      m.readBytes (rodataAddr off) bs.length = bs ∧ m.canRead (rodataAddr off) bs.length = true)
    {off : Nat} {lay : ElfSlotLayout} (hAt : BytesAt elfBytes off (slotTableEntryBytes lay)) :
    (m.read64 (rodataAddr off) = rodataAddr lay.hwxOff ∧ m.canRead (rodataAddr off) 8 = true) ∧
    (m.read64 (rodataAddr (off + 8)) = BitVec.ofNat 64 lay.hwxSize ∧ m.canRead (rodataAddr (off + 8)) 8 = true) ∧
    (m.read64 (rodataAddr (off + 16)) = rodataAddr lay.secTableOff ∧ m.canRead (rodataAddr (off + 16)) 8 = true) := by
  have hVals : slotTableEntryBytes lay =
      [SEG0_VADDR + lay.hwxOff, lay.hwxSize, SEG0_VADDR + lay.secTableOff, 0].flatMap u64BytesLE := by
    simp only [slotTableEntryBytes, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
  rw [hVals] at hAt
  have h0 := hSeg0 _ _ (by simpa using hAt.trans (flatMap_fixed_BytesAt _ u64BytesLE 8 (fun _ _ => rfl) 0 (by simp)))
  have h1 := hSeg0 _ _ (by simpa using hAt.trans (flatMap_fixed_BytesAt _ u64BytesLE 8 (fun _ _ => rfl) 1 (by simp)))
  have h2 := hSeg0 _ _ (by simpa using hAt.trans (flatMap_fixed_BytesAt _ u64BytesLE 8 (fun _ _ => rfl) 2 (by simp)))
  exact ⟨⟨by simpa [rodataAddr] using read64_of_u64BytesLE h0.1, h0.2⟩, ⟨read64_of_u64BytesLE h1.1, h1.2⟩,
         ⟨by simpa [rodataAddr] using read64_of_u64BytesLE h2.1, h2.2⟩⟩

private theorem bytesToByteArray_baBytes_local (ba : ByteArray) :
    bytesToByteArray (baBytes ba) = ba := by
  cases ba with | mk data =>
  unfold bytesToByteArray baBytes; congr 1; simp only [List.map_map]
  have hfn : ((fun b : BitVec 8 => b.toNat.toUInt8) ∘ (fun b : UInt8 => BitVec.ofNat 8 b.toNat)) = id := by
    funext u; simp only [Function.comp_apply, id_eq, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt u.toNat_lt]; exact UInt8.ofNat_toNat
  rw [hfn, List.map_id, Array.toArray_toList]

private theorem readLoadSections_of_4sec {elfBytes : List (BitVec 8)} {m : Arm64.Memory}
    (hSeg0 : ∀ off bs, BytesAt elfBytes off bs →
      m.readBytes (rodataAddr off) bs.length = bs ∧ m.canRead (rodataAddr off) bs.length = true)
    (hRng : ∀ off len, off + len ≤ elfBytes.length → userRangeOk (rodataAddr off) len = true)
    {lay : ElfSlotLayout} {secs : LoadSections}
    (hGenSz : lay.genSize = secs.generic.size) (hOpSz : lay.opSize = secs.operation.size)
    (hProcSz : lay.procSize = secs.procedure.size) (hTpropSz : lay.tpropSize = secs.textProperties.size)
    (hGenV : SectionBytesValid secs.generic) (hOpV : SectionBytesValid secs.operation)
    (hProcV : SectionBytesValid secs.procedure) (hTpropV : SectionBytesValid secs.textProperties)
    (hMax32 : ∀ ba, SectionBytesValid ba → ba.size < 2 ^ 32)
    (hGenAt : BytesAt elfBytes lay.genOff (baBytes secs.generic))
    (hOpAt : BytesAt elfBytes lay.opOff (baBytes secs.operation))
    (hProcAt : BytesAt elfBytes lay.procOff (baBytes secs.procedure))
    (hTpropAt : BytesAt elfBytes lay.tpropOff (baBytes secs.textProperties))
    (hSecAt : BytesAt elfBytes lay.secTableOff
      (h16SectionBytes 1 lay.genSize (SEG0_VADDR + lay.genOff) ++
       h16SectionBytes 2 lay.opSize (SEG0_VADDR + lay.opOff) ++
       h16SectionBytes 3 lay.procSize (SEG0_VADDR + lay.procOff) ++
       h16SectionBytes 4 lay.tpropSize (SEG0_VADDR + lay.tpropOff))) :
    userRangeOk (rodataAddr lay.secTableOff) (4 * H16_SECTION_SIZE) = true ∧
    m.canRead (rodataAddr lay.secTableOff) (4 * H16_SECTION_SIZE) = true ∧
    readLoadSections m (readH16Sections m (rodataAddr lay.secTableOff) 4) = .ok secs := by
  let secEntries : List (Nat × Nat × Nat) :=
    [(1, lay.genSize, SEG0_VADDR + lay.genOff), (2, lay.opSize, SEG0_VADDR + lay.opOff),
     (3, lay.procSize, SEG0_VADDR + lay.procOff), (4, lay.tpropSize, SEG0_VADDR + lay.tpropOff)]
  have hSecAtF : BytesAt elfBytes lay.secTableOff (secEntries.flatMap (fun t => h16SectionBytes t.1 t.2.1 t.2.2)) := by
    simpa [secEntries, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] using hSecAt
  have hSecLen : (secEntries.flatMap (fun t => h16SectionBytes t.1 t.2.1 t.2.2)).length = 64 := rfl
  have hS := fun i (hi : i < 4) => hSecAtF.trans (flatMap_fixed_BytesAt secEntries (fun t => h16SectionBytes t.1 t.2.1 t.2.2) 16 (fun _ _ => rfl) i (by simp [secEntries]; omega))
  have hList : readH16Sections m (rodataAddr lay.secTableOff) 4 =
      [ { kind := 1#32, size := BitVec.ofNat 32 lay.genSize, dataPtr := rodataAddr lay.genOff },
        { kind := 2#32, size := BitVec.ofNat 32 lay.opSize, dataPtr := rodataAddr lay.opOff },
        { kind := 3#32, size := BitVec.ofNat 32 lay.procSize, dataPtr := rodataAddr lay.procOff },
        { kind := 4#32, size := BitVec.ofNat 32 lay.tpropSize, dataPtr := rodataAddr lay.tpropOff } ] := by
    simp only [readH16Sections, rodataAddr_add]
    rw [readH16Section_of_bytesAt hSeg0 (by simpa [secEntries] using hS 0 (by omega)),
        readH16Section_of_bytesAt hSeg0 (by simpa [secEntries] using hS 1 (by omega)),
        readH16Section_of_bytesAt hSeg0 (by simpa [secEntries] using hS 2 (by omega)),
        readH16Section_of_bytesAt hSeg0 (by simpa [secEntries] using hS 3 (by omega))]; rfl
  have hFind : ∀ (ba : ByteArray) (secOff secSz : Nat) (kind : BitVec 32),
      secSz = ba.size → SectionBytesValid ba → BytesAt elfBytes secOff (baBytes ba) →
      ∀ (l : List H16Section),
        l.find? (fun s => s.kind == kind) = some { kind := kind, size := BitVec.ofNat 32 secSz, dataPtr := rodataAddr secOff } →
        findSectionByKind m l kind = .ok ba := fun ba secOff secSz kind hsz hv hat l hf => by
    obtain ⟨hrd, hcr⟩ := hSeg0 secOff (baBytes ba) hat; rw [baBytes_length] at hrd hcr
    exact findSectionByKind_of_readBytes hsz hv (hMax32 ba hv)
      (hRng secOff ba.size (by have := hat.1; rw [baBytes_length] at this; omega)) hcr (by rw [hrd, bytesToByteArray_baBytes_local]) hf
  refine ⟨hRng lay.secTableOff (4 * H16_SECTION_SIZE) (by have := hSecAtF.1; rw [hSecLen] at this; unfold H16_SECTION_SIZE; omega),
    by have hrb := (hSeg0 _ _ hSecAtF).2; rw [hSecLen] at hrb; exact hrb, ?_⟩
  unfold readLoadSections; rw [hList]
  rw [hFind secs.generic lay.genOff lay.genSize SECTION_GENERIC hGenSz hGenV hGenAt _ rfl,
      hFind secs.operation lay.opOff lay.opSize SECTION_OPERATION hOpSz hOpV hOpAt _ rfl,
      hFind secs.procedure lay.procOff lay.procSize SECTION_PROCEDURE hProcSz hProcV hProcAt _ rfl,
      hFind secs.textProperties lay.tpropOff lay.tpropSize SECTION_TEXT_PROPERTIES hTpropSz hTpropV hTpropAt _ rfl]

/-- Distinct `Nat` values below `2 ^ 64` yield distinct 64-bit `BitVec`s. -/
theorem bv64_ofNat_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hne : a ≠ b) :
    BitVec.ofNat 64 a ≠ BitVec.ofNat 64 b := fun heq => by
  have h := congrArg BitVec.toNat heq; rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h; omega

/-- Shared OS fd-table preservation after `openat` allocates `fdBase + k`. -/
theorem aneFds_after_open {os : AsmCore.LinuxOsState} {entry : AsmCore.FdEntry}
    {fdBase k : Nat} (hBound : fdBase + k < AsmCore.FsState.maxOpenFds) (hKind : entry.kind = .custom ANE_FD_TAG)
    (hane : ∀ j < k, isAneFd os (BitVec.ofNat 64 (fdBase + j)) = true)
    (hfree : ∀ n, fdBase + k ≤ n → n < AsmCore.FsState.maxOpenFds → os.fs.fds (BitVec.ofNat 64 n) = none) :
    let os' := os.setFs (os.fs.setFd (BitVec.ofNat 64 (fdBase + k)) (some entry))
    (∀ d < fdBase, os'.fs.fds (BitVec.ofNat 64 d) = os.fs.fds (BitVec.ofNat 64 d)) ∧
    (∀ j < k + 1, isAneFd os' (BitVec.ofNat 64 (fdBase + j)) = true) ∧
    (∀ n, fdBase + (k + 1) ≤ n → n < AsmCore.FsState.maxOpenFds → os'.fs.fds (BitVec.ofNat 64 n) = none) := by
  have hM : AsmCore.FsState.maxOpenFds = 1024 := rfl
  refine ⟨fun d hd => by simp only [LinuxOsState.setFs, setFd_fds_eq, beq_false_of_ne (bv64_ofNat_ne (a := d) (b := fdBase + k) (by omega) (by omega) (by omega)), Bool.false_eq_true, ↓reduceIte],
    fun j hj => ?_, fun n h1 h2 => by
      simp only [LinuxOsState.setFs, setFd_fds_eq, beq_false_of_ne (bv64_ofNat_ne (a := n) (b := fdBase + k) (by omega) (by omega) (by omega)), Bool.false_eq_true, ↓reduceIte]
      exact hfree n (by omega) h2⟩
  unfold isAneFd; simp only [LinuxOsState.setFs, setFd_fds_eq]
  by_cases hje : j = k
  · subst hje; simp [hKind]; decide
  · simp only [beq_false_of_ne (bv64_ofNat_ne (a := fdBase + j) (b := fdBase + k) (by omega) (by omega) (by omega)), Bool.false_eq_true, ↓reduceIte]; exact hane j (by omega)

/-- Shared ANE device-slot table preservation after `openat` + `IOCTL_ANE_H16_LOAD_EXT` on `fdBase + k`. -/
theorem aneSlots_after_load {ane : AneDeviceState} {fdBase k : Nat} {prog : AneLoadedProg}
    (hBound : fdBase + k < 2 ^ 64)
    (hout : ∀ fd, (∀ j < k, fd ≠ BitVec.ofNat 64 (fdBase + j)) → ane.slots fd = none) :
    let ane' := (ane.setSlot (BitVec.ofNat 64 (fdBase + k)) (some none)).withLoadedProg (BitVec.ofNat 64 (fdBase + k)) prog
    ane'.slots (BitVec.ofNat 64 (fdBase + k)) = some (some prog) ∧
    (∀ j < k, ane'.slots (BitVec.ofNat 64 (fdBase + j)) = ane.slots (BitVec.ofNat 64 (fdBase + j))) ∧
    (∀ fd, (∀ j < k + 1, fd ≠ BitVec.ofNat 64 (fdBase + j)) → ane'.slots fd = none) := by
  refine ⟨by simp [AneDeviceState.withLoadedProg, AneDeviceState.setSlot],
    fun j hj => by simp [AneDeviceState.withLoadedProg, AneDeviceState.setSlot, bv64_ofNat_ne (a := fdBase + j) (b := fdBase + k) (by omega) (by omega) (by omega)],
    fun fd hf => by simp only [AneDeviceState.withLoadedProg, AneDeviceState.setSlot, beq_false_of_ne (hf k (by omega)), Bool.false_eq_true, ↓reduceIte]; exact hout fd fun j hj => hf j (by omega)⟩

/-- Shared `slotFds[0..k]` memory readback after writing `fdBase + k` at `slotFds[k]` and
    preserving `slotFds[0..k]` through subsequent load-args writes. -/
theorem slotFdsMem_after_load {m mEnd : Arm64.Memory} {slotFdsBase : BitVec 64} {fdBase k : Nat}
    (hBound : 8 * (k + 1) < 2 ^ 64)
    (hPrev : ∀ j < k, m.read64 (slotFdsBase + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (fdBase + j))
    (hPres : ∀ j < k + 1, ∀ b < 8,
      mEnd.read8 (slotFdsBase + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 b) =
      (m.write64 (slotFdsBase + BitVec.ofNat 64 (8 * k)) (BitVec.ofNat 64 (fdBase + k))).read8
        (slotFdsBase + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 b)) :
    ∀ j < k + 1, mEnd.read64 (slotFdsBase + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (fdBase + j) := fun j hj => by
  rw [read64_eq_of_read8 (fun b hb => hPres j hj b hb)]
  by_cases hjk : j = k
  · subst hjk; exact read64_write64_self _ _ _
  · rw [read64_eq_of_read8 (fun b hb => read8_write64_ne _ _ fun b' hb' heq => by
      have h2 := congrArg (fun x => x - slotFdsBase) heq; simp only [BitVec.add_assoc, bv64_add_ofNat] at h2
      exact absurd (by simpa [BitVec.add_comm] using h2 : BitVec.ofNat 64 (8 * j + b) = BitVec.ofNat 64 (8 * k + b'))
        (bv64_ofNat_ne (by omega) (by omega) (by omega)))]
    exact hPrev j (by omega)

-- ============================================================================
-- 2. Core Single-Syscall Symbolic Step Rules (`openat`, `ioctl H16_LOAD_EXT`)
-- ============================================================================

private theorem applySyscall_eq_ret {cpu : Arm64.State} {idx : Nat} (hpc : cpu.pc = pcAt idx)
    (m : Arm64.Memory) (os : AsmCore.LinuxOsState) (ret : BitVec 64) (sve' : SveState) :
    ({ applySyscallResult cpu (AsmCore.SyscallResult.retVal m os ret) with sve := sve' } : Arm64.State) =
      syscallRetState cpu m os ret sve' (pcAt (idx + 1)) := by
  cases cpu; dsimp only at hpc; simp only [AsmCore.SyscallResult.retVal, syscallRetState, hpc, pcAt_add4, ↓reduceIte]

/-- `openat(dfd, "/dev/accel/accel0", flags, mode)` on a healthy device (`deviceFault = none`). -/
theorem step_openat_ok {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {idx : Nat} {fd : BitVec 64}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_OPENAT)
    (hpath : readCString s.cpu.mem (s.cpu.readReg64 Reg.x1) = .ok ANE_DEV_PATH)
    (hfault : s.dev.ane.deviceFault = none)
    (hflags_ok : (((s.cpu.readReg64 Reg.x2).truncate 32 &&& ~~~(3#32 ||| AsmCore.O_CLOEXEC_W32)) != 0#32 ||
                  ((s.cpu.readReg64 Reg.x2).truncate 32 &&& 3#32) != O_RDWR_W32) = false)
    (hstdio : s.cpu.os.fs.hasClosedFreeStdioSlot = false) (halloc : s.cpu.os.fs.allocFd = some fd)
    (hnext : ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      let entry : AsmCore.FdEntry := {
        path := ANE_DEV_PATH, accMode := .rdwr, append := false,
        cloexec := ((s.cpu.readReg64 Reg.x2).truncate 32 &&& AsmCore.O_CLOEXEC_W32) != 0#32, offset := 0, kind := .custom ANE_FD_TAG }
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu s.cpu.mem (s.cpu.os.setFs (s.cpu.os.fs.setFd fd (some entry))) fd sve' (pcAt (idx + 1)),
         s.dev.setAne (s.dev.ane.setSlot fd (some none))⟩ (tr ++ [.ane (.aneOpen fd)])) :
    VaneServerStepReachesTrace target done s tr := by
  let entry : AsmCore.FdEntry := {
    path := ANE_DEV_PATH, accMode := .rdwr, append := false,
    cloexec := ((s.cpu.readReg64 Reg.x2).truncate 32 &&& AsmCore.O_CLOEXEC_W32) != 0#32, offset := 0, kind := .custom ANE_FD_TAG }
  let cpu' := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem (s.cpu.os.setFs (s.cpu.os.fs.setFd fd (some entry))) fd)
  let dev' := s.dev.setAne (s.dev.ane.setSlot fd (some none))
  have hrel : ∀ sRaw effs, vaneServerSvcRel target s sRaw effs ↔ sRaw = { cpu := cpu', dev := dev' } ∧ effs = [.ane (.aneOpen fd)] := by
    intro sRaw effs; unfold vaneServerSvcRel execOpenatAneServer; simp [hnr, hpath, hfault, hflags_ok, hstdio, halloc, entry, dev', cpu']
  apply reaches_svc hrun hfetch ⟨_, _, (hrel _ _).mpr ⟨rfl, rfl⟩⟩
  intro sRaw sve' effs hr hvl; rcases (hrel sRaw effs).mp hr with ⟨rfl, rfl⟩
  rw [wrapSvcState_eq_ret (fun _ _ => rfl), applySyscall_eq_ret hpc]; exact hnext sve' hvl

/-- `openat(dfd, "/dev/accel/accel0", flags, mode)` on a faulted device (`deviceFault = some err`). -/
theorem step_openat_fault {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {idx : Nat} {err : BitVec 64}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_OPENAT)
    (hpath : readCString s.cpu.mem (s.cpu.readReg64 Reg.x1) = .ok ANE_DEV_PATH)
    (hfault : s.dev.ane.deviceFault = some err)
    (hnext : ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      VaneServerStepReachesTrace target done ⟨syscallRetState s.cpu s.cpu.mem s.cpu.os (-err) sve' (pcAt (idx + 1)), s.dev⟩ tr) :
    VaneServerStepReachesTrace target done s tr := by
  let cpu' := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal s.cpu.mem s.cpu.os (-err))
  have hrel : ∀ sRaw effs, vaneServerSvcRel target s sRaw effs ↔ sRaw = { cpu := cpu', dev := s.dev } ∧ effs = [] := by
    intro sRaw effs; unfold vaneServerSvcRel execOpenatAneServer; simp [hnr, hpath, hfault, cpu']
  apply reaches_svc hrun hfetch ⟨_, _, (hrel _ _).mpr ⟨rfl, rfl⟩⟩
  intro sRaw sve' effs hr hvl; rcases (hrel sRaw effs).mp hr with ⟨rfl, rfl⟩
  rw [wrapSvcState_eq_ret (fun _ _ => rfl), applySyscall_eq_ret hpc, List.append_nil]; exact hnext sve' hvl

/-- Target-aware `ioctl(fd, IOCTL_ANE_H16_LOAD_EXT, argPtr)`. -/
theorem step_ioctl_load_ext {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {idx : Nat} {fd argPtr : BitVec 64}
    {secs : LoadSections} {hwxBytes : ByteArray}
    {info : HwxInfo} {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx)
    (hfetch : baseCpuProgram.fetchMem s.cpu.mem s.cpu.pc = some (.system false 0#16))
    (hnr : s.cpu.readReg64 Reg.x8 = SYS_IOCTL)
    (hfd_nonneg : ((s.cpu.readReg64 Reg.x0).truncate 32).slt 0#32 = false)
    (hfd_eq : ((s.cpu.readReg64 Reg.x0).truncate 32).zeroExtend 64 = fd)
    (hisAne : isAneFd s.cpu.os fd = true) (hcmd : (s.cpu.readReg64 Reg.x1).truncate 32 = IOCTL_ANE_H16_LOAD_EXT)
    (harg : s.cpu.readReg64 Reg.x2 = argPtr) (hslot : s.dev.ane.slots fd = some none)
    (hH16Ok : (target == .h16 && decide (s.dev.ane.loadsTotal > 0)) = false)
    (hargRange : userRangeOk argPtr H16_LOAD_EXT_ARGS_SIZE = true)
    (hargRd : s.cpu.mem.canRead argPtr H16_LOAD_EXT_ARGS_SIZE = true)
    (hargWr : s.cpu.mem.canWrite argPtr H16_LOAD_EXT_ARGS_SIZE = true)
    (hargs : let a := readH16LoadExtArgs s.cpu.mem argPtr
      a.flags = 0#32 ∧ a.reserved = [0#8, 0#8, 0#8] ∧ a.externalSurfacesPtr = 0#64 ∧
      a.externalSurfaceCount = 0#32 ∧ a.externalPad = 0#32 ∧ a.bankCount.toNat ≤ 1 ∧ a.sectionCount = SECTIONS_COUNT ∧
      0 < a.hwxSize.toNat ∧ a.hwxSize.toNat ≤ maxFileSize ∧
      userRangeOk a.hwxPtr a.hwxSize.toNat = true ∧ s.cpu.mem.canRead a.hwxPtr a.hwxSize.toNat = true ∧
      userRangeOk a.sectionsPtr (4 * H16_SECTION_SIZE) = true ∧ s.cpu.mem.canRead a.sectionsPtr (4 * H16_SECTION_SIZE) = true)
    (hsecs : readLoadSections s.cpu.mem (readH16Sections s.cpu.mem (readH16LoadExtArgs s.cpu.mem argPtr).sectionsPtr 4) = .ok secs)
    (hhwx : bytesToByteArray (s.cpu.mem.readBytes (readH16LoadExtArgs s.cpu.mem argPtr).hwxPtr (readH16LoadExtArgs s.cpu.mem argPtr).hwxSize.toNat) = hwxBytes)
    (hval : validateHwx hwxBytes = .ok info) (htgt : info.target = target)
    (hsurfLo : 2 ≤ info.surfaces.size) (hsurfHi : info.surfaces.size ≤ ANE_MAX_SURFACES)
    (hout1 : info.surfaces.toList.foldl (fun n sf => if sf.direction == .output then n + 1 else n) 0 = 1)
    (hver : verifyHwxTasksWithFootprints hwxBytes info true = .ok (summary, fps))
    (hsecv : validateSectionsWithInfo info secs = .ok ())
    (hnext : ∀ sve', sve'.vlLen = s.cpu.sve.vlLen →
      let prog : AneLoadedProg := { hwx := hwxBytes, info := info, summary := summary, fps := fps, sections := secs }
      VaneServerStepReachesTrace target done
        ⟨syscallRetState s.cpu (writeH16LoadExtSurfaceInfo s.cpu.mem argPtr info.surfaces) s.cpu.os 0#64 sve' (pcAt (idx + 1)),
         s.dev.setAne (s.dev.ane.withLoadedProg fd prog)⟩ (tr ++ [.ane (.aneLoad fd hwxBytes)])) :
    VaneServerStepReachesTrace target done s tr := by
  rcases hargs with ⟨hf0, hres, hexp, hexc, hexpad, hbk, hsc, hszPos, hszMax, hhwxRng, hhwxRd, hsecRng, hsecRd⟩
  let prog : AneLoadedProg := { hwx := hwxBytes, info := info, summary := summary, fps := fps, sections := secs }
  let mem' := writeH16LoadExtSurfaceInfo s.cpu.mem argPtr info.surfaces
  let dev' := s.dev.setAne (s.dev.ane.withLoadedProg fd prog)
  let cpu' := applySyscallResult s.cpu (AsmCore.SyscallResult.retVal mem' s.cpu.os 0#64)
  have hrel : ∀ sRaw effs, vaneServerSvcRel target s sRaw effs ↔ sRaw = { cpu := cpu', dev := dev' } ∧ effs = [.ane (.aneLoad fd hwxBytes)] := by
    intro sRaw effs; unfold vaneServerSvcRel execIoctlAneServerRel execIoctlH16LoadExtFor
    have htgtB : (info.target != target) = false := by rw [htgt]; cases target <;> rfl
    have hH16F : ¬ (target == .h16 && decide (s.dev.ane.loadsTotal > 0)) = true := by rw [hH16Ok]; decide
    simp only [hnr, show (SYS_IOCTL == SYS_OPENAT) = false by decide, beq_self_eq_true,
      hfd_nonneg, hfd_eq, hisAne, hcmd, harg, hslot, hH16F, hargRange, hargRd, hargWr,
      hf0, hres, hexp, hexc, hexpad, hsc, hhwxRng, hhwxRd, hsecRng, hsecRd, hsecs, hhwx, hval,
      htgtB, hout1, hver, hsecv, BitVec.zero_and, bne_self_eq_false,
      show ¬ (readH16LoadExtArgs s.cpu.mem argPtr).bankCount.toNat > ANE_MAX_BANKS by unfold ANE_MAX_BANKS; omega,
      show ¬ (readH16LoadExtArgs s.cpu.mem argPtr).bankCount.toNat > 1 by omega,
      show ((readH16LoadExtArgs s.cpu.mem argPtr).hwxSize.toNat == 0) = false by simp; omega,
      show ¬ (readH16LoadExtArgs s.cpu.mem argPtr).hwxSize.toNat > maxFileSize by omega,
      show ¬ info.surfaces.size < 2 by omega, show ¬ info.surfaces.size > ANE_MAX_SURFACES by omega,
      Bool.not_true, Bool.not_false, Bool.or_false, Bool.and_false, Bool.false_eq_true, decide_false, decide_true, ↓reduceIte, mem', dev', prog, cpu']
    constructor
    · rintro ⟨_, ⟨hcpu, hdev, rfl⟩, rfl⟩; exact ⟨by cases sRaw; simp_all, rfl⟩
    · rintro ⟨rfl, rfl⟩; exact ⟨[.aneLoad fd hwxBytes], ⟨rfl, rfl, rfl⟩, rfl⟩
  apply reaches_svc hrun hfetch ⟨_, _, (hrel _ _).mpr ⟨rfl, rfl⟩⟩
  intro sRaw sve' effs hr hvl; rcases (hrel sRaw effs).mp hr with ⟨rfl, rfl⟩
  rw [wrapSvcState_eq_ret (fun a hfr => writeH16LoadExtSurfaceInfo_cells_of_frozen s.cpu.mem argPtr info.surfaces a hargWr hfr),
    applySyscall_eq_ret hpc]; exact hnext sve' hvl

-- ============================================================================
-- 3. Phase 0 Config Init (`onnxPhase0InitAsm`, `pcAt 0 → 9`)
-- ============================================================================

/-- Fetch witness for the 9-instruction `onnxPhase0InitAsm` prefix (`pcAt 0 .. 8`). -/
abbrev OnnxPhase0InitFetches (m : Arm64.Memory) : Prop :=
  ∀ k < 9, baseCpuProgram.fetchMem m (pcAt k) = some (match k with
    | 0 => .moveWide .W64 .MOVZ (.gpr 19#5) 0x0800#16 0
    | 1 => .moveWide .W64 .MOVK (.gpr 19#5) 0x0040#16 16
    | 2 => .ldr .W64 .X64 false (.gpr 20#5) (.Offset (.gpr 19#5) 0x60#64)
    | 3 => .moveWide .W64 .MOVZ (.gpr 21#5) 0#16 0
    | 4 => .ldr .W64 .X64 false (.gpr 23#5) (.Offset (.gpr 19#5) 0x68#64)
    | 5 => .ldr .W64 .X64 false (.gpr 24#5) (.Offset (.gpr 19#5) 0x08#64)
    | 6 => .ldr .W64 .X64 false (.gpr 25#5) (.Offset (.gpr 19#5) 0x18#64)
    | 7 => .ldr .W64 .X64 false (.gpr 26#5) (.Offset (.gpr 19#5) 0x10#64)
    | 8 => .moveWide .W64 .MOVZ (.gpr 28#5) 0#16 0
    | _ => .b 0#64)

/-- Shared Phase 0 config-load prefix (`pcAt 0 → 9`) reused by `Server/LoadLoop` and `Spatial/Load`. -/
theorem onnxPhase0Init_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s0 : VaneState} {v20 v23 v24 v25 v26 : BitVec 64}
    (hrun : s0.cpu.status = .Running) (hpc : s0.cpu.pc = BitVec.ofNat 64 ENTRY_VADDR)
    (hF : OnnxPhase0InitFetches s0.cpu.mem)
    (h12 : s0.cpu.mem.read64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 12)) = v20 ∧ s0.cpu.mem.canRead (BitVec.ofNat 64 (CFG_VADDR + 8 * 12)) 8 = true)
    (h13 : s0.cpu.mem.read64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 13)) = v23 ∧ s0.cpu.mem.canRead (BitVec.ofNat 64 (CFG_VADDR + 8 * 13)) 8 = true)
    (h1  : s0.cpu.mem.read64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 1))  = v24 ∧ s0.cpu.mem.canRead (BitVec.ofNat 64 (CFG_VADDR + 8 * 1))  8 = true)
    (h3  : s0.cpu.mem.read64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 3))  = v25 ∧ s0.cpu.mem.canRead (BitVec.ofNat 64 (CFG_VADDR + 8 * 3))  8 = true)
    (h2  : s0.cpu.mem.read64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 2))  = v26 ∧ s0.cpu.mem.canRead (BitVec.ofNat 64 (CFG_VADDR + 8 * 2))  8 = true)
    (hcont : ∀ s1, s1.cpu.status = .Running → s1.cpu.pc = pcAt 9 → s1.cpu.mem = s0.cpu.mem →
      s1.cpu.os = s0.cpu.os → s1.dev = s0.dev →
      s1.cpu.readReg64 Reg.x19 = BitVec.ofNat 64 CFG_VADDR → s1.cpu.readReg64 Reg.x20 = v20 →
      s1.cpu.readReg64 Reg.x21 = 0#64 → s1.cpu.readReg64 Reg.x23 = v23 →
      s1.cpu.readReg64 Reg.x24 = v24 → s1.cpu.readReg64 Reg.x25 = v25 →
      s1.cpu.readReg64 Reg.x26 = v26 → s1.cpu.readReg64 Reg.x28 = 0#64 →
      VaneServerStepReachesTrace target done s1 []) :
    VaneServerStepReachesTrace target done s0 [] := by
  refine step_movz 0 (.gpr 19#5) 0x0800#16 0 0x0800#64 hrun (by rw [hpc]; unfold pcAt; rfl) (hF 0 (by omega)) ?_ rfl
  refine step_movk 1 (.gpr 19#5) 0x0040#16 16 (BitVec.ofNat 64 CFG_VADDR) hrun rfl (hF 1 (by omega)) (by simp [readReg64_writeReg64_gpr]; unfold CFG_VADDR; decide) ?_
  refine step_ldr64 2 (.gpr 20#5) (.gpr 19#5) 0x60#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 12)) v20 hrun rfl (hF 2 (by omega)) (by simp [readReg64_writeReg64_gpr]; unfold CFG_VADDR; decide) h12.2 h12.1 ?_ rfl
  refine step_movz 3 (.gpr 21#5) 0#16 0 0#64 hrun rfl (hF 3 (by omega)) ?_ rfl
  refine step_ldr64 4 (.gpr 23#5) (.gpr 19#5) 0x68#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 13)) v23 hrun rfl (hF 4 (by omega)) (by simp [readReg64_writeReg64_gpr]; unfold CFG_VADDR; decide) h13.2 h13.1 ?_ rfl
  refine step_ldr64 5 (.gpr 24#5) (.gpr 19#5) 0x08#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 1)) v24 hrun rfl (hF 5 (by omega)) (by simp [readReg64_writeReg64_gpr]; unfold CFG_VADDR; decide) h1.2 h1.1 ?_ rfl
  refine step_ldr64 6 (.gpr 25#5) (.gpr 19#5) 0x18#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 3)) v25 hrun rfl (hF 6 (by omega)) (by simp [readReg64_writeReg64_gpr]; unfold CFG_VADDR; decide) h3.2 h3.1 ?_ rfl
  refine step_ldr64 7 (.gpr 26#5) (.gpr 19#5) 0x10#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 2)) v26 hrun rfl (hF 7 (by omega)) (by simp [readReg64_writeReg64_gpr]; unfold CFG_VADDR; decide) h2.2 h2.1 ?_ rfl
  refine step_movz 8 (.gpr 28#5) 0#16 0 0#64 hrun rfl (hF 8 (by omega)) ?_ rfl
  exact hcont _ hrun rfl rfl rfl rfl (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr])

-- ============================================================================
-- 4. `serverOpenAneFdAsm` (`pcBase .. pcBase + 14`, shared across all 3 servers)
-- ============================================================================

/-- Fetch witness for the 15-instruction `serverOpenAneFdAsm` block (`pcBase .. pcBase + 14`). -/
abbrev ServerOpenAneFdFetches (m : Arm64.Memory) (pcBase : Nat) (fdReg : BitVec 5)
    (offExit offErr : BitVec 64) : Prop :=
  ∀ k < 15, baseCpuProgram.fetchMem m (pcAt (pcBase + k)) = some (match k with
    | 0  => .addSubShift .W64 .SUBS .xzr (.gpr 21#5) (.gpr 24#5) .LSL 0
    | 1  => .bCond .CS offExit
    | 2  => .moveWide .W64 .MOVN .x0 99#16 0
    | 3  => .ldr .W64 .X64 false .x1 (.Offset (.gpr 19#5) 0#64)
    | 4  => .moveWide .W64 .MOVZ .x2 0x0002#16 0
    | 5  => .moveWide .W64 .MOVK .x2 0x0008#16 16
    | 6  => .moveWide .W64 .MOVZ .x3 0#16 0
    | 7  => .moveWide .W64 .MOVZ .x8 56#16 0
    | 8  => .system false 0#16
    | 9  => .addSubImm .W64 .SUBS .xzr .x0 0#12 false
    | 10 => .bCond .LT offErr
    | 11 => .addSubShift .W64 .ADD .x9 (.gpr 20#5) (.gpr 21#5) .LSL 3
    | 12 => .str .X64 .x0 (.Offset .x9 0#64)
    | 13 => .logicalShift .W64 .ORR (.gpr fdReg) .xzr .x0 .LSL 0
    | 14 => .addSubImm .W64 .ADD (.gpr 21#5) (.gpr 21#5) 1#12 false
    | _  => .b 0#64)

/-- Exit branch of `serverOpenAneFdAsm` when `x21 = x24 = numSlots` (`pcBase → pcExit`). -/
theorem serverOpenAneFd_done_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcBase pcExit numSlots : Nat} {fdReg : BitVec 5} {offExit offErr : BitVec 64}
    {s : VaneState} {tr : List VaneEffect}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt pcBase)
    (hF : ServerOpenAneFdFetches s.cpu.mem pcBase fdReg offExit offErr)
    (hExitDst : pcAt (pcBase + 1) + offExit = pcAt pcExit)
    (hx21 : s.cpu.readReg64 (.gpr 21#5) = BitVec.ofNat 64 numSlots)
    (hx24 : s.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 numSlots)
    (hcont : ∀ s', s'.cpu.status = .Running → s'.cpu.pc = pcAt pcExit →
      s'.cpu.mem = s.cpu.mem → s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      (∀ r : BitVec 5, s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  refine step_cmpReg pcBase (.gpr 21#5) (.gpr 24#5) hrun hpc (by simpa using hF 0 (by omega)) ?_
  refine step_bCond_true (pcBase + 1) pcExit .CS offExit hrun rfl (hF 1 (by omega))
    (by simp only [CpuState.setPC, CpuState.setPState, hx21, hx24]; exact conditionHolds_cs_true_self numSlots) ?_ hExitDst
  exact hcont _ hrun rfl rfl rfl rfl (fun _ => rfl)

private theorem openAneFdPrefix_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcBase loaded numSlots : Nat} {fdReg : BitVec 5} {offExit offErr cfgBase devPathAddr : BitVec 64}
    {s : VaneState} {tr : List VaneEffect}
    (hlt : loaded < numSlots) (hNumLt : numSlots < 2 ^ 64)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt pcBase)
    (hF : ServerOpenAneFdFetches s.cpu.mem pcBase fdReg offExit offErr)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = cfgBase) (hx21 : s.cpu.readReg64 (.gpr 21#5) = BitVec.ofNat 64 loaded)
    (hx24 : s.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 numSlots)
    (hDevCfg : s.cpu.mem.read64 cfgBase = devPathAddr ∧ s.cpu.mem.canRead cfgBase 8 = true)
    (hcont : ∀ sPreO, sPreO.cpu.status = .Running → sPreO.cpu.pc = pcAt (pcBase + 8) →
      sPreO.cpu.mem = s.cpu.mem → sPreO.cpu.os = s.cpu.os → sPreO.dev = s.dev →
      sPreO.cpu.readReg64 .x1 = devPathAddr → sPreO.cpu.readReg64 .x2 = 0x80002#64 → sPreO.cpu.readReg64 .x8 = SYS_OPENAT →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 8#5 → sPreO.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done sPreO tr) :
    VaneServerStepReachesTrace target done s tr := by
  refine step_cmpReg pcBase (.gpr 21#5) (.gpr 24#5) hrun hpc (by simpa using hF 0 (by omega)) ?_
  refine step_bCond_false (pcBase + 1) .CS offExit hrun rfl (hF 1 (by omega))
    (by simp only [CpuState.setPC, CpuState.setPState, hx21, hx24]; exact conditionHolds_cs_false hlt hNumLt) ?_
  refine step_movn (pcBase + 2) .x0 99#16 0 (~~~99#64) hrun rfl (hF 2 (by omega)) ?_ rfl
  refine step_ldr64 (pcBase + 3) .x1 (.gpr 19#5) 0#64 cfgBase devPathAddr hrun rfl (hF 3 (by omega)) (by simp [readReg64_writeReg64_gpr, hx19]) hDevCfg.2 hDevCfg.1 ?_ rfl
  refine step_movz (pcBase + 4) .x2 0x0002#16 0 0x0002#64 hrun rfl (hF 4 (by omega)) ?_ rfl
  refine step_movk (pcBase + 5) .x2 0x0008#16 16 0x80002#64 hrun rfl (hF 5 (by omega)) (by simp [readReg64_writeReg64_gpr]) ?_
  refine step_movz (pcBase + 6) .x3 0#16 0 0#64 hrun rfl (hF 6 (by omega)) ?_ rfl
  refine step_movz (pcBase + 7) .x8 56#16 0 SYS_OPENAT hrun rfl (hF 7 (by omega)) ?_ (by decide)
  apply with_state; intro sPreO hsPreO
  refine hcont sPreO (by rw [hsPreO]; exact hrun) (by rw [hsPreO]; rfl) (by rw [hsPreO]; rfl) (by rw [hsPreO]; rfl) (by rw [hsPreO])
    (by rw [hsPreO]; simp [readReg64_writeReg64_gpr]) (by rw [hsPreO]; simp [readReg64_writeReg64_gpr]) (by rw [hsPreO]; simp [readReg64_writeReg64_gpr])
    fun r h0 h1 h2 h3 h8 => by rw [hsPreO]; by_cases h31 : r = 31#5; · subst h31; rfl
                               · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h3, beq_false_of_ne h8]

/-- Healthy iteration of `serverOpenAneFdAsm` (`pcBase → pcBase + 15`). -/
theorem serverOpenAneFd_ok_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcBase fdBase loaded numSlots : Nat} {fdReg : BitVec 5}
    {offExit offErr cfgBase devPathAddr slotFdsBase : BitVec 64} {s : VaneState} {tr : List VaneEffect}
    (hFdRegNe : fdReg ≠ 21#5 ∧ fdReg ≠ 31#5) (hlt : loaded < numSlots) (hNumLt : numSlots < 2 ^ 64)
    (hFdLt : fdBase + loaded < 2 ^ 63) (hOffLt : 8 * loaded < 2 ^ 64)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt pcBase)
    (hF : ∀ m', MemFramePreserved s.cpu.mem m' → ServerOpenAneFdFetches m' pcBase fdReg offExit offErr)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = cfgBase) (hx20 : s.cpu.readReg64 (.gpr 20#5) = slotFdsBase)
    (hx21 : s.cpu.readReg64 (.gpr 21#5) = BitVec.ofNat 64 loaded) (hx24 : s.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 numSlots)
    (hDevCfg : s.cpu.mem.read64 cfgBase = devPathAddr ∧ s.cpu.mem.canRead cfgBase 8 = true)
    (hDevPath : readCString s.cpu.mem devPathAddr = .ok ANE_DEV_PATH)
    (hNoFault : s.dev.ane.deviceFault = none) (hStdio0 : s.cpu.os.fs.stdioClosed = 0#3)
    (hAlloc : s.cpu.os.fs.allocFd = some (BitVec.ofNat 64 (fdBase + loaded)))
    (hSlotWr : s.cpu.mem.canWrite (slotFdsBase + BitVec.ofNat 64 (8 * loaded)) 8 = true)
    (hcont : ∀ sB, sB.cpu.status = .Running → sB.cpu.pc = pcAt (pcBase + 15) →
      sB.cpu.mem = s.cpu.mem.write64 (slotFdsBase + BitVec.ofNat 64 (8 * loaded)) (BitVec.ofNat 64 (fdBase + loaded)) →
      MemFramePreserved s.cpu.mem sB.cpu.mem →
      sB.cpu.os = s.cpu.os.setFs (s.cpu.os.fs.setFd (BitVec.ofNat 64 (fdBase + loaded))
        (some { path := ANE_DEV_PATH, accMode := .rdwr, append := false,
                cloexec := ((0x80002#64 : BitVec 64).truncate 32 &&& AsmCore.O_CLOEXEC_W32) != 0#32, offset := 0, kind := .custom ANE_FD_TAG })) →
      sB.dev = s.dev.setAne (s.dev.ane.setSlot (BitVec.ofNat 64 (fdBase + loaded)) (some none)) →
      sB.cpu.readReg64 (.gpr fdReg) = BitVec.ofNat 64 (fdBase + loaded) → sB.cpu.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (loaded + 1) →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 8#5 → r ≠ 9#5 → r ≠ 21#5 → r ≠ fdReg →
        sB.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done sB (tr ++ [.ane (.aneOpen (BitVec.ofNat 64 (fdBase + loaded)))])) :
    VaneServerStepReachesTrace target done s tr := by
  let newFd : BitVec 64 := BitVec.ofNat 64 (fdBase + loaded)
  have hF0 := hF s.cpu.mem (MemFramePreserved.refl _)
  refine openAneFdPrefix_core hlt hNumLt hrun hpc hF0 hx19 hx21 hx24 hDevCfg ?_
  intro sPreO hP_run hP_pc hP_mem hP_os hP_dev hP_x1 hP_x2 hP_x8 hP_reg
  refine step_openat_ok (idx := pcBase + 8) (fd := newFd) hP_run hP_pc (by rw [hP_pc, hP_mem]; exact hF0 8 (by omega))
    hP_x8 (by rw [hP_mem, hP_x1]; exact hDevPath) (by rw [hP_dev]; exact hNoFault)
    (by rw [hP_x2]; decide) (by rw [hP_os]; exact hasClosedFreeStdioSlot_of_zero hStdio0) (by rw [hP_os]; exact hAlloc) ?_
  intro sve1 _; apply with_state; intro sO hsO
  have hO_run : sO.cpu.status = .Running := by rw [hsO]; simp [hP_run]
  have hO_mem : sO.cpu.mem = s.cpu.mem := by rw [hsO]; exact hP_mem
  have hO_x0 : sO.cpu.readReg64 .x0 = newFd := by rw [hsO]; simp [syscallRetState_readReg64]
  have hO_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 8#5 →
      sO.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h3 h8 => by
    rw [hsO]; by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [syscallRetState_readReg64, beq_false_of_ne h31, beq_false_of_ne h0, hP_reg r h0 h1 h2 h3 h8]
  refine step_cmpImm (pcBase + 9) .x0 0#12 false hO_run (by rw [hsO]; rfl) (hO_mem ▸ hF0 9 (by omega)) ?_
  refine step_bCond_false (pcBase + 10) .LT offErr hO_run rfl (hO_mem ▸ hF0 10 (by omega))
    (by simp only [CpuState.setPC, CpuState.setPState, Bool.false_eq_true, ↓reduceIte, hO_x0]
        exact condHolds_lt_of_lt_2_63 (by simp only [newFd, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show fdBase + loaded < 2 ^ 64 by omega)]; omega)) ?_
  refine step_addRegLsl (pcBase + 11) .x9 (.gpr 20#5) (.gpr 21#5) 3 (slotFdsBase + BitVec.ofNat 64 (8 * loaded))
    hO_run rfl (hO_mem ▸ hF0 11 (by omega)) (by
      simp only [setPC_readReg64, setPState_readReg64,
        hO_reg 20#5 (by decide) (by decide) (by decide) (by decide) (by decide),
        hO_reg 21#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx20, hx21]
      have hsh : BitVec.ofNat 64 loaded <<< (3 % 64) = BitVec.ofNat 64 (8 * loaded) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (show loaded < 2 ^ 64 by omega), Nat.shiftLeft_eq]
        rw [show 2 ^ (3 % 64) = 8 by decide, Nat.mul_comm, Nat.mod_eq_of_lt hOffLt]
      rw [hsh]) ?_
  have hfSlot := memFramePreserved_write64 (m := s.cpu.mem) (addr := slotFdsBase + BitVec.ofNat 64 (8 * loaded)) newFd hSlotWr
  have hF1 := hF _ hfSlot
  refine step_str64 (pcBase + 12) .x0 .x9 0#64 (slotFdsBase + BitVec.ofNat 64 (8 * loaded)) newFd
    hO_run rfl (hO_mem ▸ hF0 12 (by omega)) (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr, hO_x0]) (hO_mem ▸ hSlotWr) ?_ rfl
  refine step_movReg (pcBase + 13) (.gpr fdReg) .x0 newFd hO_run rfl (by simpa [hO_mem] using hF1 13 (by omega)) (by simp [readReg64_writeReg64_gpr, hO_x0]) ?_
  refine step_addImm (pcBase + 14) (.gpr 21#5) (.gpr 21#5) 1#12 false (BitVec.ofNat 64 (loaded + 1))
    hO_run rfl (by simpa [hO_mem] using hF1 14 (by omega))
    (by simp [readReg64_writeReg64_gpr, beq_false_of_ne hFdRegNe.1.symm, hO_reg 21#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx21]
        apply BitVec.eq_of_toNat_eq; simp) ?_
  apply with_state; intro sB hsB
  have hB_mem : sB.cpu.mem = s.cpu.mem.write64 (slotFdsBase + BitVec.ofNat 64 (8 * loaded)) newFd := by rw [hsB]; change sO.cpu.mem.write64 _ _ = _; rw [hO_mem]
  refine hcont sB (by rw [hsB]; exact hO_run) (by rw [hsB]; rfl) hB_mem (hB_mem ▸ hfSlot)
    (by rw [hsB]; change sO.cpu.os = _; rw [hsO]; simp [hP_os, hP_x2, newFd])
    (by rw [hsB]; change sO.dev = _; rw [hsO, hP_dev])
    (by rw [hsB]; simp [readReg64_writeReg64_gpr, beq_false_of_ne hFdRegNe.1, beq_false_of_ne hFdRegNe.2]; rfl)
    (by rw [hsB]; simp [readReg64_writeReg64_gpr]) fun r h0 h1 h2 h3 h8 h9 h21 hfd => by
      rw [hsB]; by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h21, beq_false_of_ne hfd, beq_false_of_ne h9, hO_reg r h0 h1 h2 h3 h8]

private theorem condHolds_lt_neg_errno_local {err : BitVec 64} (hLo : 1 ≤ err.toNat) (hHi : err.toNat ≤ 2 ^ 63) :
    ConditionHolds .LT (AddWithCarry64 (-err) (~~~0#64) true).2 = true := by
  have hres : (1#65 + ((~~~0#64).zeroExtend 65 + (-err).zeroExtend 65)).truncate 64 = -err := by
    simpa [AddWithCarry64] using (by rw [addWithCarry64_res_sub]; simp : (AddWithCarry64 (-err) (~~~0#64) true).1 = -err)
  have hssum : 1#65 + ((~~~0#64).signExtend 65 + (-err).signExtend 65) = (-err).signExtend 65 := by
    rw [show (~~~0#64 : BitVec 64).signExtend 65 = -1#65 by decide, ← BitVec.add_assoc]; simp
  have hmsb : ∀ x : BitVec 64, (x.signExtend 65).msb = x.msb := fun x => by
    simp [BitVec.msb_eq_decide, BitVec.signExtend, BitVec.toInt_eq_toNat_cond]
    have hx := x.isLt; by_cases h : 2 * x.toNat < 2 ^ 64 <;> simp [h] <;> omega
  dsimp only [AddWithCarry64, ConditionHolds]
  simp only [↓reduceIte, hres, hssum, hmsb (-err), bne_self_eq_false, Bool.bne_false, BitVec.msb_eq_decide,
    BitVec.toNat_neg, show (2 ^ 64 - err.toNat) % 2 ^ 64 = 2 ^ 64 - err.toNat by omega, decide_eq_true_eq]; omega

/-- Faulted iteration of `serverOpenAneFdAsm` (`pcBase → pcErr`). -/
theorem serverOpenAneFd_fault_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcBase pcErr numSlots : Nat} {fdReg : BitVec 5} {offExit offErr cfgBase devPathAddr err : BitVec 64}
    {s : VaneState} {tr : List VaneEffect}
    (hSlotsPos : 0 < numSlots) (hNumLt : numSlots < 2 ^ 64) (hErrLo : 1 ≤ err.toNat) (hErrHi : err.toNat ≤ 2 ^ 63)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt pcBase)
    (hF : ServerOpenAneFdFetches s.cpu.mem pcBase fdReg offExit offErr)
    (hErrDst : pcAt (pcBase + 10) + offErr = pcAt pcErr)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = cfgBase) (hx21 : s.cpu.readReg64 (.gpr 21#5) = 0#64)
    (hx24 : s.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 numSlots)
    (hDevCfg : s.cpu.mem.read64 cfgBase = devPathAddr ∧ s.cpu.mem.canRead cfgBase 8 = true)
    (hDevPath : readCString s.cpu.mem devPathAddr = .ok ANE_DEV_PATH) (hFault : s.dev.ane.deviceFault = some err)
    (hcont : ∀ sE, sE.cpu.status = .Running → sE.cpu.pc = pcAt pcErr →
      sE.cpu.mem = s.cpu.mem → sE.cpu.os = s.cpu.os → sE.dev = s.dev →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 3#5 → r ≠ 8#5 → sE.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done sE tr) :
    VaneServerStepReachesTrace target done s tr := by
  refine openAneFdPrefix_core hSlotsPos hNumLt hrun hpc hF hx19 hx21 hx24 hDevCfg ?_
  intro sPreO hP_run hP_pc hP_mem hP_os hP_dev hP_x1 _ hP_x8 hP_reg
  refine step_openat_fault (idx := pcBase + 8) (err := err) hP_run hP_pc
    (by rw [hP_pc, hP_mem]; exact hF 8 (by omega)) hP_x8 (by rw [hP_mem, hP_x1]; exact hDevPath) (by rw [hP_dev]; exact hFault) ?_
  intro sve1 _; apply with_state; intro sF hsF
  have hF_run : sF.cpu.status = .Running := by rw [hsF]; simp [hP_run]
  have hF_mem : sF.cpu.mem = s.cpu.mem := by rw [hsF]; exact hP_mem
  have hF_x0 : sF.cpu.readReg64 .x0 = -err := by rw [hsF]; simp [syscallRetState_readReg64]
  refine step_cmpImm (pcBase + 9) .x0 0#12 false hF_run (by rw [hsF]; rfl) (hF_mem ▸ hF 9 (by omega)) ?_
  refine step_bCond_true (pcBase + 10) pcErr .LT offErr hF_run rfl (hF_mem ▸ hF 10 (by omega))
    (by simp only [CpuState.setPC, CpuState.setPState, Bool.false_eq_true, ↓reduceIte, hF_x0]; exact condHolds_lt_neg_errno_local hErrLo hErrHi) ?_ hErrDst
  refine hcont _ hF_run rfl hF_mem (by rw [hsF]; exact hP_os) (by rw [hsF]; exact hP_dev) fun r h0 h1 h2 h3 h8 => by
    simp only [setPC_readReg64, setPState_readReg64]; rw [hsF]; by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [syscallRetState_readReg64, beq_false_of_ne h31, beq_false_of_ne h0, hP_reg r h0 h1 h2 h3 h8]

-- ============================================================================
-- 5. `serverIoctlH16LoadExtAsm` & Full ONNX Load-Slot Iteration Combinator
-- ============================================================================

/-- Fetch witness for the 8-instruction ONNX `H16LoadExtArgs` population prefix (`pcPop .. pcPop + 7`). -/
abbrev OnnxPopulateLoadArgsFetches (m : Arm64.Memory) (pcPop : Nat) : Prop :=
  ∀ k < 8, baseCpuProgram.fetchMem m (pcAt (pcPop + k)) = some (match k with
    | 0 => .ldr .W64 .X64 false .x9 (.Offset (.gpr 26#5) 0#64)
    | 1 => .str .X64 .x9 (.Offset (.gpr 23#5) 0#64)
    | 2 => .ldr .W64 .X64 false .x9 (.Offset (.gpr 26#5) 8#64)
    | 3 => .str .X64 .x9 (.Offset (.gpr 23#5) 8#64)
    | 4 => .ldr .W64 .X64 false .x9 (.Offset (.gpr 26#5) 16#64)
    | 5 => .str .X64 .x9 (.Offset (.gpr 23#5) 16#64)
    | 6 => .moveWide .W64 .MOVZ .x9 4#16 0
    | 7 => .str .X64 .x9 (.Offset (.gpr 23#5) 24#64)
    | _ => .b 0#64)

private theorem onnxPopulateLoadArgs_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcPop : Nat} {loadArgsAddr slotEntryAddr hwxPtr hwxSize secTablePtr : BitVec 64} {s : VaneState} {tr : List VaneEffect}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt pcPop)
    (hF : ∀ m', MemFramePreserved s.cpu.mem m' → OnnxPopulateLoadArgsFetches m' pcPop)
    (hx23 : s.cpu.readReg64 (.gpr 23#5) = loadArgsAddr) (hx26 : s.cpu.readReg64 (.gpr 26#5) = slotEntryAddr)
    (hCanWr32 : s.cpu.mem.canWrite loadArgsAddr 32 = true)
    (hSlotEntry : ∀ m', MemFramePreserved s.cpu.mem m' →
      (m'.read64 slotEntryAddr = hwxPtr ∧ m'.canRead slotEntryAddr 8 = true) ∧
      (m'.read64 (slotEntryAddr + 8#64) = hwxSize ∧ m'.canRead (slotEntryAddr + 8#64) 8 = true) ∧
      (m'.read64 (slotEntryAddr + 16#64) = secTablePtr ∧ m'.canRead (slotEntryAddr + 16#64) 8 = true))
    (hcont : ∀ sA4, sA4.cpu.status = .Running → sA4.cpu.pc = pcAt (pcPop + 8) →
      sA4.cpu.mem = ((((s.cpu.mem.write64 loadArgsAddr hwxPtr).write64 (loadArgsAddr + 8#64) hwxSize).write64 (loadArgsAddr + 16#64) secTablePtr).write64 (loadArgsAddr + 24#64) 4#64) →
      MemFramePreserved s.cpu.mem sA4.cpu.mem → sA4.cpu.os = s.cpu.os → sA4.dev = s.dev →
      (∀ r : BitVec 5, r ≠ 9#5 → sA4.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done sA4 tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hF0 := hF s.cpu.mem (MemFramePreserved.refl _); have hS0 := (hSlotEntry s.cpu.mem (MemFramePreserved.refl _)).1
  have hw0 : s.cpu.mem.canWrite loadArgsAddr 8 = true := by simpa using canWrite_subrange hCanWr32 (off := 0) (sub := 8) (by omega)
  let m1 := s.cpu.mem.write64 loadArgsAddr hwxPtr; have hf1 := memFramePreserved_write64 (m := s.cpu.mem) hwxPtr hw0
  have hF1 := hF m1 hf1; have hS8 := (hSlotEntry m1 hf1).2.1; have hw8 := hf1.canWrite (canWrite_subrange hCanWr32 (off := 8) (sub := 8) (by omega))
  let m2 := m1.write64 (loadArgsAddr + 8#64) hwxSize; have hf2 := hf1.trans (memFramePreserved_write64 hwxSize hw8)
  have hF2 := hF m2 hf2; have hS16 := (hSlotEntry m2 hf2).2.2; have hw16 := hf2.canWrite (canWrite_subrange hCanWr32 (off := 16) (sub := 8) (by omega))
  let m3 := m2.write64 (loadArgsAddr + 16#64) secTablePtr; have hf3 := hf2.trans (memFramePreserved_write64 secTablePtr hw16)
  have hF3 := hF m3 hf3; have hw24 := hf3.canWrite (canWrite_subrange hCanWr32 (off := 24) (sub := 8) (by omega))
  refine step_ldr64 pcPop .x9 (.gpr 26#5) 0#64 slotEntryAddr hwxPtr hrun hpc (by simpa using hF0 0 (by omega)) (by rw [hx26, BitVec.add_zero]) hS0.2 hS0.1 ?_ rfl
  refine step_str64 (pcPop + 1) .x9 (.gpr 23#5) 0#64 loadArgsAddr hwxPtr hrun rfl (hF0 1 (by omega)) (by simp [readReg64_writeReg64_gpr, hx23]) (by simp [readReg64_writeReg64_gpr]) hw0 ?_ rfl
  refine step_ldr64 (pcPop + 2) .x9 (.gpr 26#5) 8#64 (slotEntryAddr + 8#64) hwxSize hrun rfl (hF1 2 (by omega)) (by simp [readReg64_writeReg64_gpr, hx26]) hS8.2 hS8.1 ?_ rfl
  refine step_str64 (pcPop + 3) .x9 (.gpr 23#5) 8#64 (loadArgsAddr + 8#64) hwxSize hrun rfl (hF1 3 (by omega)) (by simp [readReg64_writeReg64_gpr, hx23]) (by simp [readReg64_writeReg64_gpr]) hw8 ?_ rfl
  refine step_ldr64 (pcPop + 4) .x9 (.gpr 26#5) 16#64 (slotEntryAddr + 16#64) secTablePtr hrun rfl (hF2 4 (by omega)) (by simp [readReg64_writeReg64_gpr, hx26]) hS16.2 hS16.1 ?_ rfl
  refine step_str64 (pcPop + 5) .x9 (.gpr 23#5) 16#64 (loadArgsAddr + 16#64) secTablePtr hrun rfl (hF2 5 (by omega)) (by simp [readReg64_writeReg64_gpr, hx23]) (by simp [readReg64_writeReg64_gpr]) hw16 ?_ rfl
  refine step_movz (pcPop + 6) .x9 4#16 0 4#64 hrun rfl (hF3 6 (by omega)) ?_ rfl
  refine step_str64 (pcPop + 7) .x9 (.gpr 23#5) 24#64 (loadArgsAddr + 24#64) 4#64 hrun rfl (hF3 7 (by omega)) (by simp [readReg64_writeReg64_gpr, hx23]) (by simp [readReg64_writeReg64_gpr]) hw24 ?_ rfl
  exact hcont _ hrun rfl rfl (hf3.trans (memFramePreserved_write64 4#64 hw24)) rfl rfl fun r h9 => by
    by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9]

/-- Fetch witness for the 10-instruction `serverIoctlH16LoadExtAsm` + advance + back-edge block. -/
abbrev ServerIoctlH16LoadExtFetches (m : Arm64.Memory) (pcIoctl : Nat)
    (fdReg ptrReg : BitVec 5) (stride : BitVec 12) (offErr offBack : BitVec 64) : Prop :=
  ∀ k < 10, baseCpuProgram.fetchMem m (pcAt (pcIoctl + k)) = some (match k with
    | 0 => .logicalShift .W64 .ORR .x0 .xzr (.gpr fdReg) .LSL 0
    | 1 => .moveWide .W64 .MOVZ .x1 0x6447#16 0
    | 2 => .moveWide .W64 .MOVK .x1 0xc0f8#16 16
    | 3 => .logicalShift .W64 .ORR .x2 .xzr (.gpr 23#5) .LSL 0
    | 4 => .moveWide .W64 .MOVZ .x8 29#16 0
    | 5 => .system false 0#16
    | 6 => .addSubImm .W64 .SUBS .xzr .x0 0#12 false
    | 7 => .bCond .LT offErr
    | 8 => .addSubImm .W64 .ADD (.gpr ptrReg) (.gpr ptrReg) stride false
    | 9 => .b offBack
    | _ => .b 0#64)

/-- Shared `ioctl(fdReg, IOCTL_ANE_H16_LOAD_EXT, x23)` + advance + loop back-edge (`pcIoctl → pcLoop`). -/
theorem serverIoctlH16LoadExt_and_loop_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcIoctl pcLoop : Nat} {fdReg ptrReg : BitVec 5} {stride : BitVec 12}
    {offErr offBack argPtr ptrVal ptrNext : BitVec 64} {fdNat : Nat}
    {secs : LoadSections} {hwxBytes : ByteArray}
    {info : HwxInfo} {summary : TaskVerifySummary} {fps : Array VerifiedTaskFootprint} {s : VaneState} {tr : List VaneEffect}
    (hPtrNe : ptrReg ≠ 0#5 ∧ ptrReg ≠ 1#5 ∧ ptrReg ≠ 2#5 ∧ ptrReg ≠ 8#5 ∧ ptrReg ≠ 31#5) (hFdLt : fdNat < 2 ^ 31)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt pcIoctl)
    (hF : ∀ m', MemFramePreserved s.cpu.mem m' → ServerIoctlH16LoadExtFetches m' pcIoctl fdReg ptrReg stride offErr offBack)
    (hBackDst : pcAt (pcIoctl + 9) + offBack = pcAt pcLoop)
    (hFdReg : s.cpu.readReg64 (.gpr fdReg) = BitVec.ofNat 64 fdNat)
    (hx23 : s.cpu.readReg64 (.gpr 23#5) = argPtr) (hPtr : s.cpu.readReg64 (.gpr ptrReg) = ptrVal)
    (hPtrStep : ptrVal + BitVec.zeroExtend 64 stride = ptrNext)
    (hIsAne : isAneFd s.cpu.os (BitVec.ofNat 64 fdNat) = true) (hSlot : s.dev.ane.slots (BitVec.ofNat 64 fdNat) = some none)
    (hH16Ok : (target == .h16 && decide (s.dev.ane.loadsTotal > 0)) = false)
    (hArgRng : userRangeOk argPtr H16_LOAD_EXT_ARGS_SIZE = true)
    (hArgRd : s.cpu.mem.canRead argPtr H16_LOAD_EXT_ARGS_SIZE = true)
    (hArgWr : s.cpu.mem.canWrite argPtr H16_LOAD_EXT_ARGS_SIZE = true)
    (hArgs : let a := readH16LoadExtArgs s.cpu.mem argPtr
      a.flags = 0#32 ∧ a.reserved = [0#8, 0#8, 0#8] ∧ a.externalSurfacesPtr = 0#64 ∧
      a.externalSurfaceCount = 0#32 ∧ a.externalPad = 0#32 ∧ a.bankCount.toNat ≤ 1 ∧ a.sectionCount = SECTIONS_COUNT ∧
      0 < a.hwxSize.toNat ∧ a.hwxSize.toNat ≤ maxFileSize ∧
      userRangeOk a.hwxPtr a.hwxSize.toNat = true ∧ s.cpu.mem.canRead a.hwxPtr a.hwxSize.toNat = true ∧
      userRangeOk a.sectionsPtr (4 * H16_SECTION_SIZE) = true ∧ s.cpu.mem.canRead a.sectionsPtr (4 * H16_SECTION_SIZE) = true)
    (hSecs : readLoadSections s.cpu.mem (readH16Sections s.cpu.mem (readH16LoadExtArgs s.cpu.mem argPtr).sectionsPtr 4) = .ok secs)
    (hHwx : bytesToByteArray (s.cpu.mem.readBytes (readH16LoadExtArgs s.cpu.mem argPtr).hwxPtr (readH16LoadExtArgs s.cpu.mem argPtr).hwxSize.toNat) = hwxBytes)
    (hVal : validateHwx hwxBytes = .ok info) (hTgt : info.target = target)
    (hSurfLo : 2 ≤ info.surfaces.size) (hSurfHi : info.surfaces.size ≤ ANE_MAX_SURFACES)
    (hOut1 : info.surfaces.toList.foldl (fun n sf => if sf.direction == .output then n + 1 else n) 0 = 1)
    (hVer : verifyHwxTasksWithFootprints hwxBytes info true = .ok (summary, fps))
    (hSecV : validateSectionsWithInfo info secs = .ok ())
    (hcont : ∀ sEnd, sEnd.cpu.status = .Running → sEnd.cpu.pc = pcAt pcLoop →
      sEnd.cpu.mem = writeH16LoadExtSurfaceInfo s.cpu.mem argPtr info.surfaces → MemFramePreserved s.cpu.mem sEnd.cpu.mem →
      (∀ a, (∀ k < H16_LOAD_EXT_ARGS_SIZE, a ≠ argPtr + BitVec.ofNat 64 k) → sEnd.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      sEnd.cpu.os = s.cpu.os →
      sEnd.dev = s.dev.setAne (s.dev.ane.withLoadedProg (BitVec.ofNat 64 fdNat) { hwx := hwxBytes, info := info, summary := summary, fps := fps, sections := secs }) →
      sEnd.cpu.readReg64 (.gpr ptrReg) = ptrNext →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → r ≠ ptrReg → sEnd.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done sEnd (tr ++ [.ane (.aneLoad (BitVec.ofNat 64 fdNat) hwxBytes)])) :
    VaneServerStepReachesTrace target done s tr := by
  let fd : BitVec 64 := BitVec.ofNat 64 fdNat
  have hF0 := hF s.cpu.mem (MemFramePreserved.refl _)
  refine step_movReg pcIoctl .x0 (.gpr fdReg) fd hrun hpc (by simpa using hF0 0 (by omega)) hFdReg ?_
  refine step_movz (pcIoctl + 1) .x1 0x6447#16 0 0x6447#64 hrun rfl (hF0 1 (by omega)) ?_ rfl
  refine step_movk (pcIoctl + 2) .x1 0xc0f8#16 16 0xc0f86447#64 hrun rfl (hF0 2 (by omega)) (by simp [readReg64_writeReg64_gpr]) ?_
  refine step_movReg (pcIoctl + 3) .x2 (.gpr 23#5) argPtr hrun rfl (hF0 3 (by omega)) (by simp [readReg64_writeReg64_gpr, hx23]) ?_
  refine step_movz (pcIoctl + 4) .x8 29#16 0 SYS_IOCTL hrun rfl (hF0 4 (by omega)) ?_ (by decide)
  apply with_state; intro sPreL hsPreL
  have hFdZE : (fd.truncate 32).zeroExtend 64 = fd := by
    apply BitVec.eq_of_toNat_eq; simp only [fd, BitVec.truncate, BitVec.zeroExtend, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (show fdNat < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show fdNat < 2 ^ 32 by omega)]
  have hPreL_x0 : sPreL.cpu.readReg64 .x0 = fd := by rw [hsPreL]; simp [readReg64_writeReg64_gpr]
  refine step_ioctl_load_ext (idx := pcIoctl + 5) (fd := fd) (argPtr := argPtr) (secs := secs) (hwxBytes := hwxBytes)
    (info := info) (summary := summary) (fps := fps) (by rw [hsPreL]; exact hrun) (by rw [hsPreL]; rfl)
    (by rw [hsPreL]; exact hF0 5 (by omega)) (by rw [hsPreL]; simp [readReg64_writeReg64_gpr])
    (by rw [hPreL_x0]; exact bv64_fd_trunc_nonneg hFdLt) (by rw [hPreL_x0]; exact hFdZE)
    (by rw [hsPreL]; exact hIsAne) (by rw [hsPreL]; simp [readReg64_writeReg64_gpr]; decide)
    (by rw [hsPreL]; simp [readReg64_writeReg64_gpr]) (by rw [hsPreL]; exact hSlot) (by rw [hsPreL]; exact hH16Ok)
    hArgRng (by rw [hsPreL]; exact hArgRd) (by rw [hsPreL]; exact hArgWr) (by rw [hsPreL]; exact hArgs)
    (by rw [hsPreL]; exact hSecs) (by rw [hsPreL]; exact hHwx) hVal hTgt hSurfLo hSurfHi hOut1 hVer hSecV ?_
  intro sve2 _; obtain ⟨hfL, houtL⟩ := memFramePreserved_writeLoadExtInfo info.surfaces hArgWr
  have hF1 := hF _ hfL; apply with_state; intro sL hsL
  have hL_run : sL.cpu.status = .Running := by rw [hsL]; simp [hsPreL, hrun]
  have hL_mem : sL.cpu.mem = writeH16LoadExtSurfaceInfo s.cpu.mem argPtr info.surfaces := by rw [hsL, hsPreL]; rfl
  have hL_x0 : sL.cpu.readReg64 .x0 = 0#64 := by rw [hsL]; simp [syscallRetState_readReg64]
  have hL_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 8#5 → sL.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h8 => by
    rw [hsL, hsPreL]; by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [syscallRetState_readReg64, readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h8]
  refine step_cmpImm (pcIoctl + 6) .x0 0#12 false hL_run (by rw [hsL]; rfl) (hL_mem ▸ hF1 6 (by omega)) ?_
  refine step_bCond_false (pcIoctl + 7) .LT offErr hL_run rfl (hL_mem ▸ hF1 7 (by omega))
    (by simp only [CpuState.setPC, CpuState.setPState, Bool.false_eq_true, ↓reduceIte, hL_x0]; exact condHolds_lt_of_lt_2_63 (v := 0#64) (by decide)) ?_
  refine step_addImm (pcIoctl + 8) (.gpr ptrReg) (.gpr ptrReg) stride false ptrNext hL_run rfl (hL_mem ▸ hF1 8 (by omega))
    (by simp only [setPC_readReg64, setPState_readReg64, Bool.false_eq_true, ↓reduceIte, hL_reg ptrReg hPtrNe.1 hPtrNe.2.1 hPtrNe.2.2.1 hPtrNe.2.2.2.1, hPtr]; exact hPtrStep) ?_
  refine step_b (pcIoctl + 9) pcLoop offBack hL_run rfl (hL_mem ▸ hF1 9 (by omega)) ?_ hBackDst
  apply with_state; intro sEnd hsEnd
  have hEnd_mem : sEnd.cpu.mem = writeH16LoadExtSurfaceInfo s.cpu.mem argPtr info.surfaces := by rw [hsEnd]; exact hL_mem
  refine hcont sEnd (by rw [hsEnd]; exact hL_run) (by rw [hsEnd]; rfl) hEnd_mem (hEnd_mem ▸ hfL)
    (fun a ha => by rw [hEnd_mem]; exact houtL a ha) (by rw [hsEnd]; change sL.cpu.os = _; rw [hsL, hsPreL]; rfl)
    (by rw [hsEnd]; change sL.dev = _; rw [hsL, hsPreL])
    (by rw [hsEnd]; simp [readReg64_writeReg64_gpr, beq_false_of_ne hPtrNe.2.2.2.2]) fun r h0 h1 h2 h8 hptr => by
      rw [hsEnd]; by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne hptr, hL_reg r h0 h1 h2 h8]

/-- Full single ONNX load-loop iteration (`pcAt 9 → 9`) shared between `Server/LoadLoop` and
    `Spatial/Load`, parameterized by the `zero_load_args` continuation (`pcAt 24 → pcPop`). -/
theorem onnxLoadSlot_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {elfBytes : List (BitVec 8)} {pcPop k numSlots slotTableOff devPathOff : Nat}
    {offExit offErrOpen offErrIoctl offBack slotFdsBase loadArgsAddr : BitVec 64}
    {lay : ElfSlotLayout} {vh : VerifiedHwx} {fps : Array VerifiedTaskFootprint} {s : VaneState} {tr : List VaneEffect}
    (hk : k < numSlots) (hNumLe : numSlots ≤ 1020) (hBackDst : pcAt (pcPop + 8 + 9) + offBack = pcAt 9)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt 9)
    (hF : ∀ m', MemFramePreserved s.cpu.mem m' →
      ServerOpenAneFdFetches m' 9 10#5 offExit offErrOpen ∧ OnnxPopulateLoadArgsFetches m' pcPop ∧
      ServerIoctlH16LoadExtFetches m' (pcPop + 8) 10#5 26#5 32#12 offErrIoctl offBack)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 CFG_VADDR) (hx20 : s.cpu.readReg64 (.gpr 20#5) = slotFdsBase)
    (hx21 : s.cpu.readReg64 (.gpr 21#5) = BitVec.ofNat 64 k) (hx23 : s.cpu.readReg64 (.gpr 23#5) = loadArgsAddr)
    (hx24 : s.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 numSlots) (hx26 : s.cpu.readReg64 (.gpr 26#5) = rodataAddr (slotTableOff + 32 * k))
    (hDevCfg : s.cpu.mem.read64 (BitVec.ofNat 64 CFG_VADDR) = rodataAddr devPathOff ∧ s.cpu.mem.canRead (BitVec.ofNat 64 CFG_VADDR) 8 = true)
    (hDevPath : readCString s.cpu.mem (rodataAddr devPathOff) = .ok ANE_DEV_PATH)
    (hNoFault : s.dev.ane.deviceFault = none) (hStdio0 : s.cpu.os.fs.stdioClosed = 0#3)
    (hFd3 : ∃ d3, s.cpu.os.fs.fds 3#64 = some d3)
    (hAneOpen : ∀ j < k, isAneFd s.cpu.os (BitVec.ofNat 64 (4 + j)) = true)
    (hFdsFree : ∀ n, 4 + k ≤ n → n < AsmCore.FsState.maxOpenFds → s.cpu.os.fs.fds (BitVec.ofNat 64 n) = none)
    (hSlotFdsPrev : ∀ j < k, s.cpu.mem.read64 (slotFdsBase + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (4 + j))
    (hSlotsOut : ∀ fd, (∀ j < k, fd ≠ BitVec.ofNat 64 (4 + j)) → s.dev.ane.slots fd = none)
    (hSlotWr : s.cpu.mem.canWrite (slotFdsBase + BitVec.ofNat 64 (8 * k)) 8 = true)
    (hLARng : userRangeOk loadArgsAddr H16_LOAD_EXT_ARGS_SIZE = true)
    (hLARd : s.cpu.mem.canRead loadArgsAddr H16_LOAD_EXT_ARGS_SIZE = true)
    (hLAWr : s.cpu.mem.canWrite loadArgsAddr H16_LOAD_EXT_ARGS_SIZE = true)
    (hDisjSlotLA : ∀ j < k + 1, ∀ b < 8, ∀ c < 248, slotFdsBase + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 b ≠ loadArgsAddr + BitVec.ofNat 64 c)
    (hSeg0 : ∀ m', MemFramePreserved s.cpu.mem m' → ∀ off bs, BytesAt elfBytes off bs →
      m'.readBytes (rodataAddr off) bs.length = bs ∧ m'.canRead (rodataAddr off) bs.length = true)
    (hRng : ∀ off len, off + len ≤ elfBytes.length → userRangeOk (rodataAddr off) len = true)
    (hSlotAt : BytesAt elfBytes (slotTableOff + 32 * k) (slotTableEntryBytes lay))
    (hBlobs : lay.hwxSize = vh.hwx.size ∧ lay.genSize = vh.sections.generic.size ∧
      lay.opSize = vh.sections.operation.size ∧ lay.procSize = vh.sections.procedure.size ∧
      lay.tpropSize = vh.sections.textProperties.size ∧ BytesAt elfBytes lay.hwxOff (baBytes vh.hwx) ∧
      BytesAt elfBytes lay.genOff (baBytes vh.sections.generic) ∧ BytesAt elfBytes lay.opOff (baBytes vh.sections.operation) ∧
      BytesAt elfBytes lay.procOff (baBytes vh.sections.procedure) ∧ BytesAt elfBytes lay.tpropOff (baBytes vh.sections.textProperties) ∧
      BytesAt elfBytes lay.secTableOff (h16SectionBytes 1 lay.genSize (SEG0_VADDR + lay.genOff) ++
        h16SectionBytes 2 lay.opSize (SEG0_VADDR + lay.opOff) ++ h16SectionBytes 3 lay.procSize (SEG0_VADDR + lay.procOff) ++
        h16SectionBytes 4 lay.tpropSize (SEG0_VADDR + lay.tpropOff)))
    (hHwxFit : vh.hwx.size < 2 ^ 64) (hHwxPos : 0 < vh.hwx.size) (hHwxMax : vh.hwx.size ≤ maxFileSize)
    (hGenV : SectionBytesValid vh.sections.generic) (hOpV : SectionBytesValid vh.sections.operation)
    (hProcV : SectionBytesValid vh.sections.procedure) (hTpropV : SectionBytesValid vh.sections.textProperties)
    (hMax32 : ∀ ba, SectionBytesValid ba → ba.size < 2 ^ 32)
    (hValHwx : validateHwx vh.hwx = .ok vh.info) (hVerFps : verifyHwxTasksWithFootprints vh.hwx vh.info true = .ok (vh.summary, fps))
    (hValSecs : validateSectionsWithInfo vh.info vh.sections = .ok ()) (hVhTgt : vh.info.target = target)
    (hH16Ok : (target == .h16 && decide (s.dev.ane.loadsTotal > 0)) = false)
    (hSurfLo : 2 ≤ vh.info.surfaces.size) (hSurfHi : vh.info.surfaces.size ≤ ANE_MAX_SURFACES)
    (hOut1 : vh.info.surfaces.toList.foldl (fun n sf => if sf.direction == .output then n + 1 else n) 0 = 1)
    (hZeroArgs : ∀ sB, sB.cpu.status = .Running → sB.cpu.pc = pcAt 24 → MemFramePreserved s.cpu.mem sB.cpu.mem →
      sB.cpu.readReg64 (.gpr 23#5) = loadArgsAddr →
      (∀ sZ, sZ.cpu.status = .Running → sZ.cpu.pc = pcAt pcPop → MemFramePreserved sB.cpu.mem sZ.cpu.mem → sZ.cpu.os = sB.cpu.os → sZ.dev = sB.dev →
        (∀ r : BitVec 5, r = 10#5 ∨ r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨ r = 26#5 ∨ r = 28#5 → sZ.cpu.readReg64 (.gpr r) = sB.cpu.readReg64 (.gpr r)) →
        (∀ c < 248, sZ.cpu.mem.read8 (loadArgsAddr + BitVec.ofNat 64 c) = 0#8) →
        (∀ a, (∀ c < 248, a ≠ loadArgsAddr + BitVec.ofNat 64 c) → sZ.cpu.mem.read8 a = sB.cpu.mem.read8 a) →
        VaneServerStepReachesTrace target done sZ (tr ++ [.ane (.aneOpen (BitVec.ofNat 64 (4 + k)))])) →
      VaneServerStepReachesTrace target done sB (tr ++ [.ane (.aneOpen (BitVec.ofNat 64 (4 + k)))]))
    (hcont : ∀ sEnd fps, sEnd.cpu.status = .Running → sEnd.cpu.pc = pcAt 9 → MemFramePreserved s.cpu.mem sEnd.cpu.mem →
      (∀ a, (∀ b < 8, a ≠ slotFdsBase + BitVec.ofNat 64 (8 * k) + BitVec.ofNat 64 b) →
            (∀ c < 248, a ≠ loadArgsAddr + BitVec.ofNat 64 c) → sEnd.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      (sEnd.cpu.os.trace = s.cpu.os.trace ∧ sEnd.cpu.os.fs.stdinPos = s.cpu.os.fs.stdinPos ∧
       sEnd.cpu.os.fs.stdioClosed = s.cpu.os.fs.stdioClosed ∧ sEnd.cpu.os.fs.stdinQueue = s.cpu.os.fs.stdinQueue) →
      (∀ d < 4, sEnd.cpu.os.fs.fds (BitVec.ofNat 64 d) = s.cpu.os.fs.fds (BitVec.ofNat 64 d)) →
      (∀ j < k + 1, isAneFd sEnd.cpu.os (BitVec.ofNat 64 (4 + j)) = true) →
      (∀ n, 4 + (k + 1) ≤ n → n < AsmCore.FsState.maxOpenFds → sEnd.cpu.os.fs.fds (BitVec.ofNat 64 n) = none) →
      (∀ j < k + 1, sEnd.cpu.mem.read64 (slotFdsBase + BitVec.ofNat 64 (8 * j)) = BitVec.ofNat 64 (4 + j)) →
      verifyHwxTasksWithFootprints vh.hwx vh.info true = .ok (vh.summary, fps) →
      sEnd.dev.ane.slots (BitVec.ofNat 64 (4 + k)) = some (some { hwx := vh.hwx, info := vh.info, summary := vh.summary, fps := fps, sections := vh.sections }) →
      (∀ j < k, sEnd.dev.ane.slots (BitVec.ofNat 64 (4 + j)) = s.dev.ane.slots (BitVec.ofNat 64 (4 + j))) →
      (∀ fd, (∀ j < k + 1, fd ≠ BitVec.ofNat 64 (4 + j)) → sEnd.dev.ane.slots fd = none) →
      (sEnd.dev.ane.dmabufs = s.dev.ane.dmabufs ∧ sEnd.dev.ane.fences = s.dev.ane.fences ∧ sEnd.dev.ane.shm = s.dev.ane.shm ∧
       sEnd.dev.ane.weights = s.dev.ane.weights ∧ sEnd.dev.ane.deviceFault = s.dev.ane.deviceFault ∧ sEnd.dev.ane.loadsTotal = s.dev.ane.loadsTotal + 1) →
      sEnd.cpu.readReg64 (.gpr 21#5) = BitVec.ofNat 64 (k + 1) → sEnd.cpu.readReg64 (.gpr 26#5) = rodataAddr (slotTableOff + 32 * (k + 1)) →
      (∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨ r = 28#5 → sEnd.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done sEnd ((tr ++ [.ane (.aneOpen (BitVec.ofNat 64 (4 + k)))]) ++ [.ane (.aneLoad (BitVec.ofNat 64 (4 + k)) vh.hwx)])) :
    VaneServerStepReachesTrace target done s tr := by
  have hAlloc : s.cpu.os.fs.allocFd = some (BitVec.ofNat 64 (4 + k)) := by
    rw [show (4 + k : Nat) = 3 + (k + 1) by omega]
    apply allocFd_eq_of_prefix (by unfold AsmCore.FsState.maxOpenFds; omega)
    · intro j hj hnone; cases j with
      | zero => rcases hFd3 with ⟨d3, hd3⟩; simp [hd3] at hnone
      | succ j' => have ha := hAneOpen j' (by omega); unfold isAneFd at ha; rw [show 3 + (j' + 1) = 4 + j' by omega] at hnone; rw [hnone] at ha; cases ha
    · exact hFdsFree (3 + (k + 1)) (by omega) (by unfold AsmCore.FsState.maxOpenFds; omega)
  refine serverOpenAneFd_ok_core (pcBase := 9) (fdBase := 4) (loaded := k) (numSlots := numSlots) (fdReg := 10#5)
    (offExit := offExit) (offErr := offErrOpen) (cfgBase := BitVec.ofNat 64 CFG_VADDR) (devPathAddr := rodataAddr devPathOff) (slotFdsBase := slotFdsBase)
    (by decide) hk (by omega) (by omega) (by omega) hrun hpc (fun m' hf => (hF m' hf).1) hx19 hx20 hx21 hx24 hDevCfg hDevPath hNoFault hStdio0 hAlloc hSlotWr ?_
  intro sB hB_run hB_pc hB_memEq hfB hB_os hB_dev hB_x10 hB_x21 hB_reg
  refine hZeroArgs sB hB_run hB_pc hfB (by rw [hB_reg 23#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx23]) ?_
  intro sZ hZ_run hZ_pc hfBZ hZ_os hZ_dev hZ_reg hZ_zero hZ_out
  have hfSZ : MemFramePreserved s.cpu.mem sZ.cpu.mem := hfB.trans hfBZ
  have hZ_regS : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨ r = 26#5 ∨ r = 28#5 →
      sZ.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hZ_reg, hB_reg]
  refine onnxPopulateLoadArgs_core (pcPop := pcPop) (loadArgsAddr := loadArgsAddr) (slotEntryAddr := rodataAddr (slotTableOff + 32 * k))
    (hwxPtr := rodataAddr lay.hwxOff) (hwxSize := BitVec.ofNat 64 lay.hwxSize) (secTablePtr := rodataAddr lay.secTableOff)
    hZ_run hZ_pc (fun m' hf => (hF m' (hfSZ.trans hf)).2.1) (by rw [hZ_regS 23#5 (by simp), hx23]) (by rw [hZ_regS 26#5 (by simp), hx26])
    (hfSZ.canWrite (by simpa using canWrite_subrange hLAWr (off := 0) (sub := 32) (by unfold H16_LOAD_EXT_ARGS_SIZE; omega)))
    (fun m' hf' => by simpa [rodataAddr_add] using readSlotTableEntry_of_bytesAt (hSeg0 m' (hfSZ.trans hf')) hSlotAt) ?_
  intro sA4 hA4_run hA4_pc hA4_memEq hfA4 hA4_os hA4_dev hA4_reg
  have hfSA4 : MemFramePreserved s.cpu.mem sA4.cpu.mem := hfSZ.trans hfA4
  rcases readH16LoadExtArgs_populated (m := sZ.cpu.mem) (base := loadArgsAddr) hZ_zero (rodataAddr lay.hwxOff) (BitVec.ofNat 64 lay.hwxSize) (rodataAddr lay.secTableOff) with
    ⟨hAp1, hAp2, hAp3, hAp4, hAp5, hAp6, hAp7, hAp8, hAp9, hAp10⟩
  rcases hBlobs with ⟨hHwxSzEq, hGenSz, hOpSz, hProcSz, hTpropSz, hHwxAt, hGenAt, hOpAt, hProcAt, hTpropAt, hSecAt⟩
  obtain ⟨hHwxRd, hHwxCanRd⟩ := hSeg0 sA4.cpu.mem hfSA4 _ _ hHwxAt; rw [baBytes_length] at hHwxRd hHwxCanRd
  rcases readLoadSections_of_4sec (hSeg0 sA4.cpu.mem hfSA4) hRng hGenSz hOpSz hProcSz hTpropSz hGenV hOpV hProcV hTpropV hMax32 hGenAt hOpAt hProcAt hTpropAt hSecAt with ⟨hSecRng, hSecRd, hLoadSecs⟩
  have hHwxSzToNat : (BitVec.ofNat 64 lay.hwxSize).toNat = vh.hwx.size := by rw [hHwxSzEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hHwxFit]
  have hA4_osAll : sA4.cpu.os = s.cpu.os.setFs (s.cpu.os.fs.setFd (BitVec.ofNat 64 (4 + k))
      (some { path := ANE_DEV_PATH, accMode := .rdwr, append := false,
              cloexec := ((0x80002#64 : BitVec 64).truncate 32 &&& AsmCore.O_CLOEXEC_W32) != 0#32, offset := 0, kind := .custom ANE_FD_TAG })) := by rw [hA4_os, hZ_os]; exact hB_os
  have hA4_devAll : sA4.dev = s.dev.setAne (s.dev.ane.setSlot (BitVec.ofNat 64 (4 + k)) (some none)) := by rw [hA4_dev, hZ_dev]; exact hB_dev
  refine serverIoctlH16LoadExt_and_loop_core (pcIoctl := pcPop + 8) (pcLoop := 9) (fdReg := 10#5) (ptrReg := 26#5) (stride := 32#12)
    (offErr := offErrIoctl) (offBack := offBack) (argPtr := loadArgsAddr) (ptrVal := rodataAddr (slotTableOff + 32 * k))
    (ptrNext := rodataAddr (slotTableOff + 32 * (k + 1))) (fdNat := 4 + k) (secs := vh.sections) (hwxBytes := vh.hwx) (info := vh.info) (summary := vh.summary) (fps := fps)
    (by decide) (by omega) hA4_run hA4_pc (fun m' hf => (hF m' (hfSA4.trans hf)).2.2) hBackDst
    (by rw [hA4_reg 10#5 (by decide), hZ_reg 10#5 (by simp), hB_x10]) (by rw [hA4_reg 23#5 (by decide), hZ_regS 23#5 (by simp), hx23])
    (by rw [hA4_reg 26#5 (by decide), hZ_regS 26#5 (by simp), hx26])
    (by rw [show BitVec.zeroExtend 64 32#12 = BitVec.ofNat 64 32 by decide, rodataAddr_add]; exact congrArg rodataAddr (by omega))
    (by rw [hA4_osAll]; unfold isAneFd; simp [LinuxOsState.setFs, setFd_fds_eq]; decide)
    (by rw [hA4_devAll]; simp [VaneDeviceState.setAne, AneDeviceState.setSlot]) (by rw [hA4_devAll]; exact hH16Ok)
    hLARng (hfSA4.canRead hLARd) (hfSA4.canWrite hLAWr)
    (by rw [hA4_memEq]; exact ⟨hAp5, hAp7, hAp8, hAp9, hAp10, by rw [hAp6]; decide, hAp4,
          by rw [hAp2, hHwxSzToNat]; exact hHwxPos, by rw [hAp2, hHwxSzToNat]; exact hHwxMax,
          by rw [hAp1, hAp2, hHwxSzToNat]; exact hRng lay.hwxOff vh.hwx.size (by have := hHwxAt.1; rwa [baBytes_length] at this),
          by rw [hAp1, hAp2, hHwxSzToNat]; exact hA4_memEq ▸ hHwxCanRd,
          by rw [hAp3]; exact hSecRng, by rw [hAp3]; exact hA4_memEq ▸ hSecRd⟩)
    (by rw [hA4_memEq, hAp3]; exact hA4_memEq ▸ hLoadSecs)
    (by rw [hA4_memEq, hAp1, hAp2, hHwxSzToNat]; exact hA4_memEq ▸ (by rw [hHwxRd, bytesToByteArray_baBytes_local]))
    hValHwx hVhTgt hSurfLo hSurfHi hOut1 hVerFps hValSecs ?_
  intro sEnd hEnd_run hEnd_pc _ hfEnd hEnd_outL hEnd_os hEnd_dev hEnd_x26 hEnd_regL
  have hEnd_osAll := hEnd_os.trans hA4_osAll
  have hEnd_ane : sEnd.dev.ane = (s.dev.ane.setSlot (BitVec.ofNat 64 (4 + k)) (some none)).withLoadedProg (BitVec.ofNat 64 (4 + k))
      { hwx := vh.hwx, info := vh.info, summary := vh.summary, fps := fps, sections := vh.sections } := by rw [hEnd_dev, hA4_devAll]; rfl
  have hOutLA : ∀ a, (∀ c < 248, a ≠ loadArgsAddr + BitVec.ofNat 64 c) →
      sEnd.cpu.mem.read8 a = (s.cpu.mem.write64 (slotFdsBase + BitVec.ofNat 64 (8 * k)) (BitVec.ofNat 64 (4 + k))).read8 a := fun a ha => by
    rw [hEnd_outL a (fun c hc => ha c (by unfold H16_LOAD_EXT_ARGS_SIZE at hc; omega)), hA4_memEq,
        read8_write64_ne _ _ (fun b hb => by rw [BitVec.add_assoc, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, bv64_add_ofNat]; exact ha (24 + b) (by omega)),
        read8_write64_ne _ _ (fun b hb => by rw [BitVec.add_assoc, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_add_ofNat]; exact ha (16 + b) (by omega)),
        read8_write64_ne _ _ (fun b hb => by rw [BitVec.add_assoc, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat]; exact ha (8 + b) (by omega)),
        read8_write64_ne _ _ (fun b hb => ha b (by omega)), hZ_out a ha, hB_memEq]
  have hFds := aneFds_after_open (os := s.cpu.os) (fdBase := 4) (k := k) (by unfold AsmCore.FsState.maxOpenFds; omega)
    (entry := { path := ANE_DEV_PATH, accMode := .rdwr, append := false,
                cloexec := ((0x80002#64 : BitVec 64).truncate 32 &&& AsmCore.O_CLOEXEC_W32) != 0#32, offset := 0, kind := .custom ANE_FD_TAG }) rfl hAneOpen hFdsFree
  have hSlots := aneSlots_after_load (ane := s.dev.ane) (fdBase := 4) (k := k)
    (prog := { hwx := vh.hwx, info := vh.info, summary := vh.summary, fps := fps, sections := vh.sections }) (by omega) hSlotsOut
  refine hcont sEnd fps hEnd_run hEnd_pc (hfSA4.trans hfEnd)
    (fun a haS haL => by rw [hOutLA a haL, read8_write64_ne _ _ haS]) (by rw [hEnd_osAll]; exact ⟨rfl, rfl, rfl, rfl⟩)
    (fun d hd => by rw [hEnd_osAll]; exact hFds.1 d hd) (fun j hj => by rw [hEnd_osAll]; exact hFds.2.1 j hj)
    (fun n h1 h2 => by rw [hEnd_osAll]; exact hFds.2.2 n h1 h2)
    (slotFdsMem_after_load (by omega) hSlotFdsPrev (fun j hj b hb => hOutLA _ (hDisjSlotLA j hj b hb)))
    hVerFps (by rw [hEnd_ane]; exact hSlots.1) (fun j hj => by rw [hEnd_ane]; exact hSlots.2.1 j hj)
    (fun fd hf => by rw [hEnd_ane]; exact hSlots.2.2 fd hf) (by rw [hEnd_ane]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)
    (by rw [hEnd_regL 21#5 (by decide) (by decide) (by decide) (by decide) (by decide), hA4_reg 21#5 (by decide), hZ_reg 21#5 (by simp), hB_x21])
    hEnd_x26 (fun r hr => by rcases hr with rfl|rfl|rfl|rfl|rfl|rfl <;> rw [hEnd_regL _ (by decide) (by decide) (by decide) (by decide) (by decide), hA4_reg _ (by decide), hZ_regS _ (by simp)])

end Vane.Proofs.Elf.Core.LoadLoopComb
