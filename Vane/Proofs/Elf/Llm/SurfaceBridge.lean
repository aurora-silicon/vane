module

import all Vane.Proofs.Elf.Llm.TopKProps
import Vane.Proofs.Elf.Core.StepRules
public import Vane.Proofs.Elf.Llm.TopKLoopHelpers
public import Vane.Proofs.Elf.Llm.TopKProps
import Vane.Proofs.Elf.Llm.SurfaceBridgeBase
import Vane.Proofs.Elf.Llm.SurfaceBridgeKv

public section

/-!
# Surface ↔ Memory & Host-Op Bridges for Persistent LLM `VaneServer`
(`Vane.Proofs.Elf.LlmSurfaceBridge`)

Bridges from the postconditions of `LlmHostPack` / `LlmHostOps` and
`fn_topk_scan_chunk` to the pure functional spec (`unpackLmHeadChunkLogits`,
`buildDecodeChunkInputsAux`, `buildPrefillChunkInputsAux`,
`applyDecodeKVUpdatesAux`, `applyPrefillKVUpdatesAux`), plus
`SHM_SLOT` / Top-K encoding bridges and cleanliness preservation.

The foundational lemmas live in `LlmSurfaceBridgeBase`, packing bridges in
`LlmSurfaceBridgePack`, and KV-cache bridges in `LlmSurfaceBridgeKv`; this
module re-exports all three.
-/

namespace Vane.Proofs.Elf.LlmSurfaceBridge

open Arm64
open Vane.Pe
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Padding
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmTopKProps
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmTopKLoop
open Vane.Proofs.Elf.LlmExecBridge


-- ============================================================================
-- 6. LM-Head Logits & Top-K / `SHM_SLOT` Encoding Bridges
-- ============================================================================

/-- `memReadLmHeadLogits m lmOutPtr vocabStart vocabCount` equals `(unpackLmHeadChunkLogits sf vocabStart vocabCount).toList`
    whenever `m.readBytes lmOutPtr (llmSurfSpan vocabCount 1 1) = surfaceToBytes sf` with `SurfaceHasDims {c := vocabCount, h := 1, w := 1} sf`. -/
theorem memReadLmHeadLogits_eq_unpack {m : Arm64.Memory} {lmOutPtr : BitVec 64}
    {sf : Machine.Surface UInt16} {vocabStart vocabCount : Nat}
    (hDims : SurfaceHasDims { c := vocabCount, h := 1, w := 1 } sf)
    (hMem : m.readBytes lmOutPtr (llmSurfSpan vocabCount 1 1) = surfaceToBytes sf) :
    memReadLmHeadLogits m lmOutPtr vocabStart vocabCount =
      (unpackLmHeadChunkLogits sf vocabStart vocabCount).toList := by
  have hAux : ∀ (rem idx : Nat), idx + rem = vocabCount →
      memReadLmHeadLogits m (lmOutPtr + BitVec.ofNat 64 (64 * idx)) (vocabStart + idx) rem =
        ((unpackLmHeadChunkLogits sf vocabStart vocabCount).toList).drop idx := by
    intro rem; induction rem with
    | zero =>
      intro idx hSum
      unfold memReadLmHeadLogits
      rw [List.drop_eq_nil_iff.mpr (by simp [unpackLmHeadChunkLogits]; omega)]
    | succ r ih =>
      intro idx hSum
      have hidx : idx < vocabCount := by omega
      have hLen : ((unpackLmHeadChunkLogits sf vocabStart vocabCount).toList).length = vocabCount := by
        simp [unpackLmHeadChunkLogits]
      rw [List.drop_eq_getElem_cons (by omega)]
      unfold memReadLmHeadLogits
      have h16 := read16_eq_elem_of_readBytes hDims hMem ⟨idx, hidx⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
      have hPl64 : llmSurfPlane 1 1 = 64 := by decide
      simp only [hPl64, Nat.zero_mul, Nat.mul_zero, Nat.add_zero] at h16
      rw [show idx * 64 = 64 * idx by omega] at h16
      rw [h16]
      have hStep : lmOutPtr + BitVec.ofNat 64 (64 * idx) + 64#64 =
          lmOutPtr + BitVec.ofNat 64 (64 * (idx + 1)) := by
        rw [BitVec.add_assoc, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, bv64_add_ofNat,
            show 64 * idx + 64 = 64 * (idx + 1) by omega]
      rw [hStep, show vocabStart + idx + 1 = vocabStart + (idx + 1) by omega, ih (idx + 1) (by omega)]
      simp only [Array.getElem_toList, unpackLmHeadChunkLogits, Array.getElem_ofFn]
  simpa using hAux vocabCount 0 (by omega)

private theorem nat_and_255 (n : Nat) : n &&& 255 = n % 256 := by
  rw [show (255 : Nat) = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- `m.readBytes ptr 4 = encodeU32LE v` iff `m.read32 ptr = v.toBitVec`. -/
theorem readBytes4_eq_encodeU32LE (m : Arm64.Memory) (ptr : BitVec 64) (v : UInt32)
    (h : m.read32 ptr = v.toBitVec) :
    m.readBytes ptr 4 = encodeU32LE v := by
  apply List.ext_getElem (by rw [readBytes_len, encodeU32LE_length])
  intro k hk1 _
  have hk : k < 4 := by rw [readBytes_len] at hk1; exact hk1
  rw [readBytes_getElem _ _ _ k hk]
  have hByte : ∀ j < 4, m.read8 (ptr + BitVec.ofNat 64 j) = (m.read32 ptr).extractLsb' (8 * j) 8 := by
    intro j hj
    unfold Mem.read32
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
    match j with
    | 0 => simp [hi]
    | 1 => simp [hi, show ¬(8 + i < 8) by omega, show 8 + i - 8 = i by omega]
    | 2 => simp [hi, show ¬(16 + i < 8) by omega, show ¬(16 + i - 8 < 8) by omega,
                 show 16 + i - 8 - 8 = i by omega]
    | 3 => simp [hi, show ¬(24 + i < 8) by omega, show ¬(24 + i - 8 < 8) by omega,
                 show ¬(24 + i - 8 - 8 < 8) by omega, show 24 + i - 8 - 8 - 8 = i by omega]
  rw [hByte k hk, h]
  match k with
  | 0 => apply BitVec.eq_of_toNat_eq; simp [encodeU32LE, UInt32.toNat_toBitVec, nat_and_255]
  | 1 => apply BitVec.eq_of_toNat_eq; simp [encodeU32LE, UInt32.toNat_toBitVec, Nat.shiftRight_eq_div_pow, nat_and_255]
  | 2 => apply BitVec.eq_of_toNat_eq; simp [encodeU32LE, UInt32.toNat_toBitVec, Nat.shiftRight_eq_div_pow, nat_and_255]
  | 3 => apply BitVec.eq_of_toNat_eq; simp [encodeU32LE, UInt32.toNat_toBitVec, Nat.shiftRight_eq_div_pow, nat_and_255]

/-- `m.readBytes ptr 2 = encodeU16LE v` iff `m.read16 ptr = v.toBitVec`. -/
theorem readBytes2_eq_encodeU16LE (m : Arm64.Memory) (ptr : BitVec 64) (v : UInt16)
    (h : m.read16 ptr = v.toBitVec) :
    m.readBytes ptr 2 = encodeU16LE v := by
  have ⟨h0, h1⟩ := read8_of_read16_u16 h
  apply List.ext_getElem (by rw [readBytes_len, encodeU16LE_length])
  intro k hk1 _
  have hk : k < 2 := by rw [readBytes_len] at hk1; exact hk1
  rw [readBytes_getElem _ _ _ k hk]
  match k with
  | 0 =>
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, h0]
    apply BitVec.eq_of_toNat_eq
    simp [encodeU16LE, UInt16.toNat_toUInt8, nat_and_255]
  | 1 =>
    rw [show BitVec.ofNat 64 1 = 1#64 from rfl, h1]
    apply BitVec.eq_of_toNat_eq
    simp [encodeU16LE, UInt16.toNat_toUInt8, UInt16.toNat_shiftRight, Nat.shiftRight_eq_div_pow, nat_and_255]

/-- `m.readBytes ptr 8 = encodeU64LE v` iff `m.read64 ptr = v.toBitVec`. -/
theorem readBytes8_eq_encodeU64LE (m : Arm64.Memory) (ptr : BitVec 64) (v : UInt64)
    (h : m.read64 ptr = v.toBitVec) :
    m.readBytes ptr 8 = encodeU64LE v := by
  apply List.ext_getElem (by rw [readBytes_len]; rfl)
  intro k hk1 _
  have hk : k < 8 := by rw [readBytes_len] at hk1; exact hk1
  rw [readBytes_getElem _ _ _ k hk]
  have hByte : ∀ j < 8, m.read8 (ptr + BitVec.ofNat 64 j) = (m.read64 ptr).extractLsb' (8 * j) 8 := by
    intro j hj
    unfold Mem.read64
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
    match j with
    | 0 => simp [hi]
    | 1 => simp [hi, show ¬(8 + i < 8) by omega, show 8 + i - 8 = i by omega]
    | 2 => simp [hi, show ¬(16 + i < 8) by omega, show ¬(16 + i - 8 < 8) by omega,
                 show 16 + i - 8 - 8 = i by omega]
    | 3 => simp [hi, show ¬(24 + i < 8) by omega, show ¬(24 + i - 8 < 8) by omega,
                 show ¬(24 + i - 8 - 8 < 8) by omega, show 24 + i - 8 - 8 - 8 = i by omega]
    | 4 => simp [hi, show ¬(32 + i < 8) by omega, show ¬(32 + i - 8 < 8) by omega,
                 show ¬(32 + i - 8 - 8 < 8) by omega, show ¬(32 + i - 8 - 8 - 8 < 8) by omega,
                 show 32 + i - 8 - 8 - 8 - 8 = i by omega]
    | 5 => simp [hi, show ¬(40 + i < 8) by omega, show ¬(40 + i - 8 < 8) by omega,
                 show ¬(40 + i - 8 - 8 < 8) by omega, show ¬(40 + i - 8 - 8 - 8 < 8) by omega,
                 show ¬(40 + i - 8 - 8 - 8 - 8 < 8) by omega, show 40 + i - 8 - 8 - 8 - 8 - 8 = i by omega]
    | 6 => simp [hi, show ¬(48 + i < 8) by omega, show ¬(48 + i - 8 < 8) by omega,
                 show ¬(48 + i - 8 - 8 < 8) by omega, show ¬(48 + i - 8 - 8 - 8 < 8) by omega,
                 show ¬(48 + i - 8 - 8 - 8 - 8 < 8) by omega, show ¬(48 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                 show 48 + i - 8 - 8 - 8 - 8 - 8 - 8 = i by omega]
    | 7 => simp [hi, show ¬(56 + i < 8) by omega, show ¬(56 + i - 8 < 8) by omega,
                 show ¬(56 + i - 8 - 8 < 8) by omega, show ¬(56 + i - 8 - 8 - 8 < 8) by omega,
                 show ¬(56 + i - 8 - 8 - 8 - 8 < 8) by omega, show ¬(56 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega,
                 show ¬(56 + i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega, show 56 + i - 8 - 8 - 8 - 8 - 8 - 8 - 8 = i by omega]
  rw [hByte k hk, h]
  match k with
  | 0 => apply BitVec.eq_of_toNat_eq; simp [encodeU64LE, UInt64.toNat_toBitVec, nat_and_255]
  | 1 => apply BitVec.eq_of_toNat_eq; simp [encodeU64LE, UInt64.toNat_toBitVec, Nat.shiftRight_eq_div_pow, nat_and_255]
  | 2 => apply BitVec.eq_of_toNat_eq; simp [encodeU64LE, UInt64.toNat_toBitVec, Nat.shiftRight_eq_div_pow, nat_and_255]
  | 3 => apply BitVec.eq_of_toNat_eq; simp [encodeU64LE, UInt64.toNat_toBitVec, Nat.shiftRight_eq_div_pow, nat_and_255]
  | 4 => apply BitVec.eq_of_toNat_eq; simp [encodeU64LE, UInt64.toNat_toBitVec, Nat.shiftRight_eq_div_pow, nat_and_255]
  | 5 => apply BitVec.eq_of_toNat_eq; simp [encodeU64LE, UInt64.toNat_toBitVec, Nat.shiftRight_eq_div_pow, nat_and_255]
  | 6 => apply BitVec.eq_of_toNat_eq; simp [encodeU64LE, UInt64.toNat_toBitVec, Nat.shiftRight_eq_div_pow, nat_and_255]
  | 7 => apply BitVec.eq_of_toNat_eq; simp [encodeU64LE, UInt64.toNat_toBitVec, Nat.shiftRight_eq_div_pow, nat_and_255]

/-- Split `m.readBytes ptr (a + b)` into `m.readBytes ptr a ++ m.readBytes (ptr + a) b`. -/
theorem readBytes_add (m : Arm64.Memory) (ptr : BitVec 64) (a b : Nat) :
    m.readBytes ptr (a + b) = m.readBytes ptr a ++ m.readBytes (ptr + BitVec.ofNat 64 a) b := by
  apply List.ext_getElem (by simp [readBytes_len])
  intro k hk1 _
  have hk : k < a + b := by rw [readBytes_len] at hk1; exact hk1
  rw [readBytes_getElem _ _ _ k hk]
  by_cases hka : k < a
  · rw [List.getElem_append_left (by rw [readBytes_len]; exact hka), readBytes_getElem _ _ _ k hka]
  · rw [List.getElem_append_right (by rw [readBytes_len]; omega)]
    have hRL := readBytes_len m ptr a
    have hStep : (m.readBytes (ptr + BitVec.ofNat 64 a) b)[k - (m.readBytes ptr a).length]'(by simp [readBytes_len] at *; omega) =
        (m.readBytes (ptr + BitVec.ofNat 64 a) b)[k - a]'(by rw [readBytes_len]; omega) := by
      congr 1; omega
    rw [hStep, readBytes_getElem _ _ _ (k - a) (by omega), BitVec.add_assoc, bv64_add_ofNat,
        show a + (k - a) = k by omega]

theorem readBytes_replicate_zero (m : Arm64.Memory) (ptr : BitVec 64) (n : Nat)
    (h : ∀ j < n, m.read8 (ptr + BitVec.ofNat 64 j) = 0#8) :
    m.readBytes ptr n = List.replicate n 0#8 := by
  apply List.ext_getElem (by rw [readBytes_len, List.length_replicate])
  intro k hk1 _
  have hk : k < n := by rw [readBytes_len] at hk1; exact hk1
  rw [readBytes_getElem _ _ _ k hk, List.getElem_replicate]
  exact h k hk

/-- Bridge a written `SHM_SLOT` output window (`alignUp64 (16 + 8 * topK)` bytes) to
    `encodeSlotTopKBytes topK (.ok entries)` when `entries.size = topK`. -/
theorem shmOut_ok_bytes_eq (m : Arm64.Memory) (shmOutPtr : BitVec 64)
    (topK : Nat) (entries : Array TopKEntry) (hSz : entries.size = topK)
    (hH0 : m.read32 shmOutPtr = LLM_STATUS_OK.toBitVec)
    (hH1 : m.read32 (shmOutPtr + 4#64) = topK.toUInt32.toBitVec)
    (hH2 : m.read32 (shmOutPtr + 8#64) = 0#32)
    (hH3 : m.read32 (shmOutPtr + 12#64) = 0#32)
    (hEnt : ∀ i (hi : i < topK),
      m.read32 (shmOutPtr + BitVec.ofNat 64 (16 + 8 * i)) = (entries[i]'(hSz.symm ▸ hi)).tokenId.toBitVec ∧
      m.read16 (shmOutPtr + BitVec.ofNat 64 (16 + 8 * i + 4)) = (entries[i]'(hSz.symm ▸ hi)).logitFp16.toBitVec ∧
      m.read16 (shmOutPtr + BitVec.ofNat 64 (16 + 8 * i + 6)) = 0#16)
    (hPad : ∀ j, 16 + 8 * topK ≤ j → j < alignUp64 (16 + 8 * topK) →
      m.read8 (shmOutPtr + BitVec.ofNat 64 j) = 0#8) :
    m.readBytes shmOutPtr (alignUp64 (16 + 8 * topK)) = encodeSlotTopKBytes topK (.ok entries) := by
  unfold encodeSlotTopKBytes LLM_SHM_HEADER_BYTES LLM_TOPK_ENTRY_BYTES
  have hGe : 16 + 8 * topK ≤ alignUp64 (16 + 8 * topK) := alignUp64_ge _
  have hSplit : alignUp64 (16 + 8 * topK) = 16 + (8 * topK + (alignUp64 (16 + 8 * topK) - (16 + 8 * topK))) := by omega
  rw [hSplit, readBytes_add, readBytes_add]
  have hHdr : m.readBytes shmOutPtr 16 =
      encodeU32LE LLM_STATUS_OK ++ encodeU32LE topK.toUInt32 ++ encodeU32LE 0 ++ encodeU32LE 0 := by
    have h16 : (16 : Nat) = 4 + (4 + (4 + 4)) := rfl
    rw [h16, readBytes_add, readBytes_add, readBytes_add]
    simp only [BitVec.add_assoc, show BitVec.ofNat 64 4 + BitVec.ofNat 64 4 = 8#64 from rfl,
      show (8#64 : BitVec 64) + BitVec.ofNat 64 4 = 12#64 from rfl]
    rw [readBytes4_eq_encodeU32LE _ _ _ hH0, readBytes4_eq_encodeU32LE _ _ _ hH1,
        readBytes4_eq_encodeU32LE _ _ _ hH2, readBytes4_eq_encodeU32LE _ _ _ hH3]
    simp [List.append_assoc]
  have hBody : m.readBytes (shmOutPtr + BitVec.ofNat 64 16) (8 * topK) =
      (entries.toList.take topK).flatMap encodeTopKEntry := by
    have hTk : entries.toList.take topK = entries.toList := List.take_of_length_le (by simp [hSz])
    rw [hTk]
    have hAux : ∀ (rem idx : Nat), idx + rem = topK →
        m.readBytes (shmOutPtr + BitVec.ofNat 64 (16 + 8 * idx)) (8 * rem) =
          (entries.toList.drop idx).flatMap encodeTopKEntry := by
      intro rem; induction rem with
      | zero =>
        intro idx hSum
        rw [List.drop_eq_nil_iff.mpr (by simp [hSz]; omega)]; rfl
      | succ r ih =>
        intro idx hSum
        have hidx : idx < topK := by omega
        rw [List.drop_eq_getElem_cons (by simp [hSz]; omega), List.flatMap_cons,
            show 8 * (r + 1) = 8 + 8 * r by omega, readBytes_add]
        have hAddr : shmOutPtr + BitVec.ofNat 64 (16 + 8 * idx) + BitVec.ofNat 64 8 =
            shmOutPtr + BitVec.ofNat 64 (16 + 8 * (idx + 1)) := by
          rw [BitVec.add_assoc, bv64_add_ofNat, show 16 + 8 * idx + 8 = 16 + 8 * (idx + 1) by omega]
        rw [hAddr, ih (idx + 1) (by omega)]
        congr 1
        have ⟨ht, hl, hp⟩ := hEnt idx hidx
        rw [show m.readBytes (shmOutPtr + BitVec.ofNat 64 (16 + 8 * idx)) 8 =
            m.readBytes (shmOutPtr + BitVec.ofNat 64 (16 + 8 * idx)) (4 + (2 + 2)) from rfl,
            readBytes_add, readBytes_add]
        simp only [BitVec.add_assoc, bv64_add_ofNat, show 16 + 8 * idx + 4 + 2 = 16 + 8 * idx + 6 by omega]
        rw [readBytes4_eq_encodeU32LE _ _ _ ht, readBytes2_eq_encodeU16LE _ _ _ hl,
            readBytes2_eq_encodeU16LE _ _ _ hp]
        simp [encodeTopKEntry, Array.getElem_toList, List.append_assoc]
    simpa using hAux topK 0 (by omega)
  have hTail : m.readBytes (shmOutPtr + BitVec.ofNat 64 16 + BitVec.ofNat 64 (8 * topK))
      (alignUp64 (16 + 8 * topK) - (16 + 8 * topK)) =
      List.replicate (alignUp64 (16 + 8 * topK) - (16 + 8 * topK)) 0#8 := by
    apply readBytes_replicate_zero; intro j hj
    rw [BitVec.add_assoc, BitVec.add_assoc, bv64_add_ofNat, bv64_add_ofNat]
    exact hPad (16 + (8 * topK + j)) (by omega) (by omega)
  have hMin : topK - min entries.size topK = 0 := by rw [hSz]; simp
  dsimp only
  simp only [hMin, Nat.mul_zero, List.replicate_zero, List.append_nil]
  rw [hHdr, hBody, hTail]
  simp only [List.append_assoc]

/-- Bridge a written `SHM_SLOT` NaN-reset output window to `encodeSlotTopKBytes topK (.nanReset stage off)`. -/
theorem shmOut_nanReset_bytes_eq (m : Arm64.Memory) (shmOutPtr : BitVec 64)
    (topK : Nat) (stage off : UInt32)
    (hH0 : m.read32 shmOutPtr = LLM_STATUS_NAN_RESET.toBitVec)
    (hH1 : m.read32 (shmOutPtr + 4#64) = 0#32)
    (hH2 : m.read32 (shmOutPtr + 8#64) = stage.toBitVec)
    (hH3 : m.read32 (shmOutPtr + 12#64) = off.toBitVec)
    (hZero : ∀ j, 16 ≤ j → j < alignUp64 (16 + 8 * topK) →
      m.read8 (shmOutPtr + BitVec.ofNat 64 j) = 0#8) :
    m.readBytes shmOutPtr (alignUp64 (16 + 8 * topK)) = encodeSlotTopKBytes topK (.nanReset stage off) := by
  unfold encodeSlotTopKBytes LLM_SHM_HEADER_BYTES LLM_TOPK_ENTRY_BYTES
  have hGe : 16 + 8 * topK ≤ alignUp64 (16 + 8 * topK) := alignUp64_ge _
  have hSplit : alignUp64 (16 + 8 * topK) = 16 + (8 * topK + (alignUp64 (16 + 8 * topK) - (16 + 8 * topK))) := by omega
  rw [hSplit, readBytes_add, readBytes_add]
  have hHdr : m.readBytes shmOutPtr 16 =
      encodeU32LE LLM_STATUS_NAN_RESET ++ encodeU32LE 0 ++ encodeU32LE stage ++ encodeU32LE off := by
    have h16 : (16 : Nat) = 4 + (4 + (4 + 4)) := rfl
    rw [h16, readBytes_add, readBytes_add, readBytes_add]
    simp only [BitVec.add_assoc, show BitVec.ofNat 64 4 + BitVec.ofNat 64 4 = 8#64 from rfl,
      show (8#64 : BitVec 64) + BitVec.ofNat 64 4 = 12#64 from rfl]
    rw [readBytes4_eq_encodeU32LE _ _ _ hH0, readBytes4_eq_encodeU32LE _ _ _ hH1,
        readBytes4_eq_encodeU32LE _ _ _ hH2, readBytes4_eq_encodeU32LE _ _ _ hH3]
    simp [List.append_assoc]
  have hBody : m.readBytes (shmOutPtr + BitVec.ofNat 64 16) (8 * topK) = List.replicate (8 * topK) 0#8 := by
    apply readBytes_replicate_zero; intro j hj
    rw [BitVec.add_assoc, bv64_add_ofNat]; exact hZero (16 + j) (by omega) (by omega)
  have hTail : m.readBytes (shmOutPtr + BitVec.ofNat 64 16 + BitVec.ofNat 64 (8 * topK))
      (alignUp64 (16 + 8 * topK) - (16 + 8 * topK)) =
      List.replicate (alignUp64 (16 + 8 * topK) - (16 + 8 * topK)) 0#8 := by
    apply readBytes_replicate_zero; intro j hj
    rw [BitVec.add_assoc, BitVec.add_assoc, bv64_add_ofNat, bv64_add_ofNat]
    exact hZero (16 + (8 * topK + j)) (by omega) (by omega)
  dsimp only
  rw [hHdr, hBody, hTail]
  simp only [List.append_assoc]

-- ============================================================================
-- 7. Pure Helpers for `buildDecodeChunkInputsAux`, `buildPrefillChunkInputsAux`,
--    `applyDecodeKVUpdatesAux`, `applyPrefillKVUpdatesAux`, & Cleanliness
-- ============================================================================

theorem buildDecodeChunkInputsAux_size (kCache vCache : Array (Machine.Surface UInt16))
    (layerStart k rem : Nat) (acc : Array (Machine.Surface UInt16)) :
    (buildDecodeChunkInputsAux kCache vCache layerStart k rem acc).size = acc.size + 2 * rem := by
  induction rem generalizing k acc with
  | zero => simp [buildDecodeChunkInputsAux]
  | succ r ih => simp [buildDecodeChunkInputsAux, ih]; omega

theorem buildDecodeChunkInputsAux_getElem_lt (kCache vCache : Array (Machine.Surface UInt16))
    (layerStart k rem : Nat) (acc : Array (Machine.Surface UInt16))
    (i : Nat) (hi : i < acc.size) :
    (buildDecodeChunkInputsAux kCache vCache layerStart k rem acc)[i]'(by rw [buildDecodeChunkInputsAux_size]; omega) =
      acc[i]'hi := by
  induction rem generalizing k acc with
  | zero => rfl
  | succ r ih =>
    unfold buildDecodeChunkInputsAux
    rw [ih (k + 1) _ (by simp; omega)]
    rw [Array.getElem_push_lt (by simp; omega), Array.getElem_push_lt hi]

theorem buildDecodeChunkInputsAux_getElem_kv (kCache vCache : Array (Machine.Surface UInt16))
    (layerStart k rem : Nat) (acc : Array (Machine.Surface UInt16))
    (j : Nat) (hj : j < 2 * rem) :
    (buildDecodeChunkInputsAux kCache vCache layerStart k rem acc)[acc.size + j]'(by rw [buildDecodeChunkInputsAux_size]; omega) =
      if j % 2 == 0 then kCache.getD (layerStart + k + j / 2) #[]
      else vCache.getD (layerStart + k + j / 2) #[] := by
  induction rem generalizing k acc j with
  | zero => omega
  | succ r ih =>
    unfold buildDecodeChunkInputsAux
    dsimp only
    by_cases h0 : j = 0
    · subst h0
      simp only [Nat.add_zero]
      rw [buildDecodeChunkInputsAux_getElem_lt _ _ _ _ _ _ acc.size (by simp; omega),
          Array.getElem_push_lt (by simp), Array.getElem_push_eq]; simp
    · by_cases h1 : j = 1
      · subst h1
        rw [buildDecodeChunkInputsAux_getElem_lt _ _ _ _ _ _ (acc.size + 1) (by simp)]
        have hEq1 : ((acc.push (kCache.getD (layerStart + k) #[])).push (vCache.getD (layerStart + k) #[]))[acc.size + 1]'(by simp) =
            ((acc.push (kCache.getD (layerStart + k) #[])).push (vCache.getD (layerStart + k) #[]))[(acc.push (kCache.getD (layerStart + k) #[])).size]'(by simp) := by
          congr 1; simp
        rw [hEq1, Array.getElem_push_eq]; simp
      · have h2 : j - 2 < 2 * r := by omega
        let acc' := (acc.push (kCache.getD (layerStart + k) #[])).push (vCache.getD (layerStart + k) #[])
        have hIdx : acc.size + j = acc'.size + (j - 2) := by simp [acc']; omega
        have hSub := ih (k + 1) acc' (j - 2) h2
        have hEq : (buildDecodeChunkInputsAux kCache vCache layerStart (k + 1) r acc')[acc.size + j]'(by rw [buildDecodeChunkInputsAux_size]; simp [acc']; omega) =
            (buildDecodeChunkInputsAux kCache vCache layerStart (k + 1) r acc')[acc'.size + (j - 2)]'(by rw [buildDecodeChunkInputsAux_size]; omega) := by
          congr 1
        change (buildDecodeChunkInputsAux kCache vCache layerStart (k + 1) r acc')[acc.size + j]'_ = _
        rw [hEq, hSub]
        have hMod : (j - 2) % 2 = j % 2 := by omega
        have hDiv : layerStart + (k + 1) + (j - 2) / 2 = layerStart + k + j / 2 := by omega
        rw [hMod, hDiv]

theorem buildPrefillChunkInputsAux_size (spec : LlmModelSpec)
    (kCache vCache : Array (Machine.Surface UInt16)) (p0 layerStart k rem : Nat)
    (acc : Array (Machine.Surface UInt16)) :
    (buildPrefillChunkInputsAux spec kCache vCache p0 layerStart k rem acc).size = acc.size + 2 * rem := by
  induction rem generalizing k acc with
  | zero => simp [buildPrefillChunkInputsAux]
  | succ r ih => simp [buildPrefillChunkInputsAux, ih]; omega

theorem buildPrefillChunkInputsAux_getElem_lt (spec : LlmModelSpec)
    (kCache vCache : Array (Machine.Surface UInt16)) (p0 layerStart k rem : Nat)
    (acc : Array (Machine.Surface UInt16)) (i : Nat) (hi : i < acc.size) :
    (buildPrefillChunkInputsAux spec kCache vCache p0 layerStart k rem acc)[i]'(by rw [buildPrefillChunkInputsAux_size]; omega) =
      acc[i]'hi := by
  induction rem generalizing k acc with
  | zero => rfl
  | succ r ih =>
    unfold buildPrefillChunkInputsAux
    rw [ih (k + 1) _ (by simp; omega)]
    rw [Array.getElem_push_lt (by simp; omega), Array.getElem_push_lt hi]

theorem buildPrefillChunkInputsAux_getElem_kv (spec : LlmModelSpec)
    (kCache vCache : Array (Machine.Surface UInt16)) (p0 layerStart k rem : Nat)
    (acc : Array (Machine.Surface UInt16)) (j : Nat) (hj : j < 2 * rem) :
    (buildPrefillChunkInputsAux spec kCache vCache p0 layerStart k rem acc)[acc.size + j]'(by rw [buildPrefillChunkInputsAux_size]; omega) =
      let layer := layerStart + k + j / 2
      let src := if j % 2 == 0 then kCache.getD layer #[] else vCache.getD layer #[]
      copyKVCacheToPrefill src p0 spec.numKVHeads (spec.ctxLen - 1) (spec.ctxLen - spec.prefillLen) spec.headDim := by
  induction rem generalizing k acc j with
  | zero => omega
  | succ r ih =>
    unfold buildPrefillChunkInputsAux
    dsimp only
    by_cases h0 : j = 0
    · subst h0
      simp only [Nat.add_zero]
      rw [buildPrefillChunkInputsAux_getElem_lt _ _ _ _ _ _ _ _ acc.size (by simp; omega),
          Array.getElem_push_lt (by simp), Array.getElem_push_eq]; simp
    · by_cases h1 : j = 1
      · subst h1
        rw [buildPrefillChunkInputsAux_getElem_lt _ _ _ _ _ _ _ _ (acc.size + 1) (by simp)]
        let kPre := copyKVCacheToPrefill (kCache.getD (layerStart + k) #[]) p0 spec.numKVHeads (spec.ctxLen - 1) (spec.ctxLen - spec.prefillLen) spec.headDim
        let vPre := copyKVCacheToPrefill (vCache.getD (layerStart + k) #[]) p0 spec.numKVHeads (spec.ctxLen - 1) (spec.ctxLen - spec.prefillLen) spec.headDim
        have hEq1 : ((acc.push kPre).push vPre)[acc.size + 1]'(by simp) =
            ((acc.push kPre).push vPre)[(acc.push kPre).size]'(by simp) := by congr 1; simp
        change ((acc.push kPre).push vPre)[acc.size + 1]'(by simp) = _
        rw [hEq1, Array.getElem_push_eq]; simp [vPre, Nat.add_zero]
      · have h2 : j - 2 < 2 * r := by omega
        let kPre := copyKVCacheToPrefill (kCache.getD (layerStart + k) #[]) p0 spec.numKVHeads (spec.ctxLen - 1) (spec.ctxLen - spec.prefillLen) spec.headDim
        let vPre := copyKVCacheToPrefill (vCache.getD (layerStart + k) #[]) p0 spec.numKVHeads (spec.ctxLen - 1) (spec.ctxLen - spec.prefillLen) spec.headDim
        let acc' := (acc.push kPre).push vPre
        have hIdx : acc.size + j = acc'.size + (j - 2) := by simp [acc']; omega
        have hSub := ih (k + 1) acc' (j - 2) h2
        have hEq : (buildPrefillChunkInputsAux spec kCache vCache p0 layerStart (k + 1) r acc')[acc.size + j]'(by rw [buildPrefillChunkInputsAux_size]; simp [acc']; omega) =
            (buildPrefillChunkInputsAux spec kCache vCache p0 layerStart (k + 1) r acc')[acc'.size + (j - 2)]'(by rw [buildPrefillChunkInputsAux_size]; omega) := by
          congr 1
        change (buildPrefillChunkInputsAux spec kCache vCache p0 layerStart (k + 1) r acc')[acc.size + j]'_ = _
        rw [hEq, hSub]
        have hMod : (j - 2) % 2 = j % 2 := by omega
        have hDiv : layerStart + (k + 1) + (j - 2) / 2 = layerStart + k + j / 2 := by omega
        simp only [hMod, hDiv]

private theorem array_dite_set_getElem {α : Type} (arr : Array α) (i j : Nat) (v : i < arr.size → α)
    (hj : j < (if h : i < arr.size then arr.set i (v h) h else arr).size) :
    (if h : i < arr.size then arr.set i (v h) h else arr)[j]'hj =
      if i = j then
        if hi : i < arr.size then v hi else arr[j]'(by split at hj <;> simpa using hj)
      else arr[j]'(by split at hj <;> simpa using hj) := by
  by_cases hi : i < arr.size
  · have hEq : (if h : i < arr.size then arr.set i (v h) h else arr)[j]'hj = (arr.set i (v hi) hi)[j]'(by simpa [hi] using hj) := by
      simp [hi]
    rw [hEq]
    by_cases hij : i = j
    · subst hij; simp [hi]
    · simp [Array.getElem_set, hij]
  · have hEq : (if h : i < arr.size then arr.set i (v h) h else arr)[j]'hj = arr[j]'(by simpa [hi] using hj) := by
      simp [hi]
    rw [hEq]
    by_cases hij : i = j
    · subst hij; simp [hi] at hj
    · simp [hij]

theorem applyDecodeKVUpdatesAux_size (spec : LlmModelSpec) (outs : Array (Machine.Surface UInt16))
    (pos layerStart k rem : Nat) (kCache vCache : Array (Machine.Surface UInt16))
    (hkSz : kCache.size = spec.numLayers) (hvSz : vCache.size = spec.numLayers) :
    (applyDecodeKVUpdatesAux spec outs pos layerStart k rem kCache vCache).1.size = spec.numLayers ∧
    (applyDecodeKVUpdatesAux spec outs pos layerStart k rem kCache vCache).2.size = spec.numLayers := by
  induction rem generalizing k kCache vCache with
  | zero => exact ⟨hkSz, hvSz⟩
  | succ r ih =>
    unfold applyDecodeKVUpdatesAux; dsimp only
    exact ih (k + 1) _ _ (by split <;> simp [hkSz]) (by split <;> simp [hvSz])

theorem applyDecodeKVUpdatesAux_props (spec : LlmModelSpec) (outs : Array (Machine.Surface UInt16))
    (pos layerStart k rem : Nat) (kCache vCache : Array (Machine.Surface UInt16))
    (hkSz : kCache.size = spec.numLayers) (hvSz : vCache.size = spec.numLayers) :
    ∀ l (hl : l < spec.numLayers),
      (applyDecodeKVUpdatesAux spec outs pos layerStart k rem kCache vCache).1[l]'(by
          rw [(applyDecodeKVUpdatesAux_size spec outs pos layerStart k rem kCache vCache hkSz hvSz).1]; exact hl) =
        (if layerStart + k ≤ l ∧ l < layerStart + k + rem then
          writeKVDecodeSlot (kCache[l]'(hkSz.symm ▸ hl)) (outs.getD (1 + 2 * (l - layerStart)) #[]) pos
            spec.numKVHeads (spec.ctxLen - 1) spec.headDim
        else kCache[l]'(hkSz.symm ▸ hl)) ∧
      (applyDecodeKVUpdatesAux spec outs pos layerStart k rem kCache vCache).2[l]'(by
          rw [(applyDecodeKVUpdatesAux_size spec outs pos layerStart k rem kCache vCache hkSz hvSz).2]; exact hl) =
        (if layerStart + k ≤ l ∧ l < layerStart + k + rem then
          writeKVDecodeSlot (vCache[l]'(hvSz.symm ▸ hl)) (outs.getD (2 + 2 * (l - layerStart)) #[]) pos
            spec.numKVHeads (spec.ctxLen - 1) spec.headDim
        else vCache[l]'(hvSz.symm ▸ hl)) := by
  induction rem generalizing k kCache vCache with
  | zero =>
    intro l hl
    unfold applyDecodeKVUpdatesAux
    exact ⟨by simp [show ¬(layerStart + k ≤ l ∧ l < layerStart + k) by omega],
           by simp [show ¬(layerStart + k ≤ l ∧ l < layerStart + k) by omega]⟩
  | succ r ih =>
    intro l hl
    have hkSz' : (if h : layerStart + k < kCache.size then
        kCache.set (layerStart + k) (writeKVDecodeSlot (kCache[layerStart + k]'h) (outs.getD (1 + 2 * k) #[]) pos
          spec.numKVHeads (spec.ctxLen - 1) spec.headDim) h else kCache).size = spec.numLayers := by
      split <;> simp [hkSz]
    have hvSz' : (if h : layerStart + k < vCache.size then
        vCache.set (layerStart + k) (writeKVDecodeSlot (vCache[layerStart + k]'h) (outs.getD (2 + 2 * k) #[]) pos
          spec.numKVHeads (spec.ctxLen - 1) spec.headDim) h else vCache).size = spec.numLayers := by
      split <;> simp [hvSz]
    obtain ⟨ha1, ha2⟩ := ih (k + 1) _ _ hkSz' hvSz' l hl
    constructor
    · have hUnf : (applyDecodeKVUpdatesAux spec outs pos layerStart k (r + 1) kCache vCache).1[l]'(by
          rw [(applyDecodeKVUpdatesAux_size spec outs pos layerStart k (r + 1) kCache vCache hkSz hvSz).1]; exact hl) =
          (applyDecodeKVUpdatesAux spec outs pos layerStart (k + 1) r _ _).1[l]'(by
          rw [(applyDecodeKVUpdatesAux_size spec outs pos layerStart (k + 1) r _ _ hkSz' hvSz').1]; exact hl) := rfl
      rw [hUnf, ha1]
      by_cases hEq : layerStart + k = l
      · subst hEq
        have hlt : layerStart + k < kCache.size := hkSz.symm ▸ hl
        simp only [show ¬(layerStart + (k + 1) ≤ layerStart + k ∧ layerStart + k < layerStart + (k + 1) + r) by omega,
          show layerStart + k ≤ layerStart + k ∧ layerStart + k < layerStart + k + (r + 1) by omega, ↓reduceIte,
          hlt, ↓reduceDIte, Array.getElem_set_self, and_self, show layerStart + k - layerStart = k by omega]
      · by_cases hIn : layerStart + k ≤ l ∧ l < layerStart + k + (r + 1)
        · simp only [show layerStart + (k + 1) ≤ l ∧ l < layerStart + (k + 1) + r by omega, hIn, ↓reduceIte,
            array_dite_set_getElem, hEq]
        · simp only [show ¬(layerStart + (k + 1) ≤ l ∧ l < layerStart + (k + 1) + r) by omega, hIn, ↓reduceIte,
            array_dite_set_getElem, hEq]
    · have hUnf : (applyDecodeKVUpdatesAux spec outs pos layerStart k (r + 1) kCache vCache).2[l]'(by
          rw [(applyDecodeKVUpdatesAux_size spec outs pos layerStart k (r + 1) kCache vCache hkSz hvSz).2]; exact hl) =
          (applyDecodeKVUpdatesAux spec outs pos layerStart (k + 1) r _ _).2[l]'(by
          rw [(applyDecodeKVUpdatesAux_size spec outs pos layerStart (k + 1) r _ _ hkSz' hvSz').2]; exact hl) := rfl
      rw [hUnf, ha2]
      by_cases hEq : layerStart + k = l
      · subst hEq
        have hlt : layerStart + k < vCache.size := hvSz.symm ▸ hl
        simp only [show ¬(layerStart + (k + 1) ≤ layerStart + k ∧ layerStart + k < layerStart + (k + 1) + r) by omega,
          show layerStart + k ≤ layerStart + k ∧ layerStart + k < layerStart + k + (r + 1) by omega, ↓reduceIte,
          hlt, ↓reduceDIte, Array.getElem_set_self, and_self, show layerStart + k - layerStart = k by omega]
      · by_cases hIn : layerStart + k ≤ l ∧ l < layerStart + k + (r + 1)
        · simp only [show layerStart + (k + 1) ≤ l ∧ l < layerStart + (k + 1) + r by omega, hIn, ↓reduceIte,
            array_dite_set_getElem, hEq]
        · simp only [show ¬(layerStart + (k + 1) ≤ l ∧ l < layerStart + (k + 1) + r) by omega, hIn, ↓reduceIte,
            array_dite_set_getElem, hEq]

theorem applyPrefillKVUpdatesAux_size (spec : LlmModelSpec) (outs : Array (Machine.Surface UInt16))
    (p0 layerStart k rem : Nat) (kCache vCache : Array (Machine.Surface UInt16))
    (hkSz : kCache.size = spec.numLayers) (hvSz : vCache.size = spec.numLayers) :
    (applyPrefillKVUpdatesAux spec outs p0 layerStart k rem kCache vCache).1.size = spec.numLayers ∧
    (applyPrefillKVUpdatesAux spec outs p0 layerStart k rem kCache vCache).2.size = spec.numLayers := by
  induction rem generalizing k kCache vCache with
  | zero => exact ⟨hkSz, hvSz⟩
  | succ r ih =>
    unfold applyPrefillKVUpdatesAux; dsimp only
    exact ih (k + 1) _ _ (by split <;> simp [hkSz]) (by split <;> simp [hvSz])

theorem applyPrefillKVUpdatesAux_props (spec : LlmModelSpec) (outs : Array (Machine.Surface UInt16))
    (p0 layerStart k rem : Nat) (kCache vCache : Array (Machine.Surface UInt16))
    (hkSz : kCache.size = spec.numLayers) (hvSz : vCache.size = spec.numLayers) :
    ∀ l (hl : l < spec.numLayers),
      (applyPrefillKVUpdatesAux spec outs p0 layerStart k rem kCache vCache).1[l]'(by
          rw [(applyPrefillKVUpdatesAux_size spec outs p0 layerStart k rem kCache vCache hkSz hvSz).1]; exact hl) =
        (if layerStart + k ≤ l ∧ l < layerStart + k + rem then
          writeKVPrefillBlock (kCache[l]'(hkSz.symm ▸ hl)) (outs.getD (1 + 2 * (l - layerStart)) #[])
            p0 spec.prefillLen spec.numKVHeads (spec.ctxLen - 1) spec.headDim
        else kCache[l]'(hkSz.symm ▸ hl)) ∧
      (applyPrefillKVUpdatesAux spec outs p0 layerStart k rem kCache vCache).2[l]'(by
          rw [(applyPrefillKVUpdatesAux_size spec outs p0 layerStart k rem kCache vCache hkSz hvSz).2]; exact hl) =
        (if layerStart + k ≤ l ∧ l < layerStart + k + rem then
          writeKVPrefillBlock (vCache[l]'(hvSz.symm ▸ hl)) (outs.getD (2 + 2 * (l - layerStart)) #[])
            p0 spec.prefillLen spec.numKVHeads (spec.ctxLen - 1) spec.headDim
        else vCache[l]'(hvSz.symm ▸ hl)) := by
  induction rem generalizing k kCache vCache with
  | zero =>
    intro l hl
    unfold applyPrefillKVUpdatesAux
    exact ⟨by simp [show ¬(layerStart + k ≤ l ∧ l < layerStart + k) by omega],
           by simp [show ¬(layerStart + k ≤ l ∧ l < layerStart + k) by omega]⟩
  | succ r ih =>
    intro l hl
    have hkSz' : (if h : layerStart + k < kCache.size then
        kCache.set (layerStart + k) (writeKVPrefillBlock (kCache[layerStart + k]'h) (outs.getD (1 + 2 * k) #[])
          p0 spec.prefillLen spec.numKVHeads (spec.ctxLen - 1) spec.headDim) h else kCache).size = spec.numLayers := by
      split <;> simp [hkSz]
    have hvSz' : (if h : layerStart + k < vCache.size then
        vCache.set (layerStart + k) (writeKVPrefillBlock (vCache[layerStart + k]'h) (outs.getD (2 + 2 * k) #[])
          p0 spec.prefillLen spec.numKVHeads (spec.ctxLen - 1) spec.headDim) h else vCache).size = spec.numLayers := by
      split <;> simp [hvSz]
    obtain ⟨ha1, ha2⟩ := ih (k + 1) _ _ hkSz' hvSz' l hl
    constructor
    · have hUnf : (applyPrefillKVUpdatesAux spec outs p0 layerStart k (r + 1) kCache vCache).1[l]'(by
          rw [(applyPrefillKVUpdatesAux_size spec outs p0 layerStart k (r + 1) kCache vCache hkSz hvSz).1]; exact hl) =
          (applyPrefillKVUpdatesAux spec outs p0 layerStart (k + 1) r _ _).1[l]'(by
          rw [(applyPrefillKVUpdatesAux_size spec outs p0 layerStart (k + 1) r _ _ hkSz' hvSz').1]; exact hl) := rfl
      rw [hUnf, ha1]
      by_cases hEq : layerStart + k = l
      · subst hEq
        have hlt : layerStart + k < kCache.size := hkSz.symm ▸ hl
        simp only [show ¬(layerStart + (k + 1) ≤ layerStart + k ∧ layerStart + k < layerStart + (k + 1) + r) by omega,
          show layerStart + k ≤ layerStart + k ∧ layerStart + k < layerStart + k + (r + 1) by omega, ↓reduceIte,
          hlt, ↓reduceDIte, Array.getElem_set_self, and_self, show layerStart + k - layerStart = k by omega]
      · by_cases hIn : layerStart + k ≤ l ∧ l < layerStart + k + (r + 1)
        · simp only [show layerStart + (k + 1) ≤ l ∧ l < layerStart + (k + 1) + r by omega, hIn, ↓reduceIte,
            array_dite_set_getElem, hEq]
        · simp only [show ¬(layerStart + (k + 1) ≤ l ∧ l < layerStart + (k + 1) + r) by omega, hIn, ↓reduceIte,
            array_dite_set_getElem, hEq]
    · have hUnf : (applyPrefillKVUpdatesAux spec outs p0 layerStart k (r + 1) kCache vCache).2[l]'(by
          rw [(applyPrefillKVUpdatesAux_size spec outs p0 layerStart k (r + 1) kCache vCache hkSz hvSz).2]; exact hl) =
          (applyPrefillKVUpdatesAux spec outs p0 layerStart (k + 1) r _ _).2[l]'(by
          rw [(applyPrefillKVUpdatesAux_size spec outs p0 layerStart (k + 1) r _ _ hkSz' hvSz').2]; exact hl) := rfl
      rw [hUnf, ha2]
      by_cases hEq : layerStart + k = l
      · subst hEq
        have hlt : layerStart + k < vCache.size := hvSz.symm ▸ hl
        simp only [show ¬(layerStart + (k + 1) ≤ layerStart + k ∧ layerStart + k < layerStart + (k + 1) + r) by omega,
          show layerStart + k ≤ layerStart + k ∧ layerStart + k < layerStart + k + (r + 1) by omega, ↓reduceIte,
          hlt, ↓reduceDIte, Array.getElem_set_self, and_self, show layerStart + k - layerStart = k by omega]
      · by_cases hIn : layerStart + k ≤ l ∧ l < layerStart + k + (r + 1)
        · simp only [show layerStart + (k + 1) ≤ l ∧ l < layerStart + (k + 1) + r by omega, hIn, ↓reduceIte,
            array_dite_set_getElem, hEq]
        · simp only [show ¬(layerStart + (k + 1) ≤ l ∧ l < layerStart + (k + 1) + r) by omega, hIn, ↓reduceIte,
            array_dite_set_getElem, hEq]

theorem surfaceClean_packEmbedDecode {spec : LlmModelSpec} (hv : spec.Valid) (tok : Nat) :
    SurfaceClean (packEmbedDecode spec.embedTable spec.hiddenSize tok) := by
  unfold packEmbedDecode
  refine surfaceClean_surfaceOf fun d _ _ => ?_
  have hEmbCl := specValid_embedClean hv
  have hEven := hEmbCl.1
  have hMulC : tok * (spec.hiddenSize * 2) = 2 * (tok * spec.hiddenSize) := by
    rw [Nat.mul_comm spec.hiddenSize 2, ← Nat.mul_assoc, Nat.mul_comm tok 2, Nat.mul_assoc]
  by_cases hlt : tok * spec.hiddenSize + d.val < spec.embedTable.size / 2
  · have hC := hEmbCl.2 (tok * spec.hiddenSize + d.val) hlt
    rw [show 2 * (tok * spec.hiddenSize + d.val) = tok * (spec.hiddenSize * 2) + 2 * d.val by omega] at hC
    exact ⟨canonicalizeNegZeroU16_nonNaN hC.1, canonicalizeNegZeroU16_neNorm hC.1⟩
  · have h0 : readU16LE spec.embedTable (tok * (spec.hiddenSize * 2) + 2 * d.val) = 0 := by
      unfold readU16LE
      simp [show ¬(tok * (spec.hiddenSize * 2) + 2 * d.val < spec.embedTable.size) by omega,
            show ¬(tok * (spec.hiddenSize * 2) + 2 * d.val + 1 < spec.embedTable.size) by omega]
    rw [h0]; exact ⟨by decide, by decide⟩

theorem surfaceClean_packRoPETable {tbl : ByteArray} (hCl : fp16TableClean tbl)
    (pos headDim : Nat) :
    SurfaceClean (packRoPETableDecode tbl pos headDim) := by
  unfold packRoPETableDecode
  refine surfaceClean_surfaceOf fun _ j _ => ?_
  have hEven := hCl.1
  by_cases hlt : pos * (headDim / 2) + j.val < tbl.size / 2
  · have hC := hCl.2 (pos * (headDim / 2) + j.val) hlt
    exact ⟨canonicalizeNegZeroU16_nonNaN hC.1, canonicalizeNegZeroU16_neNorm hC.1⟩
  · have h0 : readU16LE tbl (2 * (pos * (headDim / 2) + j.val)) = 0 := by
      unfold readU16LE
      simp [show ¬(2 * (pos * (headDim / 2) + j.val) < tbl.size) by omega,
            show ¬(2 * (pos * (headDim / 2) + j.val) + 1 < tbl.size) by omega]
    rw [h0]; exact ⟨by decide, by decide⟩

theorem surfaceClean_packEmbedPrefill {spec : LlmModelSpec} (hv : spec.Valid) (tokens : Array UInt32) :
    SurfaceClean (packEmbedPrefill spec.embedTable spec.hiddenSize tokens) := by
  unfold packEmbedPrefill
  refine surfaceClean_surfaceOf fun d _ t => ?_
  dsimp only
  have hEmbCl := specValid_embedClean hv
  have hEven := hEmbCl.1
  let tok := (tokens[t.val]'t.isLt).toNat
  have hMulC : tok * (spec.hiddenSize * 2) = 2 * (tok * spec.hiddenSize) := by
    rw [Nat.mul_comm spec.hiddenSize 2, ← Nat.mul_assoc, Nat.mul_comm tok 2, Nat.mul_assoc]
  by_cases hlt : tok * spec.hiddenSize + d.val < spec.embedTable.size / 2
  · have hC := hEmbCl.2 (tok * spec.hiddenSize + d.val) hlt
    rw [show 2 * (tok * spec.hiddenSize + d.val) = tok * (spec.hiddenSize * 2) + 2 * d.val by omega] at hC
    exact ⟨canonicalizeNegZeroU16_nonNaN hC.1, canonicalizeNegZeroU16_neNorm hC.1⟩
  · have h0 : readU16LE spec.embedTable (tok * (spec.hiddenSize * 2) + 2 * d.val) = 0 := by
      unfold readU16LE
      simp [show ¬(tok * (spec.hiddenSize * 2) + 2 * d.val < spec.embedTable.size) by omega,
            show ¬(tok * (spec.hiddenSize * 2) + 2 * d.val + 1 < spec.embedTable.size) by omega]
    change isF16NaN (canonicalizeNegZeroU16 (readU16LE spec.embedTable (tok * (spec.hiddenSize * 2) + 2 * d.val))) = false ∧
      neNorm (canonicalizeNegZeroU16 (readU16LE spec.embedTable (tok * (spec.hiddenSize * 2) + 2 * d.val))) =
        canonicalizeNegZeroU16 (readU16LE spec.embedTable (tok * (spec.hiddenSize * 2) + 2 * d.val))
    rw [h0]; exact ⟨by decide, by decide⟩

theorem surfaceClean_packRoPETablePrefill {tbl : ByteArray} (hCl : fp16TableClean tbl)
    (p0 width headDim : Nat) :
    SurfaceClean (packRoPETablePrefill tbl p0 width headDim) := by
  unfold packRoPETablePrefill
  refine surfaceClean_surfaceOf fun _ j t => ?_
  dsimp only
  have hEven := hCl.1
  by_cases hlt : (p0 + t.val) * (headDim / 2) + j.val < tbl.size / 2
  · have hC := hCl.2 ((p0 + t.val) * (headDim / 2) + j.val) hlt
    exact ⟨canonicalizeNegZeroU16_nonNaN hC.1, canonicalizeNegZeroU16_neNorm hC.1⟩
  · have h0 : readU16LE tbl (2 * ((p0 + t.val) * (headDim / 2) + j.val)) = 0 := by
      unfold readU16LE
      simp [show ¬(2 * ((p0 + t.val) * (headDim / 2) + j.val) < tbl.size) by omega,
            show ¬(2 * ((p0 + t.val) * (headDim / 2) + j.val) + 1 < tbl.size) by omega]
    change isF16NaN (canonicalizeNegZeroU16 (readU16LE tbl (2 * ((p0 + t.val) * (headDim / 2) + j.val)))) = false ∧
      neNorm (canonicalizeNegZeroU16 (readU16LE tbl (2 * ((p0 + t.val) * (headDim / 2) + j.val)))) =
        canonicalizeNegZeroU16 (readU16LE tbl (2 * ((p0 + t.val) * (headDim / 2) + j.val)))
    rw [h0]; exact ⟨by decide, by decide⟩

theorem inputsClean_of_all_surfaceClean (xs : Array (Machine.Surface UInt16))
    (h : ∀ i (hi : i < xs.size), SurfaceClean (xs[i]'hi)) :
    InputsNonNaN xs ∧ InputsNeNorm xs :=
  ⟨fun i idx u hu => (h i.val i.isLt idx.val idx.isLt u hu).1,
   fun i idx u hu => (h i.val i.isLt idx.val idx.isLt u hu).2⟩


end Vane.Proofs.Elf.LlmSurfaceBridge
