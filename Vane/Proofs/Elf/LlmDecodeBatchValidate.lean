module

import all Vane.Proofs.Elf.LlmStepRules
import Vane.Proofs.Elf.LlmDecodeCoreHelpers
import Vane.Proofs.Elf.LlmSurfaceBridge
import Vane.Proofs.Elf.ServerInv
public import Vane.Proofs.Elf.LlmLeafLoopsMem
public import Vane.Proofs.Elf.LlmPlanRodata

public section

/-!
# Decode Batch Validation (`Vane.Proofs.Elf.LlmDecodeBatchValidate`)

Pure distinctness / flags / wire-encoding helpers and the two upfront validation passes of the
`TAG_DECODE_BATCH` body: Pass 1 (`292..317`) — `count > 0`, `seenSlots` zeroing, slot-bounds
and pairwise distinctness — and Pass 2 (`318..340`) — `pos == slotPos[s]`, `pos < ctxLen`,
`token < vocabSize`, `flags ≤ 1`. Submodule of `Vane.Proofs.Elf.LlmDecodeBatch`.
-/
namespace Vane.Proofs.Elf.LlmDecodeBatch

open AsmCore
open AsmCore.Process
open Arm64
open Vane.Hwx
open Vane.Verify
open Vane.Sections
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmTopKProps
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmSurfaceBridge
open Vane.Proofs.Elf.LlmDecodeCore

-- ============================================================================
-- 1. Pure Helpers: Distinctness, Flags, `runDecodeBatchItemsAux`, & Wire Encoding
-- ============================================================================

private theorem u32_flags_mask_zero_iff (f : UInt32) :
    ((f &&& ~~~DECODE_FLAG_NO_LOGITS) == 0) = true ↔ f.toNat ≤ 1 := by
  have h1 : (f &&& ~~~DECODE_FLAG_NO_LOGITS).toBitVec = f.toBitVec &&& ~~~1#32 := rfl
  constructor
  · intro h
    have heq : f &&& ~~~DECODE_FLAG_NO_LOGITS = 0 := by simpa using h
    have hbv : f.toBitVec &&& ~~~1#32 = 0#32 := by rw [← h1, heq]; rfl
    have hEqAnd : f.toBitVec = f.toBitVec &&& 1#32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      rw [BitVec.getLsbD_and]
      cases i with
      | zero =>
        have h10 : (1#32 : BitVec 32).getLsbD 0 = true := by decide
        rw [h10, Bool.and_true]
      | succ k =>
        have h1k : (1#32 : BitVec 32).getLsbD (k + 1) = false := by
          rw [BitVec.getLsbD_ofNat]; simp [Nat.testBit_succ]
        have hNotk : (~~~1#32 : BitVec 32).getLsbD (k + 1) = true := by
          rw [BitVec.getLsbD_not, h1k]; simp [hi]
        have hZero := congrArg (fun x : BitVec 32 => x.getLsbD (k + 1)) hbv
        rw [BitVec.getLsbD_and, hNotk, Bool.and_true] at hZero
        rw [hZero, h1k, BitVec.getLsbD_zero]; rfl
    have hLe : (f.toBitVec &&& 1#32).toNat ≤ 1 := by
      rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl,
          show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    have hlo : f.toNat = f.toBitVec.toNat := rfl
    rw [hlo, hEqAnd]; exact hLe
  · intro hle
    have hbv : f.toBitVec &&& ~~~1#32 = 0#32 := by
      have hf : f.toBitVec = 0#32 ∨ f.toBitVec = 1#32 := by
        rcases (by omega : f.toNat = 0 ∨ f.toNat = 1) with h0 | h1'
        · left; apply BitVec.eq_of_toNat_eq; exact h0
        · right; apply BitVec.eq_of_toNat_eq; exact h1'
      rcases hf with h0 | h1'
      · rw [h0]; decide
      · rw [h1']; decide
    have heq : f &&& ~~~DECODE_FLAG_NO_LOGITS = 0 := UInt32.eq_of_toBitVec_eq (h1.trans hbv)
    simp [heq]

private theorem hasDistinctU32Aux_iff_idx (seen : List UInt32) (xs : List UInt32) :
    hasDistinctU32Aux seen xs = true ↔
    (∀ i (hi : i < xs.length), xs[i]'hi ∉ seen) ∧
    (∀ i j (hi : i < xs.length) (hj : j < xs.length), i < j → xs[i]'hi ≠ xs[j]'hj) := by
  induction xs generalizing seen with
  | nil => simp [hasDistinctU32Aux]
  | cons x rest ih =>
    have hNotC : (!seen.contains x) = true ↔ x ∉ seen := by simp
    simp only [hasDistinctU32Aux, Bool.and_eq_true, hNotC, ih]
    constructor
    · rintro ⟨hNotMem, hRestNot, hRestPair⟩
      refine ⟨fun i hi => ?_, fun i j hi hj hlt => ?_⟩
      · cases i with
        | zero => exact hNotMem
        | succ k =>
          have hk := hRestNot k (by simpa using hi)
          intro hm; exact hk (List.mem_cons_of_mem x hm)
      · cases i with
        | zero =>
          cases j with
          | zero => omega
          | succ k =>
            have hk := hRestNot k (by simpa using hj)
            intro heq; exact hk (heq ▸ List.mem_cons_self)
        | succ k1 =>
          cases j with
          | zero => omega
          | succ k2 => exact hRestPair k1 k2 (by simpa using hi) (by simpa using hj) (by omega)
    · rintro ⟨hNot, hPair⟩
      refine ⟨hNot 0 (by simp), fun k hk => ?_, fun k1 k2 hk1 hk2 hlt => ?_⟩
      · intro hm
        rcases List.mem_cons.mp hm with heq | hm2
        · exact hPair 0 (k + 1) (by simp) (by simp; omega) (by omega) heq.symm
        · exact hNot (k + 1) (by simp; omega) hm2
      · exact hPair (k1 + 1) (k2 + 1) (by simp; omega) (by simp; omega) (by omega)

private theorem hasDistinctU32Aux_drop_false {seen : List UInt32} {xs : List UInt32}
    (i : Nat) (hi : i < xs.length)
    (hbad : xs[i]'hi ∈ seen ∨ ∃ j, ∃ hj : j < i, xs[j]'(by omega) = xs[i]'hi) :
    hasDistinctU32Aux seen xs = false := by
  cases hb : hasDistinctU32Aux seen xs with
  | false => rfl
  | true =>
    rcases (hasDistinctU32Aux_iff_idx seen xs).mp hb with ⟨hNot, hPair⟩
    rcases hbad with hm | ⟨j, hj, heq⟩
    · exact absurd hm (hNot i hi)
    · exact absurd heq (hPair j i (by omega) hi hj)

theorem hasDistinctDecodeSlots_iff (items : List DecodeBatchItem) :
    hasDistinctDecodeSlots items = true ↔
    ∀ i j (hi : i < items.length) (hj : j < items.length),
      i < j → (items[i]'hi).kvSlot ≠ (items[j]'hj).kvSlot := by
  unfold hasDistinctDecodeSlots
  rw [hasDistinctU32Aux_iff_idx]
  simp only [List.not_mem_nil, not_false_eq_true, implies_true, true_and, List.length_map, List.getElem_map]

private theorem decodeBatchItemsPosOk_drop_false (spec : LlmModelSpec) (σ : LlmServerState)
    (items : List DecodeBatchItem) (idx : Nat) (hidx : idx ≤ items.length)
    (hf : decodeBatchItemsPosOk spec σ (items.drop idx) = false) :
    decodeBatchItemsPosOk spec σ items = false := by
  induction idx generalizing items with
  | zero => simpa using hf
  | succ k ih =>
    cases items with
    | nil => simp at hidx
    | cons it rest =>
      simp only [List.drop_succ_cons] at hf
      have hRest := ih rest (by simpa using hidx) hf
      unfold decodeBatchItemsPosOk
      cases σ.getSlot? it.kvSlot.toNat with
      | none => rfl
      | some sl => simp [hRest]

theorem bv64_shl_nat {a k : Nat} (h : 2 ^ k * a < 2 ^ 64) :
    (BitVec.ofNat 64 a) <<< k = BitVec.ofNat 64 (2 ^ k * a) := by
  have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
  have haLt : a < 2 ^ 64 := by
    have : a ≤ 2 ^ k * a := Nat.le_mul_of_pos_left a hpow
    omega
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt haLt, Nat.shiftLeft_eq, Nat.mul_comm]

private theorem readBytes_u32List_eq {m : Arm64.Memory} {base : BitVec 64} (toks : List UInt32)
    (h : ∀ i (hi : i < toks.length), m.read32 (base + BitVec.ofNat 64 (4 * i)) = (toks[i]'hi).toBitVec) :
    m.readBytes base (4 * toks.length) = toks.flatMap encodeU32LE := by
  induction toks generalizing base with
  | nil => rfl
  | cons t rest ih =>
    have hLen : 4 * (t :: rest).length = 4 + 4 * rest.length := by simp; omega
    rw [hLen, readBytes_add, List.flatMap_cons]
    congr 1
    · have h0 := h 0 (by simp)
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] at h0
      exact readBytes4_eq_encodeU32LE m base t h0
    · refine ih (base := base + BitVec.ofNat 64 4) fun i hi => ?_
      rw [bv64_add_ofNat_eq]
      have h1 := h (i + 1) (by simp; omega)
      simpa [show 4 + 4 * i = 4 * (i + 1) by omega] using h1

theorem readBytes_decodeTokens_eq {m : Arm64.Memory} {respBuf : BitVec 64}
    {reqId : UInt64} {toks : List UInt32}
    (h0 : m.read32 respBuf = TAG_DECODE_TOKENS.toBitVec)
    (h4 : m.read32 (respBuf + 4#64) = 0#32)
    (h8 : m.read64 (respBuf + 8#64) = reqId.toBitVec)
    (h16 : m.read32 (respBuf + 16#64) = toks.length.toUInt32.toBitVec)
    (hToks : ∀ i (hi : i < toks.length),
      m.read32 (respBuf + BitVec.ofNat 64 (20 + 4 * i)) = (toks[i]'hi).toBitVec) :
    m.readBytes respBuf (20 + 4 * toks.length) = encodeVaneResponse (.decodeTokens reqId toks) := by
  unfold encodeVaneResponse encodePacketHeader
  have h1 : 20 + 4 * toks.length = 4 + (4 + (8 + (4 + 4 * toks.length))) := by omega
  rw [h1, readBytes_add, readBytes_add, readBytes_add, readBytes_add]
  simp only [List.append_assoc]
  have hA4 : respBuf + BitVec.ofNat 64 4 = respBuf + 4#64 := rfl
  have hA8 : respBuf + 4#64 + BitVec.ofNat 64 4 = respBuf + 8#64 := by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat_eq]
  have hA16 : respBuf + 8#64 + BitVec.ofNat 64 8 = respBuf + 16#64 := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_add_ofNat_eq]
  have hA20 : respBuf + 16#64 + BitVec.ofNat 64 4 = respBuf + BitVec.ofNat 64 20 := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bv64_add_ofNat_eq]
  rw [readBytes4_eq_encodeU32LE m respBuf TAG_DECODE_TOKENS h0,
      hA4, readBytes4_eq_encodeU32LE m (respBuf + 4#64) 0 h4,
      hA8, readBytes8_eq_encodeU64LE m (respBuf + 8#64) reqId h8,
      hA16, readBytes4_eq_encodeU32LE m (respBuf + 16#64) toks.length.toUInt32 h16,
      hA20, readBytes_u32List_eq toks (fun i hi => by
        rw [bv64_add_ofNat_eq]; exact hToks i hi)]

-- ============================================================================
-- 2. Pass 1 Loops: `dec_clear_seen` (`297..301`) & `dec_val_slots_loop` (`307..317`)
-- ============================================================================

theorem dec_clear_seen_run {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    (rem : Nat) :
    ∀ {idx : Nat} {s : VaneState} {tr : List VaneEffect},
      idx + rem = spec.maxSlots →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 297 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.mem.canWrite (llmBssAddr P.L P.L.bundle.bss.seenSlotsOff) spec.maxSlots = true →
      s.cpu.readReg64 .x10 = llmBssAddr P.L (P.L.bundle.bss.seenSlotsOff + idx) →
      s.cpu.readReg64 .x11 = BitVec.ofNat 64 rem →
      (∀ k < idx, s.cpu.mem.read8 (llmBssAddr P.L (P.L.bundle.bss.seenSlotsOff + k)) = 0#8) →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = pcAt 302 →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ k < spec.maxSlots, s'.cpu.mem.read8 (llmBssAddr P.L (P.L.bundle.bss.seenSlotsOff + k)) = 0#8) →
        (∀ a, (∀ k < spec.maxSlots, a ≠ llmBssAddr P.L (P.L.bundle.bss.seenSlotsOff + k)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hMaxLt := specValid_maxSlotsLt P.specValid
  have hSeenGe := P.L.bssBounds.seenSlots_ge
  have hReqGe := P.L.bssBounds.reqBuf_ge_decode
  have hTIV : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl
  induction rem with
  | zero =>
    intro idx s tr hEq hrun hpc hcode _ _ hx11 hZero hcont
    refine ls_cbz_true 297 302 .x11 0x14#64 hrun hpc hcode hx11 ?_
    exact hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _) (fun k hk => hZero k (by omega))
      (fun _ _ => rfl) rfl rfl (fun _ _ _ => rfl)
  | succ rem' ih =>
    intro idx s tr hEq hrun hpc hcode hcw hx10 hx11 hZero hcont
    have hNe0 : BitVec.ofNat 64 (rem' + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this
    have hcw1 : s.cpu.mem.canWrite (llmBssAddr P.L (P.L.bundle.bss.seenSlotsOff + idx)) 1 = true := by
      have h1 := canWrite_split_add (m := s.cpu.mem) (addr := llmBssAddr P.L P.L.bundle.bss.seenSlotsOff)
        (a := idx) (b := rem' + 1) (by rw [hEq]; exact hcw)
      have h2 := canWrite_split_add (m := s.cpu.mem) (addr := llmBssAddr P.L P.L.bundle.bss.seenSlotsOff + BitVec.ofNat 64 idx)
        (a := 1) (b := rem') (by rw [show 1 + rem' = rem' + 1 by omega]; exact h1.2)
      rw [llmBssAddr_add] at h2; exact h2.1
    refine ls_cbz_false 297 .x11 0x14#64 hrun hpc hcode (by rw [hx11]; exact hNe0) ?_
    refine ls_strb 298 .xzr .x10 0#64 (llmBssAddr P.L (P.L.bundle.bss.seenSlotsOff + idx)) 0#8
      (by simp [hrun]) rfl hcode (by simp [hx10]) rfl hcw1 ?_
    have hf1 := memFramePreserved_write8 (m := s.cpu.mem) (addr := llmBssAddr P.L (P.L.bundle.bss.seenSlotsOff + idx)) 0#8 hcw1
    have hcode1 := hf1.codeLoaded hcode
    refine ls_addImm 299 .x10 .x10 1#12 false (llmBssAddr P.L (P.L.bundle.bss.seenSlotsOff + (idx + 1)))
      (by simp [hrun]) rfl hcode1
      (by simp [hx10, show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl, llmBssAddr_add, Nat.add_assoc]) ?_
    refine ls_subImm 300 .x11 .x11 1#12 false (BitVec.ofNat 64 rem')
      (by simp [hrun]) rfl hcode1
      (by simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr,
            show (11#5 == 31#5) = false by decide, show (11#5 == 10#5) = false by decide,
            Bool.false_eq_true, ↓reduceIte, hx11, show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
              Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64),
              Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : rem' < 2 ^ 64)]
          omega) ?_
    refine ls_b 301 297 0xfffffffffffffff0#64 (by simp [hrun]) rfl hcode1 ?_
    apply srv_with_state; intro s1 hs1
    have h1_mem : s1.cpu.mem = s.cpu.mem.write8 (llmBssAddr P.L (P.L.bundle.bss.seenSlotsOff + idx)) 0#8 := by
      rw [hs1]; rfl
    refine ih (idx := idx + 1) (s := s1) (by omega)
      (by rw [hs1]; simp [hrun]) (by rw [hs1]; rfl) (h1_mem ▸ hcode1)
      (by rw [h1_mem]; exact hf1.canWrite hcw)
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (fun k hk => by
        rw [h1_mem]
        by_cases hki : k = idx
        · subst hki; exact write8_read8_self _ _ _
        · rw [write8_read8_ne _ (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
          exact hZero k (by omega)) ?_
    intro s' hrun' hpc' hf' hZ' hOut' hos' hdev' hreg'
    refine hcont s' hrun' hpc' (hf1.trans (h1_mem ▸ hf')) hZ'
      (fun a ha => by
        rw [hOut' a ha, h1_mem, write8_read8_ne _ (ha idx (by omega))])
      (hos'.trans (by rw [hs1]; rfl)) (hdev'.trans (by rw [hs1])) ?_
    intro r h10 h11
    rw [hreg' r h10 h11, hs1]
    by_cases h31 : r = 31#5
    · subst h31; rfl
    · simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_gpr,
        beq_false_of_ne h31, beq_false_of_ne h11, beq_false_of_ne h10, Bool.false_eq_true, ↓reduceIte]

set_option maxHeartbeats 800000 in
theorem dec_val_slots_loop_run {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {items : List DecodeBatchItem}
    (hLenLe : items.length ≤ spec.maxSlots)
    (rem : Nat) :
    ∀ {idx : Nat} {seen : List UInt32} {s : VaneState} {tr : List VaneEffect}
      (hEq : idx + rem = items.length),
      (∀ k (hk : k < idx), (items[k]'(by omega)).kvSlot ∈ seen) →
      (∀ x ∈ seen, ∃ k, ∃ hk : k < idx, (items[k]'(by omega)).kvSlot = x) →
      (∀ k (hk : k < idx), (items[k]'(by omega)).kvSlot.toNat < spec.maxSlots) →
      (∀ i j (hi : i < idx) (hj : j < idx), i < j →
        (items[i]'(by omega)).kvSlot ≠ (items[j]'(by omega)).kvSlot) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 307 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.mem.canRead (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32)) (16 * items.length) = true →
      s.cpu.mem.canRead (llmBssAddr P.L P.L.bundle.bss.seenSlotsOff) spec.maxSlots = true →
      s.cpu.mem.canWrite (llmBssAddr P.L P.L.bundle.bss.seenSlotsOff) spec.maxSlots = true →
      (∀ i (hi : i < items.length),
        s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i)) = (items[i]'hi).kvSlot.toBitVec) →
      (∀ k < spec.maxSlots,
        s.cpu.mem.read8 (llmBssAddr P.L (P.L.bundle.bss.seenSlotsOff + k)) =
          if seen.any (fun x => x.toNat == k) then 1#8 else 0#8) →
      s.cpu.readReg64 .x10 = llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * idx) →
      s.cpu.readReg64 .x11 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 .x12 = BitVec.ofNat 64 spec.maxSlots →
      s.cpu.readReg64 .x13 = llmBssAddr P.L P.L.bundle.bss.seenSlotsOff →
      s.cpu.readReg64 .x14 = 1#64 →
      (∀ s',
        s'.cpu.status = .Running →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ a, (∀ k < spec.maxSlots, a ≠ llmBssAddr P.L (P.L.bundle.bss.seenSlotsOff + k)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, (r = 9#5 ∨ 19 ≤ r.toNat ∧ r.toNat ≤ 28) →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        (if (items.any (fun it => decide (it.kvSlot.toNat ≥ spec.maxSlots))) || !hasDistinctDecodeSlots items then
          s'.cpu.pc = pcAt 489
         else
          s'.cpu.pc = pcAt 318 ∧
          (∀ i (hi : i < items.length), (items[i]'hi).kvSlot.toNat < spec.maxSlots) ∧
          hasDistinctDecodeSlots items = true) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hMaxLt := specValid_maxSlotsLt P.specValid
  have hSeenGe := P.L.bssBounds.seenSlots_ge
  have hReqGe := P.L.bssBounds.reqBuf_ge_decode
  have hTIV : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl
  have hZextU32 : ∀ x : UInt32, x.toBitVec.zeroExtend 64 = BitVec.ofNat 64 x.toNat := fun x => by
    apply BitVec.eq_of_toNat_eq
    have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]
  induction rem with
  | zero =>
    intro idx seen s tr hEq _ _ hPrevLt hPrevDist hrun hpc hcode _ _ _ _ _ _ hx11 _ _ _ hcont
    have hIdxEq : idx = items.length := by omega
    subst hIdxEq
    have hNoGe : items.any (fun it => decide (it.kvSlot.toNat ≥ spec.maxSlots)) = false := by
      cases hb : items.any (fun it => decide (it.kvSlot.toNat ≥ spec.maxSlots)) with
      | false => rfl
      | true =>
        rcases List.any_eq_true.mp hb with ⟨it, hmem, hge⟩
        rcases List.getElem_of_mem hmem with ⟨k, hk, rfl⟩
        have := hPrevLt k hk; simp at hge; omega
    have hDist : hasDistinctDecodeSlots items = true := (hasDistinctDecodeSlots_iff items).mpr hPrevDist
    refine ls_cbz_true 307 318 .x11 0x2c#64 hrun hpc hcode hx11 ?_
    exact hcont _ (by simp [hrun]) (MemFramePreserved.refl _) (fun _ _ => rfl) rfl rfl (fun _ _ => rfl)
      (by simp [hNoGe, hDist]; exact hPrevLt)
  | succ rem' ih =>
    intro idx seen s tr hEq hInSeen hSeenIn hPrevLt hPrevDist hrun hpc hcode hcrReq hcrSeen hcwSeen
      hSlots hSeenMem hx10 hx11 hx12 hx13 hx14 hcont
    have hIdxLt : idx < items.length := by omega
    let it := items[idx]'hIdxLt
    have hNe0 : BitVec.ofNat 64 (rem' + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this
    have hcrSlot : s.cpu.mem.canRead (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * idx)) 4 = true := by
      have h := canRead_sub4 hcrReq (off := 16 * idx) (by omega)
      rwa [llmBssAddr_add] at h
    refine ls_cbz_false 307 .x11 0x2c#64 hrun hpc hcode (by rw [hx11]; exact hNe0) ?_
    refine ls_ldr32 308 .x0 .x10 0#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * idx))
      it.kvSlot.toBitVec (by simp [hrun]) rfl hcode (by simp [hx10]) hcrSlot (hSlots idx hIdxLt) ?_
    refine ls_cmpReg 309 .x0 .x12 (by simp [hrun]) rfl hcode ?_
    by_cases hGe : spec.maxSlots ≤ it.kvSlot.toNat
    · have hCondT : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 it.kvSlot.toNat) (~~~BitVec.ofNat 64 spec.maxSlots) true).2 = true := by
        rw [(condHolds_after_cmp64 _ _).2.2.1]
        have hxLt : it.kvSlot.toNat < 2 ^ 64 := Nat.lt_trans it.kvSlot.toBitVec.isLt (by decide)
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxLt, Nat.mod_eq_of_lt (by omega)]
        simp [hGe]
      have hAnyT : items.any (fun x => decide (x.kvSlot.toNat ≥ spec.maxSlots)) = true :=
        List.any_eq_true.mpr ⟨it, List.getElem_mem hIdxLt, by simp [hGe]⟩
      refine ls_bCond_true 310 489 .CS 0x2cc#64 (by simp [hrun]) rfl hcode
        (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
              show (0#5 == 31#5) = false by decide, show (12#5 == 31#5) = false by decide,
              show (12#5 == 0#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
              hZextU32, hx12]; exact hCondT) ?_
      refine hcont _ (by simp [hrun]) (MemFramePreserved.refl _) (fun _ _ => rfl) rfl rfl ?_
        (by simp [hAnyT])
      intro r hr
      have hne0 : r ≠ 0#5 := by
        rcases hr with rfl | ⟨h1, _⟩
        · decide
        · intro h; subst h; simp at h1
      have hne31 : r ≠ 31#5 := by
        rcases hr with rfl | ⟨_, h2⟩
        · decide
        · intro h; subst h; simp at h2
      simp [readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hne0]
    · have hLt : it.kvSlot.toNat < spec.maxSlots := by omega
      have hCondF : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 it.kvSlot.toNat) (~~~BitVec.ofNat 64 spec.maxSlots) true).2 = false := by
        rw [(condHolds_after_cmp64 _ _).2.2.1]
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        simp [show ¬(spec.maxSlots ≤ it.kvSlot.toNat) by omega]
      refine ls_bCond_false 310 .CS 0x2cc#64 (by simp [hrun]) rfl hcode
        (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
              show (0#5 == 31#5) = false by decide, show (12#5 == 31#5) = false by decide,
              show (12#5 == 0#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
              hZextU32, hx12]; exact hCondF) ?_
      have hcrB : s.cpu.mem.canRead (llmBssAddr P.L (P.L.bundle.bss.seenSlotsOff + it.kvSlot.toNat)) 1 = true := by
        have h1 := canRead_split_add (m := s.cpu.mem) (addr := llmBssAddr P.L P.L.bundle.bss.seenSlotsOff)
          (a := it.kvSlot.toNat) (b := spec.maxSlots - it.kvSlot.toNat)
          (by rw [Nat.add_sub_of_le (by omega)]; exact hcrSeen)
        have h2 := canRead_split_add (m := s.cpu.mem) (addr := llmBssAddr P.L P.L.bundle.bss.seenSlotsOff + BitVec.ofNat 64 it.kvSlot.toNat)
          (a := 1) (b := spec.maxSlots - it.kvSlot.toNat - 1)
          (by rw [show 1 + (spec.maxSlots - it.kvSlot.toNat - 1) = spec.maxSlots - it.kvSlot.toNat by omega]; exact h1.2)
        rw [llmBssAddr_add] at h2; exact h2.1
      have hcwB : s.cpu.mem.canWrite (llmBssAddr P.L (P.L.bundle.bss.seenSlotsOff + it.kvSlot.toNat)) 1 = true := by
        have h1 := canWrite_split_add (m := s.cpu.mem) (addr := llmBssAddr P.L P.L.bundle.bss.seenSlotsOff)
          (a := it.kvSlot.toNat) (b := spec.maxSlots - it.kvSlot.toNat)
          (by rw [Nat.add_sub_of_le (by omega)]; exact hcwSeen)
        have h2 := canWrite_split_add (m := s.cpu.mem) (addr := llmBssAddr P.L P.L.bundle.bss.seenSlotsOff + BitVec.ofNat 64 it.kvSlot.toNat)
          (a := 1) (b := spec.maxSlots - it.kvSlot.toNat - 1)
          (by rw [show 1 + (spec.maxSlots - it.kvSlot.toNat - 1) = spec.maxSlots - it.kvSlot.toNat by omega]; exact h1.2)
        rw [llmBssAddr_add] at h2; exact h2.1
      refine ls_addRegLsl 311 .x1 .x13 .x0 0 (llmBssAddr P.L (P.L.bundle.bss.seenSlotsOff + it.kvSlot.toNat))
        (by simp [hrun]) rfl hcode
        (by simp [readReg64_writeReg64_gpr, hx13, hZextU32, BitVec.shiftLeft_zero, llmBssAddr_add]) ?_
      cases hAny : seen.any (fun x => x.toNat == it.kvSlot.toNat) with
      | true =>
        rcases List.any_eq_true.mp hAny with ⟨x0, hx0Mem, hx0Eq⟩
        rcases hSeenIn x0 hx0Mem with ⟨j, hj, hjEq⟩
        have hEqU32 : x0 = it.kvSlot := by
          apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
          exact (by simpa using hx0Eq : x0.toNat = it.kvSlot.toNat)
        rw [hEqU32] at hjEq
        have hDistF : hasDistinctDecodeSlots items = false := by
          unfold hasDistinctDecodeSlots
          exact hasDistinctU32Aux_drop_false (seen := []) (xs := items.map (·.kvSlot)) idx (by simp [hIdxLt])
            (Or.inr ⟨j, hj, by simpa [it] using hjEq⟩)
        refine ls_ldrb 312 .x2 .x1 0#64 (llmBssAddr P.L (P.L.bundle.bss.seenSlotsOff + it.kvSlot.toNat)) 1#8
          (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr]) hcrB
          (by change s.cpu.mem.read8 _ = _; rw [hSeenMem it.kvSlot.toNat hLt, hAny]; rfl) ?_
        refine ls_cbnz_true 313 489 .x2 0x2c0#64 (by simp [hrun]) rfl hcode
          (by simp [readReg64_writeReg64_gpr]) ?_
        refine hcont _ (by simp [hrun]) (MemFramePreserved.refl _) (fun _ _ => rfl) rfl rfl ?_
          (by simp [hDistF])
        intro r hr
        have hne : ∀ k < 3, r ≠ BitVec.ofNat 5 k := fun k hk heq => by
          rcases hr with rfl | ⟨h1, _⟩
          · have := congrArg BitVec.toNat heq; simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
          · subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; omega
        have hne31 : r ≠ 31#5 := by
          rcases hr with rfl | ⟨_, h2⟩
          · decide
          · intro h; subst h; simp at h2
        simp [readReg64_writeReg64_gpr, beq_false_of_ne hne31,
          beq_false_of_ne (hne 2 (by omega)), beq_false_of_ne (hne 1 (by omega)), beq_false_of_ne (hne 0 (by omega))]
      | false =>
        have hNotSeen : it.kvSlot ∉ seen := by
          intro hm
          have : seen.any (fun x => x.toNat == it.kvSlot.toNat) = true :=
            List.any_eq_true.mpr ⟨it.kvSlot, hm, by simp⟩
          rw [this] at hAny; cases hAny
        refine ls_ldrb 312 .x2 .x1 0#64 (llmBssAddr P.L (P.L.bundle.bss.seenSlotsOff + it.kvSlot.toNat)) 0#8
          (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr]) hcrB
          (by change s.cpu.mem.read8 _ = _; rw [hSeenMem it.kvSlot.toNat hLt, hAny]; rfl) ?_
        refine ls_cbnz_false 313 .x2 0x2c0#64 (by simp [hrun]) rfl hcode
          (by simp [readReg64_writeReg64_gpr]) ?_
        refine ls_strb 314 .x14 .x1 0#64 (llmBssAddr P.L (P.L.bundle.bss.seenSlotsOff + it.kvSlot.toNat)) 1#8
          (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr])
          (by simp [readReg64_writeReg64_gpr, hx14]) hcwB ?_
        have hf1 := memFramePreserved_write8 (m := s.cpu.mem)
          (addr := llmBssAddr P.L (P.L.bundle.bss.seenSlotsOff + it.kvSlot.toNat)) 1#8 hcwB
        have hcode1 := hf1.codeLoaded hcode
        refine ls_addImm 315 .x10 .x10 16#12 false (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * (idx + 1)))
          (by simp [hrun]) rfl hcode1
          (by simp only [setPC_readReg64, setMem_readReg64, setPState_readReg64, readReg64_writeReg64_gpr,
                show (10#5 == 31#5) = false by decide, show (10#5 == 2#5) = false by decide,
                show (10#5 == 1#5) = false by decide, show (10#5 == 0#5) = false by decide,
                Bool.false_eq_true, ↓reduceIte, hx10, show BitVec.zeroExtend 64 16#12 = BitVec.ofNat 64 16 from rfl,
                llmBssAddr_add]
              exact congrArg (llmBssAddr P.L) (by omega)) ?_
        refine ls_subImm 316 .x11 .x11 1#12 false (BitVec.ofNat 64 rem')
          (by simp [hrun]) rfl hcode1
          (by simp only [setPC_readReg64, setMem_readReg64, setPState_readReg64, readReg64_writeReg64_gpr,
                show (11#5 == 31#5) = false by decide, show (11#5 == 10#5) = false by decide,
                show (11#5 == 2#5) = false by decide, show (11#5 == 1#5) = false by decide,
                show (11#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hx11,
                show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
              apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : rem' < 2 ^ 64)]
              omega) ?_
        refine ls_b 317 307 0xffffffffffffffd8#64 (by simp [hrun]) rfl hcode1 ?_
        apply srv_with_state; intro s1 hs1
        have h1_mem : s1.cpu.mem = s.cpu.mem.write8 (llmBssAddr P.L (P.L.bundle.bss.seenSlotsOff + it.kvSlot.toNat)) 1#8 := by
          rw [hs1]; rfl
        refine ih (idx := idx + 1) (seen := it.kvSlot :: seen) (s := s1) (by omega)
          (fun k hk => by
            by_cases hki : k = idx
            · subst hki; exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hInSeen k (by omega)))
          (fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hxm
            · exact ⟨idx, by omega, rfl⟩
            · rcases hSeenIn x hxm with ⟨k, hk, hkx⟩; exact ⟨k, by omega, hkx⟩)
          (fun k hk => by
            by_cases hki : k = idx
            · subst hki; exact hLt
            · exact hPrevLt k (by omega))
          (fun i j hi hj hlt => by
            by_cases hji : j = idx
            · subst hji; intro heq; exact hNotSeen (heq ▸ hInSeen i (by omega))
            · exact hPrevDist i j (by omega) (by omega) hlt)
          (by rw [hs1]; simp [hrun]) (by rw [hs1]; rfl) (h1_mem ▸ hcode1)
          (by rw [h1_mem]; exact hf1.canRead hcrReq)
          (by rw [h1_mem]; exact hf1.canRead hcrSeen)
          (by rw [h1_mem]; exact hf1.canWrite hcwSeen)
          (fun i hi => by
            rw [h1_mem, ← hSlots i hi]
            refine read32_eq_of_read8 fun b hb => ?_
            rw [llmBssAddr_add, write8_read8_ne _ (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))])
          (fun k hk => by
            rw [h1_mem]
            by_cases hks : k = it.kvSlot.toNat
            · subst hks; rw [write8_read8_self]; simp
            · rw [write8_read8_ne _ (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)), hSeenMem k hk]
              simp [show (it.kvSlot.toNat == k) = false by exact beq_false_of_ne (Ne.symm hks)])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx12])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx13])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx14]) ?_
        intro s' hrun' hf' hOut' hos' hdev' hreg' hRes'
        refine hcont s' hrun' (hf1.trans (h1_mem ▸ hf'))
          (fun a ha => by rw [hOut' a ha, h1_mem, write8_read8_ne _ (ha it.kvSlot.toNat hLt)])
          (hos'.trans (by rw [hs1]; rfl)) (hdev'.trans (by rw [hs1])) ?_ hRes'
        intro r hr
        rw [hreg' r hr, hs1]
        have hne : ∀ k, (k < 3 ∨ k = 10 ∨ k = 11) → r ≠ BitVec.ofNat 5 k := fun k hk heq => by
          rcases hr with rfl | ⟨h1, _⟩
          · have := congrArg BitVec.toNat heq
            rcases hk with h | rfl | rfl
            · simp [Nat.mod_eq_of_lt (by omega : k < 32)] at this; omega
            · simp at this
            · simp at this
          · subst heq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; omega
        have hne31 : r ≠ 31#5 := by
          rcases hr with rfl | ⟨_, h2⟩
          · decide
          · intro h; subst h; simp at h2
        simp [readReg64_writeReg64_gpr, beq_false_of_ne hne31,
          beq_false_of_ne (hne 11 (by omega)), beq_false_of_ne (hne 10 (by omega)),
          beq_false_of_ne (hne 2 (by omega)), beq_false_of_ne (hne 1 (by omega)), beq_false_of_ne (hne 0 (by omega))]

-- ============================================================================
-- 3. Pass 2 Loop: `dec_val_pos_loop` (`323..340` → `341` / `491`)
-- ============================================================================

set_option maxHeartbeats 800000 in
theorem dec_val_pos_loop_run {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {σ : LlmServerState} {items : List DecodeBatchItem}
    (hLenLe : items.length ≤ spec.maxSlots)
    (hSlotsSz : σ.slots.size = spec.maxSlots)
    (hSlotsPosLe : ∀ k (hk : k < spec.maxSlots), (σ.slots[k]'(hSlotsSz.symm ▸ hk)).pos ≤ spec.ctxLen)
    (hAllSlotsLt : ∀ i (hi : i < items.length), (items[i]'hi).kvSlot.toNat < spec.maxSlots)
    (rem : Nat) :
    ∀ {idx : Nat} {s : VaneState} {tr : List VaneEffect},
      idx + rem = items.length →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 323 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.mem.canRead (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32)) (16 * items.length) = true →
      (∀ k < spec.maxSlots, s.cpu.mem.canRead (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * k)) 8 = true) →
      (∀ k (hk : k < spec.maxSlots),
        s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * k)) =
          BitVec.ofNat 64 (σ.slots[k]'(hSlotsSz.symm ▸ hk)).pos) →
      (∀ i (hi : i < items.length),
        s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i)) = (items[i]'hi).kvSlot.toBitVec ∧
        s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 4)) = (items[i]'hi).pos.toBitVec ∧
        s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 8)) = (items[i]'hi).token.toBitVec ∧
        s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 12)) = (items[i]'hi).flags.toBitVec) →
      s.cpu.readReg64 .x10 = llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * idx) →
      s.cpu.readReg64 .x11 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 .x12 = llmBssAddr P.L P.L.bundle.bss.slotPosOff →
      s.cpu.readReg64 .x13 = BitVec.ofNat 64 spec.ctxLen →
      s.cpu.readReg64 .x14 = BitVec.ofNat 64 spec.vocabSize →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.mem = s.cpu.mem →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        (if decodeBatchItemsPosOk spec σ (items.drop idx) then
          s'.cpu.pc = pcAt 341
         else
          s'.cpu.pc = pcAt 491) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hMaxLt := specValid_maxSlotsLt P.specValid
  have hCtxLt := specValid_ctxLt P.specValid
  have hVocLt := specValid_vocabLt P.specValid
  have hTIV : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl
  have hZextU32 : ∀ x : UInt32, x.toBitVec.zeroExtend 64 = BitVec.ofNat 64 x.toNat := fun x => by
    apply BitVec.eq_of_toNat_eq
    have hx : x.toNat < 2 ^ 32 := x.toBitVec.isLt
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]
  induction rem with
  | zero =>
    intro idx s tr hEq hrun hpc hcode _ _ _ _ _ hx11 _ _ _ hcont
    have hDrop : items.drop idx = [] := List.drop_eq_nil_iff.mpr (by omega)
    refine ls_cbz_true 323 341 .x11 0x48#64 hrun hpc hcode hx11 ?_
    exact hcont _ (by simp [hrun]) rfl rfl rfl (fun _ _ _ => rfl) (by simp [hDrop, decodeBatchItemsPosOk])
  | succ rem' ih =>
    intro idx s tr hEq hrun hpc hcode hcrReq hcrPos hSlotPos hItems hx10 hx11 hx12 hx13 hx14 hcont
    have hIdxLt : idx < items.length := by omega
    let it := items[idx]'hIdxLt
    have hSlotLt : it.kvSlot.toNat < spec.maxSlots := hAllSlotsLt idx hIdxLt
    let sl := σ.slots[it.kvSlot.toNat]'(hSlotsSz.symm ▸ hSlotLt)
    have hDropCons : items.drop idx = it :: items.drop (idx + 1) := by
      rw [List.drop_eq_getElem_cons hIdxLt]
    have hGetSlot : σ.getSlot? it.kvSlot.toNat = some sl := by
      unfold LlmServerState.getSlot?
      rw [Array.getElem?_eq_getElem (hSlotsSz.symm ▸ hSlotLt)]
    have hNe0 : BitVec.ofNat 64 (rem' + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; simp at this
    have hSlotShl3 : (BitVec.ofNat 64 it.kvSlot.toNat) <<< 3 = BitVec.ofNat 64 (8 * it.kvSlot.toNat) :=
      bv64_shl_nat (by omega)
    have hItMem := hItems idx hIdxLt
    have hcr0 : s.cpu.mem.canRead (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * idx)) 4 = true := by
      have h := canRead_sub4 hcrReq (off := 16 * idx) (by omega); rwa [llmBssAddr_add] at h
    have hcr4 : s.cpu.mem.canRead (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * idx + 4)) 4 = true := by
      have h := canRead_sub4 hcrReq (off := 16 * idx + 4) (by omega); rwa [llmBssAddr_add, ← Nat.add_assoc] at h
    have hcr8 : s.cpu.mem.canRead (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * idx + 8)) 4 = true := by
      have h := canRead_sub4 hcrReq (off := 16 * idx + 8) (by omega); rwa [llmBssAddr_add, ← Nat.add_assoc] at h
    have hcr12 : s.cpu.mem.canRead (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * idx + 12)) 4 = true := by
      have h := canRead_sub4 hcrReq (off := 16 * idx + 12) (by omega); rwa [llmBssAddr_add, ← Nat.add_assoc] at h
    have hRegPres5 : ∀ (r : BitVec 5), 19 ≤ r.toNat → r.toNat ≤ 28 →
        r ≠ 0#5 ∧ r ≠ 1#5 ∧ r ≠ 2#5 ∧ r ≠ 3#5 ∧ r ≠ 4#5 ∧ r ≠ 10#5 ∧ r ≠ 11#5 ∧ r ≠ 31#5 := fun r h1 h2 => by
      have hne := reg_ne_of_range (by omega) h2
      exact ⟨hne 0 (Or.inl (by omega)) (by omega), hne 1 (Or.inl (by omega)) (by omega),
        hne 2 (Or.inl (by omega)) (by omega), hne 3 (Or.inl (by omega)) (by omega),
        hne 4 (Or.inl (by omega)) (by omega), hne 10 (Or.inl (by omega)) (by omega),
        hne 11 (Or.inl (by omega)) (by omega), hne 31 (Or.inr (by omega)) (by omega)⟩
    refine ls_cbz_false 323 .x11 0x48#64 hrun hpc hcode (by rw [hx11]; exact hNe0) ?_
    refine ls_ldr32 324 .x0 .x10 0#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * idx)) it.kvSlot.toBitVec
      (by simp [hrun]) rfl hcode (by simp [hx10]) hcr0 hItMem.1 ?_
    refine ls_ldr32 325 .x1 .x10 4#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * idx + 4)) it.pos.toBitVec
      (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx10, llmBssAddr_add])
      hcr4 hItMem.2.1 ?_
    refine ls_ldr32 326 .x2 .x10 8#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * idx + 8)) it.token.toBitVec
      (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx10, llmBssAddr_add])
      hcr8 hItMem.2.2.1 ?_
    refine ls_ldr32 327 .x3 .x10 12#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * idx + 12)) it.flags.toBitVec
      (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx10, llmBssAddr_add])
      hcr12 hItMem.2.2.2 ?_
    refine ls_addRegLsl 328 .x4 .x12 .x0 3 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * it.kvSlot.toNat))
      (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx12, hZextU32, hSlotShl3, llmBssAddr_add]) ?_
    refine ls_ldr64 329 .x4 .x4 0#64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * it.kvSlot.toNat))
      (BitVec.ofNat 64 sl.pos) (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr])
      (hcrPos _ hSlotLt) (hSlotPos _ hSlotLt) ?_
    refine ls_cmpReg 330 .x1 .x4 (by simp [hrun]) rfl hcode ?_
    have hPP : POS_POISONED.toNat = 2 ^ 32 - 1 := rfl
    have hPosU32 : it.pos.toNat < 2 ^ 32 := it.pos.toBitVec.isLt
    have hTokU32 : it.token.toNat < 2 ^ 32 := it.token.toBitVec.isLt
    -- Check 1: `pos == sl.pos`
    by_cases hPosEq : it.pos.toNat = sl.pos
    · have hCondNE : ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 it.pos.toNat) (~~~BitVec.ofNat 64 sl.pos) true).2 = false := by
        rw [(condHolds_after_cmp64 _ _).2.1, hPosEq]; simp
      refine ls_bCond_false 331 .NE 0x280#64 (by simp [hrun]) rfl hcode
        (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
              show (1#5 == 31#5) = false by decide, show (4#5 == 31#5) = false by decide,
              show (1#5 == 4#5) = false by decide, show (1#5 == 3#5) = false by decide,
              show (1#5 == 2#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
              hZextU32]; exact hCondNE) ?_
      refine ls_cmpReg 332 .x1 .x13 (by simp [hrun]) rfl hcode ?_
      -- Check 2: `pos < ctxLen`
      by_cases hPosLt : it.pos.toNat < spec.ctxLen
      · have hCondCS2 : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 it.pos.toNat) (~~~BitVec.ofNat 64 spec.ctxLen) true).2 = false := by
          rw [(condHolds_after_cmp64 _ _).2.2.1]
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          simp [show ¬(spec.ctxLen ≤ it.pos.toNat) by omega]
        refine ls_bCond_false 333 .CS 0x278#64 (by simp [hrun]) rfl hcode
          (by simp only [setPC_pstate, setPState_pstate, setPState_readReg64, setPC_readReg64, readReg64_writeReg64_gpr,
                show (1#5 == 31#5) = false by decide, show (13#5 == 31#5) = false by decide,
                show (1#5 == 4#5) = false by decide, show (1#5 == 3#5) = false by decide,
                show (1#5 == 2#5) = false by decide, show (13#5 == 4#5) = false by decide,
                show (13#5 == 3#5) = false by decide, show (13#5 == 2#5) = false by decide,
                show (13#5 == 1#5) = false by decide, show (13#5 == 0#5) = false by decide,
                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hZextU32, hx13]; exact hCondCS2) ?_
        refine ls_cmpReg 334 .x2 .x14 (by simp [hrun]) rfl hcode ?_
        -- Check 3: `token < vocabSize`
        by_cases hTokLt : it.token.toNat < spec.vocabSize
        · have hCondCS3 : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 it.token.toNat) (~~~BitVec.ofNat 64 spec.vocabSize) true).2 = false := by
            rw [(condHolds_after_cmp64 _ _).2.2.1]
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            simp [show ¬(spec.vocabSize ≤ it.token.toNat) by omega]
          refine ls_bCond_false 335 .CS 0x270#64 (by simp [hrun]) rfl hcode
            (by simp only [setPC_pstate, setPState_pstate, setPState_readReg64, setPC_readReg64, readReg64_writeReg64_gpr,
                  show (2#5 == 31#5) = false by decide, show (14#5 == 31#5) = false by decide,
                  show (2#5 == 4#5) = false by decide, show (2#5 == 3#5) = false by decide,
                  show (14#5 == 4#5) = false by decide, show (14#5 == 3#5) = false by decide,
                  show (14#5 == 2#5) = false by decide, show (14#5 == 1#5) = false by decide,
                  show (14#5 == 0#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                  hZextU32, hx14]; exact hCondCS3) ?_
          refine ls_cmpImm 336 .x3 1#12 false (by simp [hrun]) rfl hcode ?_
          -- Check 4: `flags ≤ 1`
          by_cases hFlgLe : it.flags.toNat ≤ 1
          · have hCondHI4 : ConditionHolds .HI (AddWithCarry64 (BitVec.ofNat 64 it.flags.toNat) (~~~1#64) true).2 = false := by
              rw [condHolds_hi_after_cmp64]
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              simp [show ¬(1 < it.flags.toNat) by omega]
            refine ls_bCond_false 337 .HI 0x268#64 (by simp [hrun]) rfl hcode
              (by simp only [setPC_pstate, setPState_pstate, setPState_readReg64, setPC_readReg64, readReg64_writeReg64_gpr,
                    show (3#5 == 31#5) = false by decide, show (3#5 == 4#5) = false by decide,
                    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                    show BitVec.zeroExtend 64 1#12 = 1#64 from rfl, hZextU32]; exact hCondHI4) ?_
            refine ls_addImm 338 .x10 .x10 16#12 false (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * (idx + 1)))
              (by simp [hrun]) rfl hcode
              (by simp only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr,
                    show (10#5 == 31#5) = false by decide, show (10#5 == 4#5) = false by decide,
                    show (10#5 == 3#5) = false by decide, show (10#5 == 2#5) = false by decide,
                    show (10#5 == 1#5) = false by decide, show (10#5 == 0#5) = false by decide,
                    Bool.false_eq_true, ↓reduceIte, hx10, show BitVec.zeroExtend 64 16#12 = BitVec.ofNat 64 16 from rfl,
                    llmBssAddr_add]
                  exact congrArg (llmBssAddr P.L) (by omega)) ?_
            refine ls_subImm 339 .x11 .x11 1#12 false (BitVec.ofNat 64 rem')
              (by simp [hrun]) rfl hcode
              (by simp only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr,
                    show (11#5 == 31#5) = false by decide, show (11#5 == 10#5) = false by decide,
                    show (11#5 == 4#5) = false by decide, show (11#5 == 3#5) = false by decide,
                    show (11#5 == 2#5) = false by decide, show (11#5 == 1#5) = false by decide,
                    show (11#5 == 0#5) = false by decide, Bool.false_eq_true, ↓reduceIte, hx11,
                    show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64),
                      Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : rem' < 2 ^ 64)]
                  omega) ?_
            refine ls_b 340 323 0xffffffffffffffbc#64 (by simp [hrun]) rfl hcode ?_
            apply srv_with_state; intro s1 hs1
            have h1_mem : s1.cpu.mem = s.cpu.mem := by rw [hs1]; rfl
            have h1_os : s1.cpu.os = s.cpu.os := by rw [hs1]; rfl
            have h1_dev : s1.dev = s.dev := by rw [hs1]
            have hOkItem : decodeBatchItemsPosOk spec σ (items.drop idx) = decodeBatchItemsPosOk spec σ (items.drop (idx + 1)) := by
              rw [hDropCons, decodeBatchItemsPosOk, hGetSlot]
              simp [hPosEq, show sl.pos < spec.ctxLen by omega, hTokLt, (u32_flags_mask_zero_iff it.flags).mpr hFlgLe]
            refine ih (idx := idx + 1) (s := s1) (by omega) (by rw [hs1]; simp [hrun]) (by rw [hs1]; rfl)
              (h1_mem ▸ hcode) (h1_mem ▸ hcrReq) (fun k hk => h1_mem ▸ hcrPos k hk)
              (fun k hk => h1_mem ▸ hSlotPos k hk) (fun i hi => h1_mem ▸ hItems i hi)
              (by rw [hs1]; simp [readReg64_writeReg64_gpr])
              (by rw [hs1]; simp [readReg64_writeReg64_gpr])
              (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx12])
              (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx13])
              (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx14]) ?_
            intro s' hrun' hmem' hos' hdev' hreg' hRes'
            refine hcont s' hrun' (hmem'.trans h1_mem) (hos'.trans h1_os) (hdev'.trans h1_dev)
              (fun r hr1 hr2 => by
                rw [hreg' r hr1 hr2, hs1]
                rcases hRegPres5 r hr1 hr2 with ⟨h0, h1, h2, h3, h4, h10, h11, h31⟩
                simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h11, beq_false_of_ne h10,
                  beq_false_of_ne h4, beq_false_of_ne h3, beq_false_of_ne h2, beq_false_of_ne h1, beq_false_of_ne h0])
              (by rwa [hOkItem])
          · have hCondHI4 : ConditionHolds .HI (AddWithCarry64 (BitVec.ofNat 64 it.flags.toNat) (~~~1#64) true).2 = true := by
              rw [condHolds_hi_after_cmp64]
              have hxLt : it.flags.toNat < 2 ^ 64 := Nat.lt_trans it.flags.toBitVec.isLt (by decide)
              rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by decide : 1 < 2 ^ 64), Nat.mod_eq_of_lt hxLt]
              simp [show 1 < it.flags.toNat by omega]
            have hFailItem : decodeBatchItemsPosOk spec σ (items.drop idx) = false := by
              rw [hDropCons]; unfold decodeBatchItemsPosOk; rw [hGetSlot]
              have hF : ((it.flags &&& ~~~DECODE_FLAG_NO_LOGITS) == 0) = false := by
                cases hb : ((it.flags &&& ~~~DECODE_FLAG_NO_LOGITS) == 0) with
                | false => rfl
                | true => exact absurd ((u32_flags_mask_zero_iff it.flags).mp hb) hFlgLe
              simp [hF]
            refine ls_bCond_true 337 491 .HI 0x268#64 (by simp [hrun]) rfl hcode
              (by simp only [setPC_pstate, setPState_pstate, setPState_readReg64, setPC_readReg64, readReg64_writeReg64_gpr,
                    show (3#5 == 31#5) = false by decide, show (3#5 == 4#5) = false by decide,
                    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                    show BitVec.zeroExtend 64 1#12 = 1#64 from rfl, hZextU32]; exact hCondHI4) ?_
            refine hcont _ (by simp [hrun]) rfl rfl rfl (fun r hr1 hr2 => by
              rcases hRegPres5 r hr1 hr2 with ⟨h0, h1, h2, h3, h4, _, _, h31⟩
              simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h4, beq_false_of_ne h3,
                beq_false_of_ne h2, beq_false_of_ne h1, beq_false_of_ne h0]) (by simp [hFailItem])
        · have hCondCS3 : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 it.token.toNat) (~~~BitVec.ofNat 64 spec.vocabSize) true).2 = true := by
            rw [(condHolds_after_cmp64 _ _).2.2.1]
            have hxLt : it.token.toNat < 2 ^ 64 := Nat.lt_trans it.token.toBitVec.isLt (by decide)
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxLt, Nat.mod_eq_of_lt (by omega)]
            simp [show spec.vocabSize ≤ it.token.toNat by omega]
          have hFailItem : decodeBatchItemsPosOk spec σ (items.drop idx) = false := by
            rw [hDropCons]; unfold decodeBatchItemsPosOk; rw [hGetSlot]; simp [hTokLt]
          refine ls_bCond_true 335 491 .CS 0x270#64 (by simp [hrun]) rfl hcode
            (by simp only [setPC_pstate, setPState_pstate, setPState_readReg64, setPC_readReg64, readReg64_writeReg64_gpr,
                  show (2#5 == 31#5) = false by decide, show (14#5 == 31#5) = false by decide,
                  show (2#5 == 4#5) = false by decide, show (2#5 == 3#5) = false by decide,
                  show (14#5 == 4#5) = false by decide, show (14#5 == 3#5) = false by decide,
                  show (14#5 == 2#5) = false by decide, show (14#5 == 1#5) = false by decide,
                  show (14#5 == 0#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                  hZextU32, hx14]; exact hCondCS3) ?_
          refine hcont _ (by simp [hrun]) rfl rfl rfl (fun r hr1 hr2 => by
            rcases hRegPres5 r hr1 hr2 with ⟨h0, h1, h2, h3, h4, _, _, h31⟩
            simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h4, beq_false_of_ne h3,
              beq_false_of_ne h2, beq_false_of_ne h1, beq_false_of_ne h0]) (by simp [hFailItem])
      · have hCondCS2 : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 it.pos.toNat) (~~~BitVec.ofNat 64 spec.ctxLen) true).2 = true := by
          rw [(condHolds_after_cmp64 _ _).2.2.1]
          have hxLt : it.pos.toNat < 2 ^ 64 := Nat.lt_trans it.pos.toBitVec.isLt (by decide)
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxLt, Nat.mod_eq_of_lt (by omega)]
          simp [show spec.ctxLen ≤ it.pos.toNat by omega]
        have hFailItem : decodeBatchItemsPosOk spec σ (items.drop idx) = false := by
          rw [hDropCons]; unfold decodeBatchItemsPosOk; rw [hGetSlot]; simp [hPosLt]
        refine ls_bCond_true 333 491 .CS 0x278#64 (by simp [hrun]) rfl hcode
          (by simp only [setPC_pstate, setPState_pstate, setPState_readReg64, setPC_readReg64, readReg64_writeReg64_gpr,
                show (1#5 == 31#5) = false by decide, show (13#5 == 31#5) = false by decide,
                show (1#5 == 4#5) = false by decide, show (1#5 == 3#5) = false by decide,
                show (1#5 == 2#5) = false by decide, show (13#5 == 4#5) = false by decide,
                show (13#5 == 3#5) = false by decide, show (13#5 == 2#5) = false by decide,
                show (13#5 == 1#5) = false by decide, show (13#5 == 0#5) = false by decide,
                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hZextU32, hx13]; exact hCondCS2) ?_
        refine hcont _ (by simp [hrun]) rfl rfl rfl (fun r hr1 hr2 => by
          rcases hRegPres5 r hr1 hr2 with ⟨h0, h1, h2, h3, h4, _, _, h31⟩
          simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h4, beq_false_of_ne h3,
            beq_false_of_ne h2, beq_false_of_ne h1, beq_false_of_ne h0]) (by simp [hFailItem])
    · have hCondNE : ConditionHolds .NE (AddWithCarry64 (BitVec.ofNat 64 it.pos.toNat) (~~~BitVec.ofNat 64 sl.pos) true).2 = true := by
        rw [(condHolds_after_cmp64 _ _).2.1]
        have hNeBv : BitVec.ofNat 64 it.pos.toNat ≠ BitVec.ofNat 64 sl.pos := by
          intro h; apply hPosEq
          have h1 := congrArg BitVec.toNat h
          have hxLt : it.pos.toNat < 2 ^ 64 := Nat.lt_trans it.pos.toBitVec.isLt (by decide)
          have hSlLe : sl.pos ≤ spec.ctxLen := hSlotsPosLe it.kvSlot.toNat hSlotLt
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hxLt, Nat.mod_eq_of_lt (by omega)] at h1
          exact h1
        simp [hNeBv]
      have hFailItem : decodeBatchItemsPosOk spec σ (items.drop idx) = false := by
        rw [hDropCons]; unfold decodeBatchItemsPosOk; rw [hGetSlot]; simp [hPosEq]
      refine ls_bCond_true 331 491 .NE 0x280#64 (by simp [hrun]) rfl hcode
        (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
              show (1#5 == 31#5) = false by decide, show (4#5 == 31#5) = false by decide,
              show (1#5 == 4#5) = false by decide, show (1#5 == 3#5) = false by decide,
              show (1#5 == 2#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
              hZextU32]; exact hCondNE) ?_
      refine hcont _ (by simp [hrun]) rfl rfl rfl (fun r hr1 hr2 => by
        rcases hRegPres5 r hr1 hr2 with ⟨h0, h1, h2, h3, h4, _, _, h31⟩
        simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h4, beq_false_of_ne h3,
          beq_false_of_ne h2, beq_false_of_ne h1, beq_false_of_ne h0]) (by simp [hFailItem])

end Vane.Proofs.Elf.LlmDecodeBatch
