module

public import Vane.Proofs.Elf.Core.LeafMem
public import Vane.Proofs.Elf.Core.GuardBridge
public import Vane.Spec.VaneServer
import Vane.Proofs.Elf.Core.StepComb
import Vane.Proofs.Elf.Core.StepRules

public section

/-!
# Shared ONNX Framing, Two-Pass FP16 Guard, & 20-Byte Response Combinators
(`Vane.Proofs.Elf.Core.OnnxFramingComb`)

Server-agnostic proofs for the shared framing, guard, and 20-byte response blocks reused
across `Server/*`, `Spatial/*`, and `Llm/*`:
1. Callee-saved predicate, PC arithmetic, and FP16 Bool↔Prop equivalences.
2. Wire-encoding readback (`read32_of_encodeU32LE`, `read64_of_encodeU64LE`, `readBytes16_parts`).
3. Two-pass FP16 input-domain guard (`fp16GuardInstr`, `Fp16GuardFetches`, `check_nan_loop_core`,
   `check_nenorm_loop_core`, `fp16_guard_core`).
4. 20-byte wire response builders & send-loop setup (`resp20Instr`, `Resp20Fetches`,
   `send_resp_20_core`, `build_err_and_send_core`, `build_slot_done_and_send_core`).
5. Request header & payload read-loop setup (`req_hdr_setup_core`, `req_payload_setup_core`).
-/

namespace Vane.Proofs.Elf.Core.OnnxFramingComb

open AsmCore
open Arm64
open Vane.Elf
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.GuardBridge
open Vane.Proofs.Elf.Core.StepComb
open Vane.Proofs.Elf.Core.LeafMem

-- ============================================================================
-- 0. Shared Callee-Saved Predicate, PC Offsets, & FP16 Guard Equivalences
-- ============================================================================

/-- Preservation of the 7 callee-saved registers tracked by `ServerExecInv` and `SpatialExecInv`. -/
abbrev CalleeSavedEq (s s' : VaneState) : Prop :=
  ∀ r : BitVec 5,
    r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 23#5 ∨ r = 24#5 ∨ r = 25#5 ∨ r = 28#5 →
    s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)

theorem pcAt_add_k (idx k : Nat) : pcAt idx + BitVec.ofNat 64 (4 * k) = pcAt (idx + k) := by
  induction k generalizing idx with
  | zero => simp
  | succ k ih =>
    have h1 : BitVec.ofNat 64 (4 * (k + 1)) = 4#64 + BitVec.ofNat 64 (4 * k) := by
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat]
      exact congrArg (BitVec.ofNat 64) (by omega)
    rw [h1, ← BitVec.add_assoc, pcAt_add4, ih (idx + 1), show idx + 1 + k = idx + (k + 1) by omega]

private theorem pcAt_sub_k (idx k : Nat) (off : BitVec 64) (hoff : BitVec.ofNat 64 (4 * k) + off = 0#64) :
    pcAt (idx + k) + off = pcAt idx := by
  rw [← pcAt_add_k idx k, BitVec.add_assoc, hoff, BitVec.add_zero]

private theorem setPC_pstate_eq {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (p : BitVec 64) :
    (s.setPC p).pstate = s.pstate := rfl

private theorem setPState_pstate_eq {OsExt VmExt : Type} (s : CpuState OsExt VmExt) (ps : PState) :
    (s.setPState ps).pstate = ps := rfl

private theorem readReg64_writeReg64_ne {cpu : Arm64.State} {rd r : BitVec 5} {v : BitVec 64}
    (hne : r ≠ rd) : (cpu.writeReg64 (.gpr rd) v).readReg64 (.gpr r) = cpu.readReg64 (.gpr r) := by
  rw [readReg64_writeReg64_gpr]; by_cases h31 : r = 31#5
  · subst h31; rfl
  · simp [beq_false_of_ne h31, beq_false_of_ne hne]

private theorem readBytes_append_split_local (m : Arm64.Memory) (addr : BitVec 64) (a b : Nat) :
    m.readBytes addr (a + b) = m.readBytes addr a ++ m.readBytes (addr + BitVec.ofNat 64 a) b := by
  induction a generalizing addr with
  | zero => simp [Mem.readBytes]
  | succ k ih =>
    rw [Nat.succ_add]; simp only [Mem.readBytes, List.cons_append]; congr 1
    rw [ih (addr + 1#64), BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, Nat.add_comm]

private theorem readBytes_split_left_local {m : Arm64.Memory} {addr : BitVec 64} {a b : Nat}
    {xs ys : List (BitVec 8)} (hxs : xs.length = a) (h : m.readBytes addr (a + b) = xs ++ ys) :
    m.readBytes addr a = xs ∧ m.readBytes (addr + BitVec.ofNat 64 a) b = ys := by
  rw [readBytes_append_split_local] at h
  exact ⟨by have ht := congrArg (List.take a) h; rwa [List.take_left' (readBytes_len m addr a), List.take_left' hxs] at ht,
         by have hd := congrArg (List.drop a) h; rwa [List.drop_left' (readBytes_len m addr a), List.drop_left' hxs] at hd⟩

private theorem neg_eintr_eq_movn3_local : ~~~((3#16).zeroExtend 64 <<< 0) = -EINTR := by unfold EINTR; decide

private theorem cfgAddr_eq (k : Nat) :
    BitVec.ofNat 64 CFG_VADDR + BitVec.ofNat 64 (8 * k) = BitVec.ofNat 64 (CFG_VADDR + 8 * k) :=
  bv64_add_ofNat CFG_VADDR (8 * k)

theorem inputsNonNaNBool_iff_inputsNonNaN (frame : Array (Surface UInt16)) :
    inputsNonNaNBool frame = true ↔ InputsNonNaN frame := by
  unfold inputsNonNaNBool InputsNonNaN; simp only [Array.all_eq_true]
  exact ⟨fun h i j u hc => by have h1 := h i.val i.isLt j.val j.isLt; have hc' : (frame[i.val]'i.isLt)[j.val]'j.isLt = some u := hc; rw [hc'] at h1; simpa using h1,
    fun h i hi j hj => by cases hc : (frame[i]'hi)[j]'hj with | none => rfl | some u => simp [h ⟨i, hi⟩ ⟨j, hj⟩ u hc]⟩

theorem inputsNeNormBool_iff_inputsNeNorm (frame : Array (Surface UInt16)) :
    inputsNeNormBool frame = true ↔ InputsNeNorm frame := by
  unfold inputsNeNormBool InputsNeNorm; simp only [Array.all_eq_true]
  exact ⟨fun h i j u hc => by have h1 := h i.val i.isLt j.val j.isLt; have hc' : (frame[i.val]'i.isLt)[j.val]'j.isLt = some u := hc; rw [hc'] at h1; simpa [beq_iff_eq] using h1,
    fun h i hi j hj => by cases hc : (frame[i]'hi)[j]'hj with | none => rfl | some u => simp [h ⟨i, hi⟩ ⟨j, hj⟩ u hc]⟩

-- ============================================================================
-- 1. Wire-Encoding Readback & 20-Byte Response Memory Helpers
-- ============================================================================

private theorem testBit_0xff {j : Nat} (hj : j < 8) : (0xff : Nat).testBit j = true := by
  match j with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl | _ + 8 => omega

private theorem readBytes_byte_eq {m : Arm64.Memory} {base : BitVec 64} {n : Nat} {bs : List (BitVec 8)}
    (hr : m.readBytes base n = bs) (k : Nat) (hk : k < n) :
    m.read8 (base + BitVec.ofNat 64 k) = bs[k]'(by rw [← hr, readBytes_len]; exact hk) := by
  have hg := congrArg (fun l => l[k]?) hr
  rw [List.getElem?_eq_getElem (by rw [readBytes_len]; exact hk),
      List.getElem?_eq_getElem (by rw [← hr, readBytes_len]; exact hk), Option.some.injEq,
      readBytes_getElem m base n k hk] at hg; exact hg

private theorem getLsbD_encodeByte (v k i : Nat) (hi : i < 8) :
    (BitVec.ofNat 8 ((v >>> (8 * k)) &&& 0xff)).getLsbD i = v.testBit (8 * k + i) := by
  rw [BitVec.getLsbD_ofNat, Nat.testBit_and, Nat.testBit_shiftRight, testBit_0xff hi, Bool.and_true]; simp [hi]

theorem read32_of_encodeU32LE {m : Arm64.Memory} {base : BitVec 64} {v : UInt32}
    (hr : m.readBytes base 4 = encodeU32LE v) : m.read32 base = v.toBitVec := by
  unfold Mem.read32
  rw [readBytes_byte_eq hr 0 (by omega), readBytes_byte_eq hr 1 (by omega),
      readBytes_byte_eq hr 2 (by omega), readBytes_byte_eq hr 3 (by omega)]
  unfold encodeU32LE; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_append]
  have hb : ∀ k, i < 8 * (k + 1) → 8 * k ≤ i → (BitVec.ofNat 8 ((v.toNat >>> (8 * k)) &&& 0xff)).getLsbD (i - 8 * k) = v.toBitVec.getLsbD i :=
    fun k h1 h2 => by rw [getLsbD_encodeByte _ k (i - 8 * k) (by omega), show 8 * k + (i - 8 * k) = i by omega]; rfl
  split; · exact hb 0 (by omega) (by omega)
  split; · exact hb 1 (by omega) (by omega)
  split; · simpa [Nat.sub_sub] using hb 2 (by omega) (by omega)
  simpa [Nat.sub_sub] using hb 3 (by omega) (by omega)

theorem read64_of_encodeU64LE {m : Arm64.Memory} {base : BitVec 64} {v : UInt64}
    (hr : m.readBytes base 8 = encodeU64LE v) : m.read64 base = v.toBitVec := by
  unfold Mem.read64
  rw [readBytes_byte_eq hr 0 (by omega), readBytes_byte_eq hr 1 (by omega), readBytes_byte_eq hr 2 (by omega),
      readBytes_byte_eq hr 3 (by omega), readBytes_byte_eq hr 4 (by omega), readBytes_byte_eq hr 5 (by omega),
      readBytes_byte_eq hr 6 (by omega), readBytes_byte_eq hr 7 (by omega)]
  unfold encodeU64LE; dsimp only [List.getElem_cons_zero, List.getElem_cons_succ]
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp only [BitVec.getLsbD_append]
  have hb : ∀ k, i < 8 * (k + 1) → 8 * k ≤ i → (BitVec.ofNat 8 ((v.toNat >>> (8 * k)) &&& 0xff)).getLsbD (i - 8 * k) = v.toBitVec.getLsbD i :=
    fun k h1 h2 => by rw [getLsbD_encodeByte _ k (i - 8 * k) (by omega), show 8 * k + (i - 8 * k) = i by omega]; rfl
  split; · exact hb 0 (by omega) (by omega)
  split; · exact hb 1 (by omega) (by omega)
  split; · simpa [Nat.sub_sub] using hb 2 (by omega) (by omega)
  split; · simpa [Nat.sub_sub] using hb 3 (by omega) (by omega)
  split; · simpa [Nat.sub_sub] using hb 4 (by omega) (by omega)
  split; · simpa [Nat.sub_sub] using hb 5 (by omega) (by omega)
  split; · simpa [Nat.sub_sub] using hb 6 (by omega) (by omega)
  simpa [Nat.sub_sub] using hb 7 (by omega) (by omega)

theorem readBytes16_parts {m : Arm64.Memory} {base : BitVec 64} {hdr : VanePacketHeader}
    (hr : m.readBytes base 16 = encodePacketHeader hdr) :
    m.read32 base = hdr.tag.toBitVec ∧ m.read64 (base + 8#64) = hdr.reqId.toBitVec := by
  unfold encodePacketHeader at hr; rw [List.append_assoc] at hr
  obtain ⟨hTag, hRest⟩ := readBytes_split_left_local (a := 4) (b := 12) rfl hr
  obtain ⟨_, hReqId⟩ := readBytes_split_left_local (a := 4) (b := 8) rfl hRest
  rw [bv64_add_ofNat_eq] at hReqId; exact ⟨read32_of_encodeU32LE hTag, read64_of_encodeU64LE hReqId⟩

private theorem extractLsb_eq_ofNat_byte {w : Nat} (v : BitVec w) (k : Nat) :
    v.extractLsb' (8 * k) 8 = BitVec.ofNat 8 ((v.toNat >>> (8 * k)) &&& 0xff) := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  rw [BitVec.getLsbD_extractLsb', getLsbD_encodeByte _ k i hi]; simp only [hi, decide_true, Bool.true_and]; rfl

theorem readBytes4_eq_encodeU32LE (m : Arm64.Memory) (ptr : BitVec 64) (v : UInt32)
    (h : m.read32 ptr = v.toBitVec) : m.readBytes ptr 4 = encodeU32LE v := by
  apply List.ext_getElem (by rw [readBytes_len]; rfl); intro k hk1 _
  have hk : k < 4 := by rw [readBytes_len] at hk1; exact hk1
  rw [readBytes_getElem _ _ _ k hk]
  have hByte : m.read8 (ptr + BitVec.ofNat 64 k) = (m.read32 ptr).extractLsb' (8 * k) 8 := by
    unfold Mem.read32; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
    match k with
    | 0 => simp [hi]
    | 1 => simp [hi, show ¬(8 + i < 8) by omega, show 8 + i - 8 = i by omega]
    | 2 => simp [hi, show ¬(16 + i < 8) by omega, show ¬(16 + i - 8 < 8) by omega, show 16 + i - 8 - 8 = i by omega]
    | 3 => simp [hi, show ¬(24 + i < 8) by omega, show ¬(24 + i - 8 < 8) by omega, show ¬(24 + i - 8 - 8 < 8) by omega, show 24 + i - 8 - 8 - 8 = i by omega]
  rw [hByte, h, extractLsb_eq_ofNat_byte]; unfold encodeU32LE
  match k with | 0 | 1 | 2 | 3 => rfl

theorem readBytes8_eq_encodeU64LE (m : Arm64.Memory) (ptr : BitVec 64) (v : UInt64)
    (h : m.read64 ptr = v.toBitVec) : m.readBytes ptr 8 = encodeU64LE v := by
  apply List.ext_getElem (by rw [readBytes_len]; rfl); intro k hk1 _
  have hk : k < 8 := by rw [readBytes_len] at hk1; exact hk1
  rw [readBytes_getElem _ _ _ k hk]
  have hByte : m.read8 (ptr + BitVec.ofNat 64 k) = (m.read64 ptr).extractLsb' (8 * k) 8 := by
    unfold Mem.read64; apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
    match k with
    | 0 => simp [hi]
    | 1 => simp [hi, show ¬(8 + i < 8) by omega, show 8 + i - 8 = i by omega]
    | 2 => simp [hi, show ¬(16 + i < 8) by omega, show ¬(16 + i - 8 < 8) by omega, show 16 + i - 8 - 8 = i by omega]
    | 3 => simp [hi, show ¬(24 + i < 8) by omega, show ¬(24 + i - 8 < 8) by omega, show ¬(24 + i - 8 - 8 < 8) by omega, show 24 + i - 8 - 8 - 8 = i by omega]
    | 4 => simp [hi, show ¬(32 + i < 8) by omega, show ¬(32 + i - 8 < 8) by omega, show ¬(32 + i - 8 - 8 < 8) by omega, show ¬(32 + i - 8 - 8 - 8 < 8) by omega, show 32 + i - 8 - 8 - 8 - 8 = i by omega]
    | 5 => simp [hi, show ¬(40 + i < 8) by omega, show ¬(40 + i - 8 < 8) by omega, show ¬(40 + i - 8 - 8 < 8) by omega, show ¬(40 + i - 8 - 8 - 8 < 8) by omega, show ¬(40 + i - 8 - 8 - 8 - 8 < 8) by omega, show 40 + i - 8 - 8 - 8 - 8 - 8 = i by omega]
    | 6 => simp [hi, show ¬(48 + i < 8) by omega, show ¬(48 + i - 8 < 8) by omega, show ¬(48 + i - 8 - 8 < 8) by omega, show ¬(48 + i - 8 - 8 - 8 < 8) by omega, show ¬(48 + i - 8 - 8 - 8 - 8 < 8) by omega, show ¬(48 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show 48 + i - 8 - 8 - 8 - 8 - 8 - 8 = i by omega]
    | 7 => simp [hi, show ¬(56 + i < 8) by omega, show ¬(56 + i - 8 < 8) by omega, show ¬(56 + i - 8 - 8 < 8) by omega, show ¬(56 + i - 8 - 8 - 8 < 8) by omega, show ¬(56 + i - 8 - 8 - 8 - 8 < 8) by omega, show ¬(56 + i - 8 - 8 - 8 - 8 - 8 < 8) by omega, show ¬(56 + i - 8 - 8 - 8 - 8 - 8 - 8 < 8) by omega, show 56 + i - 8 - 8 - 8 - 8 - 8 - 8 - 8 = i by omega]
  rw [hByte, h, extractLsb_eq_ofNat_byte]; unfold encodeU64LE
  match k with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

theorem readBytes_20b_resp_eq {m : Arm64.Memory} {respBuf : BitVec 64} {tag val : UInt32} {reqId : UInt64}
    (h0 : m.read32 respBuf = tag.toBitVec) (h4 : m.read32 (respBuf + 4#64) = 0#32)
    (h8 : m.read64 (respBuf + 8#64) = reqId.toBitVec) (h16 : m.read32 (respBuf + 16#64) = val.toBitVec) :
    m.readBytes respBuf 20 = encodePacketHeader { tag := tag, reqId := reqId } ++ encodeU32LE val := by
  unfold encodePacketHeader
  rw [show (20 : Nat) = 4 + (4 + (8 + 4)) from rfl, readBytes_append_split_local, readBytes_append_split_local,
      readBytes_append_split_local, readBytes4_eq_encodeU32LE _ _ tag h0, readBytes4_eq_encodeU32LE _ _ 0 h4,
      bv64_add_ofNat_eq, readBytes8_eq_encodeU64LE _ _ reqId h8, bv64_add_ofNat_eq, readBytes4_eq_encodeU32LE _ _ val h16]
  simp [List.append_assoc]

private theorem write_resp20_readBytes (m : Arm64.Memory) (base : BitVec 64) (tag payload : UInt32) (reqId : UInt64) :
    let m4 := (((m.write32 base tag.toBitVec).write32 (base + 4#64) 0#32).write64 (base + 8#64) reqId.toBitVec).write32 (base + 16#64) payload.toBitVec
    m4.readBytes base 20 = encodePacketHeader { tag := tag, flags := 0, reqId := reqId } ++ encodeU32LE payload := by
  intro m4
  have hne : ∀ o1 o2 n1 n2 k j, o1 + n1 ≤ o2 → o2 + n2 ≤ 20 → k < n1 → j < n2 →
      base + BitVec.ofNat 64 o1 + BitVec.ofNat 64 k ≠ base + BitVec.ofNat 64 o2 + BitVec.ofNat 64 j := fun o1 o2 n1 n2 k j h1 h2 hk hj => by
    rw [bv64_add_ofNat_eq, bv64_add_ofNat_eq]; exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
  have hRd32W : ∀ (m' : Arm64.Memory) a (v : BitVec 32), (m'.write32 a v).read32 a = v := fun m' a v => by
    have h0 : (m'.write32 a v).readBytes a 4 = encodeU32LE (UInt32.ofBitVec v) := by
      apply List.ext_getElem (by rw [readBytes_len]; rfl); intro k hk1 _
      have hk : k < 4 := by rw [readBytes_len] at hk1; exact hk1
      rw [readBytes_getElem _ _ _ k hk]; unfold Mem.write32 encodeU32LE
      have hn : ∀ i j, i < 4 → j < 4 → i ≠ j → a + BitVec.ofNat 64 i ≠ a + BitVec.ofNat 64 j := fun _ _ hi hj h => bv64_add_ne_of_lt (by omega) (by omega) h
      match k with
      | 0 => rw [write8_read8_ne _ (hn 0 3 (by omega) (by omega) (by omega)), write8_read8_ne _ (hn 0 2 (by omega) (by omega) (by omega)), write8_read8_ne _ (hn 0 1 (by omega) (by omega) (by omega)), write8_read8_self]; simpa using extractLsb_eq_ofNat_byte v 0
      | 1 => rw [write8_read8_ne _ (hn 1 3 (by omega) (by omega) (by omega)), write8_read8_ne _ (hn 1 2 (by omega) (by omega) (by omega)), write8_read8_self]; simpa using extractLsb_eq_ofNat_byte v 1
      | 2 => rw [write8_read8_ne _ (hn 2 3 (by omega) (by omega) (by omega)), write8_read8_self]; simpa using extractLsb_eq_ofNat_byte v 2
      | 3 => rw [write8_read8_self]; simpa using extractLsb_eq_ofNat_byte v 3
    simpa using read32_of_encodeU32LE h0
  refine readBytes_20b_resp_eq ?_ ?_ ?_ (hRd32W _ _ _)
  · rw [← hRd32W m base tag.toBitVec]; apply read32_eq_of_read8; intro k hk
    have h0 : base + BitVec.ofNat 64 k = base + BitVec.ofNat 64 0 + BitVec.ofNat 64 k := by simp
    rw [h0, read8_write32_ne _ _ (fun j hj => hne 0 16 4 4 k j (by omega) (by omega) hk hj),
        read8_write64_ne _ _ (fun j hj => hne 0 8 4 8 k j (by omega) (by omega) hk hj),
        read8_write32_ne _ _ (fun j hj => hne 0 4 4 4 k j (by omega) (by omega) hk hj)]
  · rw [← hRd32W _ (base + 4#64) 0#32]; apply read32_eq_of_read8; intro k hk
    rw [read8_write32_ne _ _ (fun j hj => hne 4 16 4 4 k j (by omega) (by omega) hk hj),
        read8_write64_ne _ _ (fun j hj => hne 4 8 4 8 k j (by omega) (by omega) hk hj)]
  · rw [← read64_write64_self _ (base + 8#64) reqId.toBitVec]; apply read64_eq_of_read8; intro k hk
    exact read8_write32_ne _ _ (fun j hj => hne 8 16 8 4 k j (by omega) (by omega) hk hj)

-- ============================================================================
-- 2. Shared Two-Pass FP16 Input-Domain Guard (`onnxReqLoopAndGuardsAsm`)
-- ============================================================================

/-- Instruction table for the 31-instruction two-pass FP16 guard starting at `in_ptr_ready`. -/
@[expose] def fp16GuardInstr (offErrNan offErrNeEq offErrNeHi : BitVec 64) : Nat → Arm64.Instr
  | 0  => .ldr .W64 .X64 false .x11 (.Offset .x19 0x58#64)
  | 1  => .cbz .W64 false .x11 0x34#64
  | 2  => .logicalShift .W64 .ORR .x9 .xzr .x15 .LSL 0
  | 3  => .ldr .W64 .X64 false .x10 (.Offset .x19 0x30#64)
  | 4  => .moveWide .W64 .MOVZ .x12 0x7fff#16 0
  | 5  => .moveWide .W64 .MOVZ .x13 0x7c00#16 0
  | 6  => .cbz .W64 false .x10 0x20#64
  | 7  => .ldr .W32 .H16 false .x0 (.Offset .x9 0#64)
  | 8  => .logicalShift .W64 .AND .x0 .x0 .x12 .LSL 0
  | 9  => .addSubShift .W64 .SUBS .xzr .x0 .x13 .LSL 0
  | 10 => .bCond .HI offErrNan
  | 11 => .addSubImm .W64 .ADD .x9 .x9 2#12 false
  | 12 => .addSubImm .W64 .SUB .x10 .x10 2#12 false
  | 13 => .b 0xffffffffffffffe4#64
  | 14 => .ldr .W64 .X64 false .x11 (.Offset .x19 0x70#64)
  | 15 => .cbz .W64 false .x11 0x40#64
  | 16 => .logicalShift .W64 .ORR .x9 .xzr .x15 .LSL 0
  | 17 => .ldr .W64 .X64 false .x10 (.Offset .x19 0x30#64)
  | 18 => .moveWide .W64 .MOVZ .x12 0x7fff#16 0
  | 19 => .moveWide .W64 .MOVZ .x13 0x7c00#16 0
  | 20 => .moveWide .W64 .MOVZ .x14 0x8000#16 0
  | 21 => .cbz .W64 false .x10 0x28#64
  | 22 => .ldr .W32 .H16 false .x0 (.Offset .x9 0#64)
  | 23 => .addSubShift .W64 .SUBS .xzr .x0 .x14 .LSL 0
  | 24 => .bCond .EQ offErrNeEq
  | 25 => .logicalShift .W64 .AND .x0 .x0 .x12 .LSL 0
  | 26 => .addSubShift .W64 .SUBS .xzr .x0 .x13 .LSL 0
  | 27 => .bCond .HI offErrNeHi
  | 28 => .addSubImm .W64 .ADD .x9 .x9 2#12 false
  | 29 => .addSubImm .W64 .SUB .x10 .x10 2#12 false
  | 30 => .b 0xffffffffffffffdc#64
  | _  => .b 0#64

/-- Compact fetch witness for the 31-instruction two-pass FP16 input-domain guard at `pc0`. -/
structure Fp16GuardFetches (m : Arm64.Memory) (pc0 pcErrNan pcErrNeNorm : Nat)
    (offErrNan offErrNeEq offErrNeHi : BitVec 64) : Prop where
  fetch    : ∀ k < 31, baseCpuProgram.fetchMem m (pcAt (pc0 + k)) = some (fp16GuardInstr offErrNan offErrNeEq offErrNeHi k)
  hErrNan  : pcAt (pc0 + 10) + offErrNan = pcAt pcErrNan
  hErrNeEq : pcAt (pc0 + 24) + offErrNeEq = pcAt pcErrNeNorm
  hErrNeHi : pcAt (pc0 + 27) + offErrNeHi = pcAt pcErrNeNorm

private theorem canRead_halfword_at {m : Arm64.Memory} {inPtr : BitVec 64} {tot i k' : Nat}
    (hsum : 2 * i + 2 * (k' + 1) = tot) (hread : m.canRead inPtr tot = true) :
    m.canRead (inPtr + BitVec.ofNat 64 (2 * i)) 2 = true :=
  (canRead_split_add (canRead_split_add ((show tot = 2 * i + (2 + 2 * k') by omega) ▸ hread)).2).1

theorem check_nan_loop_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pc0 pcErrNan pcErrNeNorm totBytes : Nat} {offErrNan offErrNeEq offErrNeHi inPtr : BitVec 64}
    {frameBytes : List (BitVec 8)} (k : Nat) {s : VaneState} {tr : List VaneEffect} {i : Nat}
    (hTotLt : totBytes < 2 ^ 64) (hsum : 2 * i + 2 * k = totBytes)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt (pc0 + 6))
    (hF : Fp16GuardFetches s.cpu.mem pc0 pcErrNan pcErrNeNorm offErrNan offErrNeEq offErrNeHi)
    (hx15 : s.cpu.readReg64 .x15 = inPtr) (hx9 : s.cpu.readReg64 .x9 = inPtr + BitVec.ofNat 64 (2 * i))
    (hx10 : s.cpu.readReg64 .x10 = BitVec.ofNat 64 (2 * k))
    (hx12 : s.cpu.readReg64 .x12 = 0x7fff#64) (hx13 : s.cpu.readReg64 .x13 = 0x7c00#64)
    (hread : s.cpu.mem.canRead inPtr totBytes = true) (hfb : s.cpu.mem.readBytes inPtr totBytes = frameBytes)
    (hcont : ∀ s', s'.cpu.status = .Running → s'.cpu.mem = s.cpu.mem → s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      CalleeSavedEq s s' → s'.cpu.readReg64 .x15 = inPtr →
      ((s'.cpu.pc = pcAt (pc0 + 14) ∧ ∀ j, i ≤ j → 2 * j + 1 < frameBytes.length → isF16NaN (readHalfwordLE frameBytes j) = false) ∨
       (s'.cpu.pc = pcAt pcErrNan ∧ ¬(∀ j, i ≤ j → 2 * j + 1 < frameBytes.length → isF16NaN (readHalfwordLE frameBytes j) = false))) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hLen : frameBytes.length = totBytes := by rw [← hfb, readBytes_len]
  induction k generalizing s i with
  | zero =>
    refine step_cbz_true (pc0 + 6) (pc0 + 14) .x10 0x20#64 hrun hpc (hF.fetch 6 (by omega)) (by simpa using hx10) ?_
      (by simpa [show pc0 + 6 + 8 = pc0 + 14 by omega] using pcAt_add_k (pc0 + 6) 8)
    exact hcont _ hrun rfl rfl rfl (fun _ _ => rfl) hx15 (Or.inl ⟨rfl, fun j hj1 hj2 => by omega⟩)
  | succ k' ih =>
    have hnz : s.cpu.readReg64 .x10 ≠ 0#64 := by rw [hx10]; exact bss_addr_ne_of_disjoint (a := 2 * (k' + 1)) (b := 0) (by omega) (by omega) (by decide)
    let u : BitVec 16 := s.cpu.mem.read16 (inPtr + BitVec.ofNat 64 (2 * i))
    have hHiIff : (u.zeroExtend 64 &&& 0x7fff#64).toNat > 0x7c00 ↔ isF16NaN (readHalfwordLE frameBytes i) = true := by
      rw [← read16_of_readBytes_bv hfb (i := i) (by omega)]; exact bv64_nan_check_iff u
    refine step_cbz_false (pc0 + 6) .x10 0x20#64 hrun hpc (hF.fetch 6 (by omega)) hnz ?_
    refine step_ldrh (pc0 + 7) .x0 .x9 0#64 (inPtr + BitVec.ofNat 64 (2 * i)) u hrun rfl (hF.fetch 7 (by omega)) (by simp [hx9]) (canRead_halfword_at hsum hread) rfl ?_ rfl
    refine step_andReg (pc0 + 8) .x0 .x0 .x12 (u.zeroExtend 64 &&& 0x7fff#64) hrun rfl (hF.fetch 8 (by omega)) (by simp [readReg64_writeReg64_gpr, hx12]) ?_
    refine step_cmpReg (pc0 + 9) .x0 .x13 hrun rfl (hF.fetch 9 (by omega)) ?_
    by_cases hBad : (u.zeroExtend 64 &&& 0x7fff#64).toNat > 0x7c00
    · refine step_bCond_true (pc0 + 10) pcErrNan .HI offErrNan hrun rfl (hF.fetch 10 (by omega))
        (by simp only [setPC_pstate_eq, setPState_pstate_eq, setPC_readReg64, readReg64_writeReg64_gpr,
              show (0#5 == 31#5) = false by decide, show (13#5 == 31#5) = false by decide, show (13#5 == 0#5) = false by decide,
              Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hx13]; rw [(condHolds_after_cmp64 _ _).2.2.2.2.1, decide_eq_true_iff]; exact hBad) ?_ hF.hErrNan
      apply with_state; intro sE hsE
      exact hcont sE (by rw [hsE]; exact hrun) (by rw [hsE]; rfl) (by rw [hsE]; rfl) (by rw [hsE])
        (fun r hr => by rw [hsE]; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [readReg64_writeReg64_gpr])
        (by rw [hsE]; simp [readReg64_writeReg64_gpr, hx15])
        (Or.inr ⟨by rw [hsE]; rfl, fun hall => by have h1 := hall i (Nat.le_refl _) (by omega); rw [hHiIff.mp hBad] at h1; cases h1⟩)
    · have hOkI : isF16NaN (readHalfwordLE frameBytes i) = false := by
        cases hc : isF16NaN (readHalfwordLE frameBytes i) with | false => rfl | true => exact absurd (hHiIff.mpr hc) hBad
      refine step_bCond_false (pc0 + 10) .HI offErrNan hrun rfl (hF.fetch 10 (by omega))
        (by simp only [setPC_pstate_eq, setPState_pstate_eq, setPC_readReg64, readReg64_writeReg64_gpr,
              show (0#5 == 31#5) = false by decide, show (13#5 == 31#5) = false by decide, show (13#5 == 0#5) = false by decide,
              Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hx13]; rw [(condHolds_after_cmp64 _ _).2.2.2.2.1, decide_eq_false_iff_not]; exact hBad) ?_
      refine step_addImm (pc0 + 11) .x9 .x9 2#12 false (inPtr + BitVec.ofNat 64 (2 * (i + 1))) hrun rfl (hF.fetch 11 (by omega))
        (by simp [readReg64_writeReg64_gpr, hx9]; change inPtr + BitVec.ofNat 64 (2 * i) + BitVec.ofNat 64 2 = _; rw [bv64_add_add_ofNat, show 2 * i + 2 = 2 * (i + 1) by omega]) ?_
      refine step_subImm (pc0 + 12) .x10 .x10 2#12 false (BitVec.ofNat 64 (2 * k')) hrun rfl (hF.fetch 12 (by omega))
        (by simp [readReg64_writeReg64_gpr, hx10]; change BitVec.ofNat 64 (2 * (k' + 1)) - BitVec.ofNat 64 2 = _; rw [bv64_sub_ofNat (by omega) (by omega), show 2 * (k' + 1) - 2 = 2 * k' by omega]) ?_
      refine step_b (pc0 + 13) (pc0 + 6) 0xffffffffffffffe4#64 hrun rfl (hF.fetch 13 (by omega)) ?_
        (by simpa [show pc0 + 6 + 7 = pc0 + 13 by omega] using pcAt_sub_k (pc0 + 6) 7 0xffffffffffffffe4#64 (by decide))
      apply with_state; intro s1 hs1
      refine ih (s := s1) (i := i + 1) (by omega) (by rw [hs1]; exact hrun) (by rw [hs1]; rfl) (by rw [hs1]; exact hF)
        (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx15]) (by rw [hs1]; simp [readReg64_writeReg64_gpr])
        (by rw [hs1]; simp [readReg64_writeReg64_gpr]) (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx12])
        (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx13]) (by rw [hs1]; exact hread) (by rw [hs1]; exact hfb) ?_
      intro s' hrun' hmem' hos' hdev' hcs' hx15' hres'
      have hcsC : CalleeSavedEq s s' := fun r hr => (hcs' r hr).trans (by rw [hs1]; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [readReg64_writeReg64_gpr])
      exact hcont s' hrun' (hmem'.trans (by rw [hs1]; rfl)) (hos'.trans (by rw [hs1]; rfl)) (hdev'.trans (by rw [hs1])) hcsC hx15'
        (hres'.elim (fun ⟨hp, ha⟩ => Or.inl ⟨hp, fun j hj1 hj2 => if he : j = i then he ▸ hOkI else ha j (by omega) hj2⟩)
          (fun ⟨hp, hn⟩ => Or.inr ⟨hp, fun hall => hn fun j hj1 hj2 => hall j (by omega) hj2⟩))

theorem check_nenorm_loop_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pc0 pcErrNan pcErrNeNorm totBytes : Nat} {offErrNan offErrNeEq offErrNeHi inPtr : BitVec 64}
    {frameBytes : List (BitVec 8)} (k : Nat) {s : VaneState} {tr : List VaneEffect} {i : Nat}
    (hTotLt : totBytes < 2 ^ 64) (hsum : 2 * i + 2 * k = totBytes)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt (pc0 + 21))
    (hF : Fp16GuardFetches s.cpu.mem pc0 pcErrNan pcErrNeNorm offErrNan offErrNeEq offErrNeHi)
    (hx15 : s.cpu.readReg64 .x15 = inPtr) (hx9 : s.cpu.readReg64 .x9 = inPtr + BitVec.ofNat 64 (2 * i))
    (hx10 : s.cpu.readReg64 .x10 = BitVec.ofNat 64 (2 * k))
    (hx12 : s.cpu.readReg64 .x12 = 0x7fff#64) (hx13 : s.cpu.readReg64 .x13 = 0x7c00#64) (hx14 : s.cpu.readReg64 .x14 = 0x8000#64)
    (hread : s.cpu.mem.canRead inPtr totBytes = true) (hfb : s.cpu.mem.readBytes inPtr totBytes = frameBytes)
    (hcont : ∀ s', s'.cpu.status = .Running → s'.cpu.mem = s.cpu.mem → s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      CalleeSavedEq s s' → s'.cpu.readReg64 .x15 = inPtr →
      ((s'.cpu.pc = pcAt (pc0 + 31) ∧ ∀ j, i ≤ j → 2 * j + 1 < frameBytes.length → neNorm (readHalfwordLE frameBytes j) = readHalfwordLE frameBytes j) ∨
       (s'.cpu.pc = pcAt pcErrNeNorm ∧ ¬(∀ j, i ≤ j → 2 * j + 1 < frameBytes.length → neNorm (readHalfwordLE frameBytes j) = readHalfwordLE frameBytes j))) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hLen : frameBytes.length = totBytes := by rw [← hfb, readBytes_len]
  induction k generalizing s i with
  | zero =>
    refine step_cbz_true (pc0 + 21) (pc0 + 31) .x10 0x28#64 hrun hpc (hF.fetch 21 (by omega)) (by simpa using hx10) ?_
      (by simpa [show pc0 + 21 + 10 = pc0 + 31 by omega] using pcAt_add_k (pc0 + 21) 10)
    exact hcont _ hrun rfl rfl rfl (fun _ _ => rfl) hx15 (Or.inl ⟨rfl, fun j hj1 hj2 => by omega⟩)
  | succ k' ih =>
    have hnz : s.cpu.readReg64 .x10 ≠ 0#64 := by rw [hx10]; exact bss_addr_ne_of_disjoint (a := 2 * (k' + 1)) (b := 0) (by omega) (by omega) (by decide)
    let u : BitVec 16 := s.cpu.mem.read16 (inPtr + BitVec.ofNat 64 (2 * i))
    have hBadIff : (u.zeroExtend 64 = 0x8000#64 ∨ (u.zeroExtend 64 &&& 0x7fff#64).toNat > 0x7c00) ↔
        neNorm (readHalfwordLE frameBytes i) ≠ readHalfwordLE frameBytes i := by
      rw [← read16_of_readBytes_bv hfb (i := i) (by omega)]; exact bv64_nenorm_check_iff u
    refine step_cbz_false (pc0 + 21) .x10 0x28#64 hrun hpc (hF.fetch 21 (by omega)) hnz ?_
    refine step_ldrh (pc0 + 22) .x0 .x9 0#64 (inPtr + BitVec.ofNat 64 (2 * i)) u hrun rfl (hF.fetch 22 (by omega)) (by simp [hx9]) (canRead_halfword_at hsum hread) rfl ?_ rfl
    refine step_cmpReg (pc0 + 23) .x0 .x14 hrun rfl (hF.fetch 23 (by omega)) ?_
    by_cases hNeg0 : u.zeroExtend 64 = 0x8000#64
    · refine step_bCond_true (pc0 + 24) pcErrNeNorm .EQ offErrNeEq hrun rfl (hF.fetch 24 (by omega))
        (by simp only [setPC_pstate_eq, setPState_pstate_eq, setPC_readReg64, readReg64_writeReg64_gpr,
              show (0#5 == 31#5) = false by decide, show (14#5 == 31#5) = false by decide, show (14#5 == 0#5) = false by decide,
              Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hx14]; rw [(condHolds_after_cmp64 _ _).1, hNeg0]; rfl) ?_ hF.hErrNeEq
      apply with_state; intro sE hsE
      exact hcont sE (by rw [hsE]; exact hrun) (by rw [hsE]; rfl) (by rw [hsE]; rfl) (by rw [hsE])
        (fun r hr => by rw [hsE]; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [readReg64_writeReg64_gpr])
        (by rw [hsE]; simp [readReg64_writeReg64_gpr, hx15])
        (Or.inr ⟨by rw [hsE]; rfl, fun hall => hBadIff.mp (Or.inl hNeg0) (hall i (Nat.le_refl _) (by omega))⟩)
    · refine step_bCond_false (pc0 + 24) .EQ offErrNeEq hrun rfl (hF.fetch 24 (by omega))
        (by simp only [setPC_pstate_eq, setPState_pstate_eq, setPC_readReg64, readReg64_writeReg64_gpr,
              show (0#5 == 31#5) = false by decide, show (14#5 == 31#5) = false by decide, show (14#5 == 0#5) = false by decide,
              Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hx14]; rw [(condHolds_after_cmp64 _ _).1]; exact beq_false_of_ne hNeg0) ?_
      refine step_andReg (pc0 + 25) .x0 .x0 .x12 (u.zeroExtend 64 &&& 0x7fff#64) hrun rfl (hF.fetch 25 (by omega)) (by simp [readReg64_writeReg64_gpr, hx12]) ?_
      refine step_cmpReg (pc0 + 26) .x0 .x13 hrun rfl (hF.fetch 26 (by omega)) ?_
      by_cases hBad : (u.zeroExtend 64 &&& 0x7fff#64).toNat > 0x7c00
      · refine step_bCond_true (pc0 + 27) pcErrNeNorm .HI offErrNeHi hrun rfl (hF.fetch 27 (by omega))
          (by simp only [setPC_pstate_eq, setPState_pstate_eq, setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr,
                show (0#5 == 31#5) = false by decide, show (13#5 == 31#5) = false by decide, show (13#5 == 0#5) = false by decide,
                Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hx13]; rw [(condHolds_after_cmp64 _ _).2.2.2.2.1, decide_eq_true_iff]; exact hBad) ?_ hF.hErrNeHi
        apply with_state; intro sE hsE
        exact hcont sE (by rw [hsE]; exact hrun) (by rw [hsE]; rfl) (by rw [hsE]; rfl) (by rw [hsE])
          (fun r hr => by rw [hsE]; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [readReg64_writeReg64_gpr])
          (by rw [hsE]; simp [readReg64_writeReg64_gpr, hx15])
          (Or.inr ⟨by rw [hsE]; rfl, fun hall => hBadIff.mp (Or.inr hBad) (hall i (Nat.le_refl _) (by omega))⟩)
      · have hOkI : neNorm (readHalfwordLE frameBytes i) = readHalfwordLE frameBytes i :=
          Decidable.byContradiction fun hne => (hBadIff.mpr hne).elim hNeg0 hBad
        refine step_bCond_false (pc0 + 27) .HI offErrNeHi hrun rfl (hF.fetch 27 (by omega))
          (by simp only [setPC_pstate_eq, setPState_pstate_eq, setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr,
                show (0#5 == 31#5) = false by decide, show (13#5 == 31#5) = false by decide, show (13#5 == 0#5) = false by decide,
                Bool.false_eq_true, beq_self_eq_true, ↓reduceIte, hx13]; rw [(condHolds_after_cmp64 _ _).2.2.2.2.1, decide_eq_false_iff_not]; exact hBad) ?_
        refine step_addImm (pc0 + 28) .x9 .x9 2#12 false (inPtr + BitVec.ofNat 64 (2 * (i + 1))) hrun rfl (hF.fetch 28 (by omega))
          (by simp [readReg64_writeReg64_gpr, hx9]; change inPtr + BitVec.ofNat 64 (2 * i) + BitVec.ofNat 64 2 = _; rw [bv64_add_add_ofNat, show 2 * i + 2 = 2 * (i + 1) by omega]) ?_
        refine step_subImm (pc0 + 29) .x10 .x10 2#12 false (BitVec.ofNat 64 (2 * k')) hrun rfl (hF.fetch 29 (by omega))
          (by simp [readReg64_writeReg64_gpr, hx10]; change BitVec.ofNat 64 (2 * (k' + 1)) - BitVec.ofNat 64 2 = _; rw [bv64_sub_ofNat (by omega) (by omega), show 2 * (k' + 1) - 2 = 2 * k' by omega]) ?_
        refine step_b (pc0 + 30) (pc0 + 21) 0xffffffffffffffdc#64 hrun rfl (hF.fetch 30 (by omega)) ?_
          (by simpa [show pc0 + 21 + 9 = pc0 + 30 by omega] using pcAt_sub_k (pc0 + 21) 9 0xffffffffffffffdc#64 (by decide))
        apply with_state; intro s1 hs1
        refine ih (s := s1) (i := i + 1) (by omega) (by rw [hs1]; exact hrun) (by rw [hs1]; rfl) (by rw [hs1]; exact hF)
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx15]) (by rw [hs1]; simp [readReg64_writeReg64_gpr])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr]) (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx12])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx13]) (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx14])
          (by rw [hs1]; exact hread) (by rw [hs1]; exact hfb) ?_
        intro s' hrun' hmem' hos' hdev' hcs' hx15' hres'
        have hcsC : CalleeSavedEq s s' := fun r hr => (hcs' r hr).trans (by rw [hs1]; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [readReg64_writeReg64_gpr])
        exact hcont s' hrun' (hmem'.trans (by rw [hs1]; rfl)) (hos'.trans (by rw [hs1]; rfl)) (hdev'.trans (by rw [hs1])) hcsC hx15'
          (hres'.elim (fun ⟨hp, ha⟩ => Or.inl ⟨hp, fun j hj1 hj2 => if he : j = i then he ▸ hOkI else ha j (by omega) hj2⟩)
            (fun ⟨hp, hn⟩ => Or.inr ⟨hp, fun hall => hn fun j hj1 hj2 => hall j (by omega) hj2⟩))

theorem fp16_guard_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pc0 pcErrNan pcErrNeNorm totBytes : Nat} {offErrNan offErrNeEq offErrNeHi inPtr : BitVec 64}
    {reqNonNaN reqNeNorm : Bool} {s : VaneState} {tr : List VaneEffect} {frame : Array (Surface UInt16)}
    (hTotLt : totBytes < 2 ^ 64) (hMod2 : totBytes % 2 = 0)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt pc0)
    (hF : Fp16GuardFetches s.cpu.mem pc0 pcErrNan pcErrNeNorm offErrNan offErrNeEq offErrNeHi)
    (hx15 : s.cpu.readReg64 .x15 = inPtr) (hx19 : s.cpu.readReg64 .x19 = BitVec.ofNat 64 CFG_VADDR)
    (hcfg6 : s.cpu.mem.read64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 6)) = BitVec.ofNat 64 totBytes ∧
             s.cpu.mem.canRead (BitVec.ofNat 64 (CFG_VADDR + 8 * 6)) 8 = true)
    (hcfg11 : s.cpu.mem.read64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 11)) = BitVec.ofNat 64 (if reqNonNaN then 1 else 0) ∧
              s.cpu.mem.canRead (BitVec.ofNat 64 (CFG_VADDR + 8 * 11)) 8 = true)
    (hcfg14 : s.cpu.mem.read64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 14)) = BitVec.ofNat 64 (if reqNeNorm then 1 else 0) ∧
              s.cpu.mem.canRead (BitVec.ofNat 64 (CFG_VADDR + 8 * 14)) 8 = true)
    (hread : s.cpu.mem.canRead inPtr totBytes = true) (hfb : s.cpu.mem.readBytes inPtr totBytes = surfacesToBytes frame)
    (hcont : ∀ s', s'.cpu.status = .Running → s'.cpu.mem = s.cpu.mem → s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      CalleeSavedEq s s' → s'.cpu.readReg64 .x15 = inPtr →
      ((s'.cpu.pc = pcAt pcErrNan ∧ reqNonNaN = true ∧ ¬ InputsNonNaN frame) ∨
       (s'.cpu.pc = pcAt pcErrNeNorm ∧ (reqNonNaN = false ∨ InputsNonNaN frame) ∧ reqNeNorm = true ∧ ¬ InputsNeNorm frame) ∨
       (s'.cpu.pc = pcAt (pc0 + 31) ∧ FramePreconditionsOk reqNonNaN reqNeNorm frame)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hPass2 : ∀ s2 : VaneState, s2.cpu.status = .Running → s2.cpu.pc = pcAt (pc0 + 14) → s2.cpu.mem = s.cpu.mem →
      s2.cpu.os = s.cpu.os → s2.dev = s.dev → CalleeSavedEq s s2 → s2.cpu.readReg64 .x15 = inPtr →
      (reqNonNaN = false ∨ InputsNonNaN frame) → VaneServerStepReachesTrace target done s2 tr := by
    intro s2 hrun2 hpc2 hmem2 hos2 hdev2 hcs2 hx15_2 hNanOk
    have hx19_2 : s2.cpu.readReg64 .x19 = BitVec.ofNat 64 CFG_VADDR := (hcs2 19#5 (by simp)).trans hx19
    refine step_ldr64 (pc0 + 14) .x11 .x19 0x70#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 14)) (BitVec.ofNat 64 (if reqNeNorm then 1 else 0))
      hrun2 hpc2 (hmem2 ▸ hF.fetch 14 (by omega)) (by rw [hx19_2]; exact cfgAddr_eq 14) (hmem2 ▸ hcfg14.2) (hmem2 ▸ hcfg14.1) ?_ rfl
    cases hNe : reqNeNorm with
    | false =>
      refine step_cbz_true (pc0 + 15) (pc0 + 31) .x11 0x40#64 hrun2 rfl (hmem2 ▸ hF.fetch 15 (by omega))
        (by simp [readReg64_writeReg64_gpr]) ?_ (by simpa [show pc0 + 15 + 16 = pc0 + 31 by omega] using pcAt_add_k (pc0 + 15) 16)
      apply with_state; intro s' hs'
      exact hcont s' (by rw [hs']; exact hrun2) (by rw [hs']; exact hmem2) (by rw [hs']; exact hos2) (by rw [hs']; exact hdev2)
        (fun r hr => by rw [hs']; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (simp only [setPC_readReg64, readReg64_writeReg64_gpr]; exact hcs2 _ (by simp)))
        (by rw [hs']; simp [readReg64_writeReg64_gpr, hx15_2])
        (Or.inr (Or.inr ⟨by rw [hs']; rfl, ⟨fun h => hNanOk.elim (fun hf => by rw [hf] at h; cases h) id, fun h => by rw [hNe] at h; cases h⟩⟩))
    | true =>
      refine step_cbz_false (pc0 + 15) .x11 0x40#64 hrun2 rfl (hmem2 ▸ hF.fetch 15 (by omega)) (by simp [readReg64_writeReg64_gpr]) ?_
      refine step_movReg (pc0 + 16) .x9 .x15 inPtr hrun2 rfl (hmem2 ▸ hF.fetch 16 (by omega)) (by simp [readReg64_writeReg64_gpr, hx15_2]) ?_
      refine step_ldr64 (pc0 + 17) .x10 .x19 0x30#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 6)) (BitVec.ofNat 64 totBytes)
        hrun2 rfl (hmem2 ▸ hF.fetch 17 (by omega)) (by simp [readReg64_writeReg64_gpr, hx19_2]; exact cfgAddr_eq 6)
        (by simpa [hmem2] using hcfg6.2) (by simpa [hmem2] using hcfg6.1) ?_ rfl
      refine step_movz (pc0 + 18) .x12 0x7fff#16 0 0x7fff#64 hrun2 rfl (hmem2 ▸ hF.fetch 18 (by omega)) ?_ rfl
      refine step_movz (pc0 + 19) .x13 0x7c00#16 0 0x7c00#64 hrun2 rfl (hmem2 ▸ hF.fetch 19 (by omega)) ?_ rfl
      refine step_movz (pc0 + 20) .x14 0x8000#16 0 0x8000#64 hrun2 rfl (hmem2 ▸ hF.fetch 20 (by omega)) ?_ rfl
      apply with_state; intro sL hsL
      refine check_nenorm_loop_core (totBytes := totBytes) (inPtr := inPtr) (frameBytes := surfacesToBytes frame)
        (totBytes / 2) (i := 0) hTotLt (by omega) (by rw [hsL]; exact hrun2) (by rw [hsL]; rfl) (by rw [hsL]; exact hmem2 ▸ hF)
        (by rw [hsL]; simp [readReg64_writeReg64_gpr, hx15_2]) (by rw [hsL]; simp [readReg64_writeReg64_gpr])
        (by rw [hsL, show 2 * (totBytes / 2) = totBytes by omega]; simp [readReg64_writeReg64_gpr])
        (by rw [hsL]; simp [readReg64_writeReg64_gpr]) (by rw [hsL]; simp [readReg64_writeReg64_gpr])
        (by rw [hsL]; simp [readReg64_writeReg64_gpr]) (by simpa [hsL, hmem2] using hread) (by simpa [hsL, hmem2] using hfb) ?_
      intro s' hrun' hmem' hos' hdev' hcs' hx15' hres'
      have hcsC : CalleeSavedEq s s' := fun r hr => (hcs' r hr).trans (by
        rw [hsL]; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> (simp only [setPC_readReg64, readReg64_writeReg64_gpr]; exact hcs2 _ (by simp)))
      have hNeIff := bytesPassCheckMode_two_iff_inputsNeNorm frame
      unfold bytesPassCheckMode at hNeIff; simp only [show ¬(2 = 0) by decide, show ¬(2 = 1) by decide, ↓reduceIte] at hNeIff
      exact hcont s' hrun' (hmem'.trans (by rw [hsL]; exact hmem2)) (hos'.trans (by rw [hsL]; exact hos2)) (hdev'.trans (by rw [hsL]; exact hdev2)) hcsC hx15'
        (hres'.elim (fun ⟨hp, ha⟩ => Or.inr (Or.inr ⟨hp, ⟨fun h => hNanOk.elim (fun hf => by rw [hf] at h; cases h) id, fun _ => hNeIff.mp fun j hj => ha j (Nat.zero_le _) hj⟩⟩))
          (fun ⟨hp, hn⟩ => Or.inr (Or.inl ⟨hp, hNanOk, hNe, fun h => hn fun j _ hj => hNeIff.mpr h j hj⟩)))
  refine step_ldr64 pc0 .x11 .x19 0x58#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 11)) (BitVec.ofNat 64 (if reqNonNaN then 1 else 0))
    hrun hpc (hF.fetch 0 (by omega)) (by rw [hx19]; exact cfgAddr_eq 11) hcfg11.2 hcfg11.1 ?_ rfl
  cases hNan : reqNonNaN with
  | false =>
    refine step_cbz_true (pc0 + 1) (pc0 + 14) .x11 0x34#64 hrun rfl (hF.fetch 1 (by omega)) (by simp [readReg64_writeReg64_gpr]) ?_
      (by simpa [show pc0 + 1 + 13 = pc0 + 14 by omega] using pcAt_add_k (pc0 + 1) 13)
    apply with_state; intro s2 hs2
    exact hPass2 s2 (by rw [hs2]; exact hrun) (by rw [hs2]; rfl) (by rw [hs2]; rfl) (by rw [hs2]; rfl) (by rw [hs2])
      (fun r hr => by rw [hs2]; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, hx15]) (Or.inl hNan)
  | true =>
    refine step_cbz_false (pc0 + 1) .x11 0x34#64 hrun rfl (hF.fetch 1 (by omega)) (by simp [readReg64_writeReg64_gpr]) ?_
    refine step_movReg (pc0 + 2) .x9 .x15 inPtr hrun rfl (hF.fetch 2 (by omega)) (by simp [readReg64_writeReg64_gpr, hx15]) ?_
    refine step_ldr64 (pc0 + 3) .x10 .x19 0x30#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 6)) (BitVec.ofNat 64 totBytes)
      hrun rfl (hF.fetch 3 (by omega)) (by simp [readReg64_writeReg64_gpr, hx19]; exact cfgAddr_eq 6) hcfg6.2 hcfg6.1 ?_ rfl
    refine step_movz (pc0 + 4) .x12 0x7fff#16 0 0x7fff#64 hrun rfl (hF.fetch 4 (by omega)) ?_ rfl
    refine step_movz (pc0 + 5) .x13 0x7c00#16 0 0x7c00#64 hrun rfl (hF.fetch 5 (by omega)) ?_ rfl
    apply with_state; intro sL hsL
    refine check_nan_loop_core (totBytes := totBytes) (inPtr := inPtr) (frameBytes := surfacesToBytes frame)
      (totBytes / 2) (i := 0) hTotLt (by omega) (by rw [hsL]; exact hrun) (by rw [hsL]; rfl) (by rw [hsL]; exact hF)
      (by rw [hsL]; simp [readReg64_writeReg64_gpr, hx15]) (by rw [hsL]; simp [readReg64_writeReg64_gpr])
      (by rw [hsL, show 2 * (totBytes / 2) = totBytes by omega]; simp [readReg64_writeReg64_gpr])
      (by rw [hsL]; simp [readReg64_writeReg64_gpr]) (by rw [hsL]; simp [readReg64_writeReg64_gpr])
      (by simpa [hsL] using hread) (by simpa [hsL] using hfb) ?_
    intro s' hrun' hmem' hos' hdev' hcs' hx15' hres'
    have hcsC : CalleeSavedEq s s' := fun r hr => (hcs' r hr).trans (by rw [hsL]; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [readReg64_writeReg64_gpr])
    have hNanIff := bytesPassCheckMode_one_iff_inputsNonNaN frame
    unfold bytesPassCheckMode at hNanIff; simp only [show ¬(1 = 0) by decide, ↓reduceIte] at hNanIff
    rcases hres' with ⟨hpc', hall⟩ | ⟨hpc', hnot⟩
    · exact hPass2 s' hrun' hpc' (hmem'.trans (by rw [hsL]; rfl)) (hos'.trans (by rw [hsL]; rfl)) (hdev'.trans (by rw [hsL])) hcsC hx15'
        (Or.inr (hNanIff.mp fun j hj => hall j (Nat.zero_le _) hj))
    · exact hcont s' hrun' (hmem'.trans (by rw [hsL]; rfl)) (hos'.trans (by rw [hsL]; rfl)) (hdev'.trans (by rw [hsL])) hcsC hx15'
        (Or.inl ⟨hpc', hNan, fun h => hnot fun j _ hj => hNanIff.mpr h j hj⟩)

-- ============================================================================
-- 3. Shared 20-Byte Wire Response Builders (`onnxBuildSlotDoneAndErrRespAsm`)
-- ============================================================================

/-- Instruction table for the 24-instruction `onnxBuildSlotDoneAndErrRespAsm` block (`slot_done .. send_resp_20`). -/
@[expose] def resp20Instr : Nat → Arm64.Instr
  | 0  => .moveWide .W64 .MOVZ .x10 0x81#16 0
  | 1  => .str .W32 .x10 (.Offset .x15 0x20#64)
  | 2  => .str .W32 .xzr (.Offset .x15 0x24#64)
  | 3  => .ldr .W64 .X64 false .x10 (.Offset .x15 8#64)
  | 4  => .str .X64 .x10 (.Offset .x15 0x28#64)
  | 5  => .str .W32 .x9 (.Offset .x15 0x30#64)
  | 6  => .b 0x3c#64
  | 7  => .moveWide .W64 .MOVZ .x11 1#16 0
  | 8  => .b 0x18#64
  | 9  => .moveWide .W64 .MOVZ .x11 2#16 0
  | 10 => .b 0x10#64
  | 11 => .moveWide .W64 .MOVZ .x11 3#16 0
  | 12 => .b 0x8#64
  | 13 => .moveWide .W64 .MOVZ .x11 5#16 0
  | 14 => .ldr .W64 .X64 false .x15 (.Offset .x19 0x78#64)
  | 15 => .moveWide .W64 .MOVZ .x10 0xff#16 0
  | 16 => .str .W32 .x10 (.Offset .x15 0x20#64)
  | 17 => .str .W32 .xzr (.Offset .x15 0x24#64)
  | 18 => .ldr .W64 .X64 false .x10 (.Offset .x15 8#64)
  | 19 => .str .X64 .x10 (.Offset .x15 0x28#64)
  | 20 => .str .W32 .x11 (.Offset .x15 0x30#64)
  | 21 => .addSubImm .W64 .ADD .x9 .x15 32#12 false
  | 22 => .moveWide .W64 .MOVZ .x10 20#16 0
  | 23 => .moveWide .W64 .MOVN .x14 3#16 0
  | _  => .b 0#64

/-- Compact fetch witness for `onnxBuildSlotDoneAndErrRespAsm` starting at `pcBase` (`slot_done`). -/
abbrev Resp20Fetches (m : Arm64.Memory) (pcBase : Nat) : Prop :=
  ∀ k < 24, baseCpuProgram.fetchMem m (pcAt (pcBase + k)) = some (resp20Instr k)

private theorem store_resp20_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pc0 : Nat} {payReg : BitVec 5} {reqBuf : BitVec 64} {tag payload : UInt32} {reqId : UInt64}
    {s : VaneState} {tr : List VaneEffect} (hPayNe : payReg ≠ 10#5 ∧ payReg ≠ 31#5)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt pc0)
    (hF : ∀ m', MemFramePreserved s.cpu.mem m' →
      baseCpuProgram.fetchMem m' (pcAt pc0) = some (.str .W32 .x10 (.Offset .x15 0x20#64)) ∧
      baseCpuProgram.fetchMem m' (pcAt (pc0 + 1)) = some (.str .W32 .xzr (.Offset .x15 0x24#64)) ∧
      baseCpuProgram.fetchMem m' (pcAt (pc0 + 2)) = some (.ldr .W64 .X64 false .x10 (.Offset .x15 8#64)) ∧
      baseCpuProgram.fetchMem m' (pcAt (pc0 + 3)) = some (.str .X64 .x10 (.Offset .x15 0x28#64)) ∧
      baseCpuProgram.fetchMem m' (pcAt (pc0 + 4)) = some (.str .W32 (.gpr payReg) (.Offset .x15 0x30#64)))
    (hx15 : s.cpu.readReg64 .x15 = reqBuf) (hx10 : (s.cpu.readReg64 .x10).truncate 32 = tag.toBitVec)
    (hPay : (s.cpu.readReg64 (.gpr payReg)).truncate 32 = payload.toBitVec)
    (hReqIdRd : s.cpu.mem.canRead (reqBuf + 8#64) 8 = true) (hReqId : s.cpu.mem.read64 (reqBuf + 8#64) = reqId.toBitVec)
    (hCanWr20 : s.cpu.mem.canWrite (reqBuf + 32#64) 20 = true)
    (hcont : ∀ s', s'.cpu.status = .Running → s'.cpu.pc = pcAt (pc0 + 5) → s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      (∀ a, (∀ j < 20, a ≠ reqBuf + 32#64 + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.mem.readBytes (reqBuf + 32#64) 20 = encodePacketHeader { tag := tag, flags := 0, reqId := reqId } ++ encodeU32LE payload →
      s'.cpu.readReg64 .x15 = reqBuf → CalleeSavedEq s s' → VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  let base := reqBuf + 32#64
  have h36 : base + 4#64 = reqBuf + 0x24#64 := by rw [BitVec.add_assoc]; rfl
  have h40 : base + 8#64 = reqBuf + 0x28#64 := by rw [BitVec.add_assoc]; rfl
  have h48 : base + 16#64 = reqBuf + 0x30#64 := by rw [BitVec.add_assoc]; rfl
  have ⟨hw1, hwR1⟩ := canWrite_split_add (a := 4) (b := 16) hCanWr20
  have ⟨hw2_0, hwR2⟩ := canWrite_split_add (a := 4) (b := 12) hwR1
  have ⟨hw3_0, hw4_0⟩ := canWrite_split_add (a := 8) (b := 4) hwR2
  let m1 := s.cpu.mem.write32 base tag.toBitVec
  have hf1 : MemFramePreserved s.cpu.mem m1 := memFramePreserved_write32 _ hw1
  have hw2 : m1.canWrite (base + 4#64) 4 = true := hf1.canWrite hw2_0
  let m2 := m1.write32 (base + 4#64) 0#32
  have hf2 : MemFramePreserved s.cpu.mem m2 := hf1.trans (memFramePreserved_write32 _ hw2)
  have ha8 : base + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 = base + 8#64 := by rw [BitVec.add_assoc]; rfl
  have ha16 : base + BitVec.ofNat 64 4 + BitVec.ofNat 64 4 + BitVec.ofNat 64 8 = base + 16#64 := by rw [ha8, BitVec.add_assoc]; rfl
  have hw3 : m2.canWrite (base + 8#64) 8 = true := hf2.canWrite (ha8 ▸ hw3_0)
  let m3 := m2.write64 (base + 8#64) reqId.toBitVec
  have hf3 : MemFramePreserved s.cpu.mem m3 := hf2.trans (memFramePreserved_write64 _ hw3)
  have hw4 : m3.canWrite (base + 16#64) 4 = true := hf3.canWrite (ha16 ▸ hw4_0)
  let m4 := m3.write32 (base + 16#64) payload.toBitVec
  have hf4 : MemFramePreserved s.cpu.mem m4 := hf3.trans (memFramePreserved_write32 _ hw4)
  have hOut : ∀ a, (∀ j < 20, a ≠ base + BitVec.ofNat 64 j) → m4.read8 a = s.cpu.mem.read8 a := fun a ha => by
    have hD : ∀ o l, o + l ≤ 20 → ∀ j < l, a ≠ base + BitVec.ofNat 64 o + BitVec.ofNat 64 j := fun o l hl j hj => by
      rw [bv64_add_ofNat_eq]; exact ha (o + j) (by omega)
    rw [read8_write32_ne m3 _ (hD 16 4 (by omega)), read8_write64_ne m2 _ (hD 8 8 (by omega)),
        read8_write32_ne m1 _ (hD 4 4 (by omega)), read8_write32_ne s.cpu.mem _ (fun j hj => ha j (by omega))]
  have hReqId2 : m2.read64 (reqBuf + 8#64) = reqId.toBitVec := by
    rw [← hReqId]; apply read64_eq_of_read8; intro b hb
    rw [read8_write32_ne m1 _ (fun j hj => by
          rw [h36, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, show (0x24#64 : BitVec 64) = BitVec.ofNat 64 36 from rfl,
              bv64_add_ofNat_eq, bv64_add_ofNat_eq]; exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)),
        read8_write32_ne s.cpu.mem _ (fun j hj => by
          dsimp only [base]; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl,
              bv64_add_ofNat_eq, bv64_add_ofNat_eq]; exact bv64_add_ne_of_lt (by omega) (by omega) (by omega))]
  refine step_str32 pc0 .x10 .x15 0x20#64 base tag.toBitVec hrun hpc (hF _ (MemFramePreserved.refl _)).1 (by rw [hx15]) hx10 hw1 ?_ rfl
  apply with_state; intro s1 hs1
  have h1m : s1.cpu.mem = m1 := by rw [hs1]; rfl
  have h1x : s1.cpu.readReg64 .x15 = reqBuf := by rw [hs1]; simp [hx15]
  refine step_str32 (pc0 + 1) .xzr .x15 0x24#64 (base + 4#64) 0#32 (by rw [hs1]; exact hrun) (by rw [hs1]; rfl)
    (h1m ▸ (hF m1 hf1).2.1) (by rw [h1x, h36]) rfl (h1m ▸ hw2) ?_ rfl
  apply with_state; intro s2 hs2
  have h2m : s2.cpu.mem = m2 := by rw [hs2]; simp only [setPC_mem, setMem_mem, h1m]; rfl
  have h2x : s2.cpu.readReg64 .x15 = reqBuf := by rw [hs2]; simp [h1x]
  refine step_ldr64 (pc0 + 2) .x10 .x15 8#64 (reqBuf + 8#64) reqId.toBitVec (by rw [hs2, hs1]; exact hrun) (by rw [hs2]; rfl)
    (h2m ▸ (hF m2 hf2).2.2.1) (by rw [h2x]) (h2m ▸ hf2.canRead hReqIdRd) (h2m ▸ hReqId2) ?_ rfl
  refine step_str64 (pc0 + 3) .x10 .x15 0x28#64 (base + 8#64) reqId.toBitVec (by rw [hs2, hs1]; exact hrun) rfl
    (h2m ▸ (hF m2 hf2).2.2.2.1) (by simp [readReg64_writeReg64_gpr, h2x, h40]) (by simp [readReg64_writeReg64_gpr]) (by simpa [h2m] using hw3) ?_ rfl
  apply with_state; intro s3 hs3
  have h3m : s3.cpu.mem = m3 := by rw [hs3]; simp only [setPC_mem, setMem_mem, writeReg64_mem, h2m]; rfl
  have h3x : s3.cpu.readReg64 .x15 = reqBuf := by rw [hs3]; simp [readReg64_writeReg64_gpr, h2x]
  refine step_str32 (pc0 + 4) (.gpr payReg) .x15 0x30#64 (base + 16#64) payload.toBitVec (by rw [hs3, hs2, hs1]; exact hrun) (by rw [hs3]; rfl)
    (h3m ▸ (hF m3 hf3).2.2.2.2) (by rw [h3x, h48])
    (by rw [hs3]; simp only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_ne hPayNe.1, hs2, hs1, hPay]) (h3m ▸ hw4) ?_ rfl
  apply with_state; intro s' hs'
  have hsm : s'.cpu.mem = m4 := by rw [hs']; simp only [setPC_mem, setMem_mem, h3m]; rfl
  exact hcont s' (by rw [hs', hs3, hs2, hs1]; exact hrun) (by rw [hs']; rfl) (by rw [hs', hs3, hs2, hs1]; rfl) (by rw [hs', hs3, hs2, hs1])
    (hsm ▸ hf4) (fun a ha => by rw [hsm]; exact hOut a ha) (by rw [hsm]; exact write_resp20_readBytes s.cpu.mem base tag payload reqId)
    (by rw [hs']; simp [h3x]) (fun r hr => by rw [hs', hs3, hs2, hs1]; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [readReg64_writeReg64_gpr])

theorem send_resp_20_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcBase : Nat} {reqBuf : BitVec 64} {s : VaneState} {tr : List VaneEffect}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt (pcBase + 21))
    (hF : Resp20Fetches s.cpu.mem pcBase) (hx15 : s.cpu.readReg64 .x15 = reqBuf)
    (hcont : ∀ sW, sW.cpu.status = .Running → sW.cpu.pc = pcAt (pcBase + 24) →
      sW.cpu.mem = s.cpu.mem → sW.cpu.os = s.cpu.os → sW.dev = s.dev →
      sW.cpu.readReg64 .x9 = reqBuf + 32#64 → sW.cpu.readReg64 .x10 = 20#64 → sW.cpu.readReg64 .x14 = -EINTR →
      CalleeSavedEq s sW → VaneServerStepReachesTrace target done sW tr) :
    VaneServerStepReachesTrace target done s tr := by
  refine step_addImm (pcBase + 21) .x9 .x15 32#12 false (reqBuf + 32#64) hrun hpc (hF 21 (by omega)) (by simp [hx15]) ?_
  refine step_movz (pcBase + 22) .x10 20#16 0 20#64 hrun rfl (hF 22 (by omega)) ?_ rfl
  refine step_movn (pcBase + 23) .x14 3#16 0 (-EINTR) hrun rfl (hF 23 (by omega)) ?_ neg_eintr_eq_movn3_local
  apply with_state; intro sW hsW
  exact hcont sW (by rw [hsW]; exact hrun) (by rw [hsW]; rfl) (by rw [hsW]; rfl) (by rw [hsW]; rfl) (by rw [hsW])
    (by rw [hsW]; simp [readReg64_writeReg64_gpr]) (by rw [hsW]; simp [readReg64_writeReg64_gpr])
    (by rw [hsW]; simp [readReg64_writeReg64_gpr])
    (fun r hr => by rw [hsW]; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [readReg64_writeReg64_gpr])

theorem build_err_and_send_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcBase : Nat} {reqBuf : BitVec 64} {reqId : UInt64} {errCode : UInt32} {s : VaneState} {tr : List VaneEffect}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt (pcBase + 14))
    (hF : ∀ m', MemFramePreserved s.cpu.mem m' → Resp20Fetches m' pcBase)
    (hx19 : s.cpu.readReg64 .x19 = BitVec.ofNat 64 CFG_VADDR) (hx11 : s.cpu.readReg64 .x11 = errCode.toBitVec.zeroExtend 64)
    (hcfg15 : s.cpu.mem.read64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 15)) = reqBuf ∧ s.cpu.mem.canRead (BitVec.ofNat 64 (CFG_VADDR + 8 * 15)) 8 = true)
    (hReqIdRd : s.cpu.mem.canRead (reqBuf + 8#64) 8 = true) (hReqId : s.cpu.mem.read64 (reqBuf + 8#64) = reqId.toBitVec)
    (hCanWr20 : s.cpu.mem.canWrite (reqBuf + 32#64) 20 = true)
    (hcont : ∀ sW, sW.cpu.status = .Running → sW.cpu.pc = pcAt (pcBase + 24) → sW.cpu.os = s.cpu.os → sW.dev = s.dev →
      MemFramePreserved s.cpu.mem sW.cpu.mem →
      (∀ a, (∀ j < 20, a ≠ reqBuf + 32#64 + BitVec.ofNat 64 j) → sW.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      sW.cpu.mem.readBytes (reqBuf + 32#64) 20 = encodeErrResponse reqId errCode →
      sW.cpu.readReg64 .x9 = reqBuf + 32#64 → sW.cpu.readReg64 .x10 = 20#64 → sW.cpu.readReg64 .x14 = -EINTR →
      CalleeSavedEq s sW → VaneServerStepReachesTrace target done sW tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hF0 := hF s.cpu.mem (MemFramePreserved.refl _)
  refine step_ldr64 (pcBase + 14) .x15 .x19 0x78#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 15)) reqBuf
    hrun hpc (hF0 14 (by omega)) (by rw [hx19]; exact cfgAddr_eq 15) hcfg15.2 hcfg15.1 ?_ rfl
  refine step_movz (pcBase + 15) .x10 0xff#16 0 0xff#64 hrun rfl (hF0 15 (by omega)) ?_ rfl
  apply with_state; intro s2 hs2
  refine store_resp20_core (pc0 := pcBase + 16) (payReg := 11#5) (reqBuf := reqBuf) (tag := TAG_ERR) (payload := errCode)
    (reqId := reqId) (by decide) (by rw [hs2]; exact hrun) (by rw [hs2]; rfl)
    (fun m' hf => let f := hF m' (by rw [hs2] at hf; exact hf); ⟨f 16 (by omega), f 17 (by omega), f 18 (by omega), f 19 (by omega), f 20 (by omega)⟩)
    (by rw [hs2]; simp [readReg64_writeReg64_gpr]) (by rw [hs2]; simp [readReg64_writeReg64_gpr]; rfl)
    (by rw [hs2]; simp [readReg64_writeReg64_gpr, hx11]) (by rw [hs2]; exact hReqIdRd) (by rw [hs2]; exact hReqId) (by rw [hs2]; exact hCanWr20) ?_
  intro sSend hrunS hpcS hosS hdevS hfrS houtS hrespS hx15S hcsS
  refine send_resp_20_core (pcBase := pcBase) (reqBuf := reqBuf) hrunS
    (by simpa [show pcBase + 16 + 5 = pcBase + 21 by omega] using hpcS) (hF sSend.cpu.mem (by rw [hs2] at hfrS; exact hfrS)) hx15S ?_
  intro sW hrunW hpcW hmemW hosW hdevW hx9W hx10W hx14W hcsW
  exact hcont sW hrunW hpcW (hosW.trans (hosS.trans (by rw [hs2]; rfl))) (hdevW.trans (hdevS.trans (by rw [hs2])))
    (hmemW ▸ by rw [hs2] at hfrS; exact hfrS) (fun a ha => by rw [hmemW, houtS a ha, hs2]; rfl)
    (by rw [hmemW]; simpa [encodeErrResponse, encodeVaneResponse] using hrespS) hx9W hx10W hx14W
    (fun r hr => (hcsW r hr).trans ((hcsS r hr).trans (by rw [hs2]; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [readReg64_writeReg64_gpr])))

theorem build_slot_done_and_send_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcBase : Nat} {reqBuf : BitVec 64} {reqId : UInt64} {shmSlotIdx : UInt32} {s : VaneState} {tr : List VaneEffect}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt pcBase)
    (hF : ∀ m', MemFramePreserved s.cpu.mem m' → Resp20Fetches m' pcBase)
    (hx15 : s.cpu.readReg64 .x15 = reqBuf) (hx9 : s.cpu.readReg64 .x9 = shmSlotIdx.toBitVec.zeroExtend 64)
    (hReqIdRd : s.cpu.mem.canRead (reqBuf + 8#64) 8 = true) (hReqId : s.cpu.mem.read64 (reqBuf + 8#64) = reqId.toBitVec)
    (hCanWr20 : s.cpu.mem.canWrite (reqBuf + 32#64) 20 = true)
    (hcont : ∀ sW, sW.cpu.status = .Running → sW.cpu.pc = pcAt (pcBase + 24) → sW.cpu.os = s.cpu.os → sW.dev = s.dev →
      MemFramePreserved s.cpu.mem sW.cpu.mem →
      (∀ a, (∀ j < 20, a ≠ reqBuf + 32#64 + BitVec.ofNat 64 j) → sW.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      sW.cpu.mem.readBytes (reqBuf + 32#64) 20 = encodeVaneResponse (.slotDone reqId shmSlotIdx) →
      sW.cpu.readReg64 .x9 = reqBuf + 32#64 → sW.cpu.readReg64 .x10 = 20#64 → sW.cpu.readReg64 .x14 = -EINTR →
      CalleeSavedEq s sW → VaneServerStepReachesTrace target done sW tr) :
    VaneServerStepReachesTrace target done s tr := by
  refine step_movz pcBase .x10 0x81#16 0 0x81#64 hrun hpc (hF _ (MemFramePreserved.refl _) 0 (by omega)) ?_ rfl
  apply with_state; intro s1 hs1
  refine store_resp20_core (pc0 := pcBase + 1) (payReg := 9#5) (reqBuf := reqBuf) (tag := TAG_SLOT_DONE) (payload := shmSlotIdx)
    (reqId := reqId) (by decide) (by rw [hs1]; exact hrun) (by rw [hs1]; rfl)
    (fun m' hf => let f := hF m' (by rw [hs1] at hf; exact hf); ⟨f 1 (by omega), f 2 (by omega), f 3 (by omega), f 4 (by omega), f 5 (by omega)⟩)
    (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx15]) (by rw [hs1]; simp [readReg64_writeReg64_gpr]; rfl)
    (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx9]) (by rw [hs1]; exact hReqIdRd) (by rw [hs1]; exact hReqId) (by rw [hs1]; exact hCanWr20) ?_
  intro sBr hrunB hpcB hosB hdevB hfrB houtB hrespB hx15B hcsB
  have hFB := hF sBr.cpu.mem (by rw [hs1] at hfrB; exact hfrB)
  refine step_b (pcBase + 6) (pcBase + 21) 0x3c#64 hrunB (by simpa [show pcBase + 1 + 5 = pcBase + 6 by omega] using hpcB)
    (hFB 6 (by omega)) ?_ (by simpa [show pcBase + 6 + 15 = pcBase + 21 by omega] using pcAt_add_k (pcBase + 6) 15)
  apply with_state; intro sSend hsSend
  refine send_resp_20_core (pcBase := pcBase) (reqBuf := reqBuf) (by rw [hsSend]; exact hrunB)
    (by rw [hsSend]; rfl) (by rw [hsSend]; exact hFB) (by rw [hsSend]; exact hx15B) ?_
  intro sW hrunW hpcW hmemW hosW hdevW hx9W hx10W hx14W hcsW
  exact hcont sW hrunW hpcW (hosW.trans (by rw [hsSend]; exact hosB.trans (by rw [hs1]; rfl)))
    (hdevW.trans (by rw [hsSend]; exact hdevB.trans (by rw [hs1])))
    (by rw [hmemW, hsSend]; rw [hs1] at hfrB; exact hfrB)
    (fun a ha => by rw [hmemW, hsSend]; exact (houtB a ha).trans (by rw [hs1]; rfl))
    (by rw [hmemW, hsSend]; simpa [encodeVaneResponse] using hrespB) hx9W hx10W hx14W
    (fun r hr => (hcsW r hr).trans (by rw [hsSend]; exact (hcsB r hr).trans (by rw [hs1]; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [readReg64_writeReg64_gpr])))

-- ============================================================================
-- 4. Shared Request Header & Payload Read-Loop Setup
-- ============================================================================

/-- 5-instruction `read_hdr_loop` setup (`pcReq .. pcReq + 4` → `pcReq + 5`). -/
theorem req_hdr_setup_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcReq : Nat} {reqBuf : BitVec 64} {s : VaneState} {tr : List VaneEffect}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt pcReq) (hx19 : s.cpu.readReg64 .x19 = BitVec.ofNat 64 CFG_VADDR)
    (hcfg15 : s.cpu.mem.read64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 15)) = reqBuf ∧ s.cpu.mem.canRead (BitVec.ofNat 64 (CFG_VADDR + 8 * 15)) 8 = true)
    (f0 : baseCpuProgram.fetchMem s.cpu.mem (pcAt pcReq) = some (.ldr .W64 .X64 false .x15 (.Offset .x19 0x78#64)))
    (f1 : baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcReq + 1)) = some (.logicalShift .W64 .ORR .x9 .xzr .x15 .LSL 0))
    (f2 : baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcReq + 2)) = some (.moveWide .W64 .MOVZ .x10 16#16 0))
    (f3 : baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcReq + 3)) = some (.moveWide .W64 .MOVZ .x11 0#16 0))
    (f4 : baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcReq + 4)) = some (.moveWide .W64 .MOVN .x14 3#16 0))
    (hcont : ∀ sPre, sPre.cpu.status = .Running → sPre.cpu.pc = pcAt (pcReq + 5) → sPre.cpu.mem = s.cpu.mem → sPre.cpu.os = s.cpu.os → sPre.dev = s.dev →
      sPre.cpu.readReg64 .x15 = reqBuf → sPre.cpu.readReg64 .x9 = reqBuf → sPre.cpu.readReg64 .x10 = 16#64 →
      sPre.cpu.readReg64 .x11 = 0#64 → sPre.cpu.readReg64 .x14 = -EINTR → CalleeSavedEq s sPre → VaneServerStepReachesTrace target done sPre tr) :
    VaneServerStepReachesTrace target done s tr := by
  refine step_ldr64 pcReq .x15 .x19 0x78#64 (BitVec.ofNat 64 (CFG_VADDR + 8 * 15)) reqBuf hrun hpc f0 (by rw [hx19]; exact cfgAddr_eq 15) hcfg15.2 hcfg15.1 ?_ rfl
  refine step_movReg (pcReq + 1) .x9 .x15 reqBuf hrun rfl f1 (by simp [readReg64_writeReg64_gpr]) ?_
  refine step_movz (pcReq + 2) .x10 16#16 0 16#64 hrun rfl f2 ?_ rfl
  refine step_movz (pcReq + 3) .x11 0#16 0 0#64 hrun rfl f3 ?_ rfl
  refine step_movn (pcReq + 4) .x14 3#16 0 (-EINTR) hrun rfl f4 ?_ neg_eintr_eq_movn3_local
  apply with_state; intro sPre hsPre
  exact hcont sPre (by rw [hsPre]; exact hrun) (by rw [hsPre]; rfl) (by rw [hsPre]; rfl) (by rw [hsPre]; rfl) (by rw [hsPre])
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
    (fun r hr => by rw [hsPre]; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [readReg64_writeReg64_gpr])

/-- 6-instruction `TAG_RUN_SLOT` accept + `read_payload_loop` setup (`pcTag .. pcTag + 5` → `pcTag + 6`). -/
theorem req_payload_setup_core {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {pcTag : Nat} {offBadTag reqBuf : BitVec 64} {s : VaneState} {tr : List VaneEffect}
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt pcTag) (hx15 : s.cpu.readReg64 .x15 = reqBuf)
    (hTagRd : s.cpu.mem.canRead reqBuf 4 = true) (hTag : s.cpu.mem.read32 reqBuf = TAG_RUN_SLOT.toBitVec)
    (f0 : baseCpuProgram.fetchMem s.cpu.mem (pcAt pcTag) = some (.ldr .W32 .W32 false .x9 (.Offset .x15 0#64)))
    (f1 : baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcTag + 1)) = some (.addSubImm .W64 .SUBS .xzr .x9 1#12 false))
    (f2 : baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcTag + 2)) = some (.bCond .NE offBadTag))
    (f3 : baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcTag + 3)) = some (.addSubImm .W64 .ADD .x9 .x15 16#12 false))
    (f4 : baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcTag + 4)) = some (.moveWide .W64 .MOVZ .x10 4#16 0))
    (f5 : baseCpuProgram.fetchMem s.cpu.mem (pcAt (pcTag + 5)) = some (.moveWide .W64 .MOVN .x14 3#16 0))
    (hcont : ∀ sPre, sPre.cpu.status = .Running → sPre.cpu.pc = pcAt (pcTag + 6) → sPre.cpu.mem = s.cpu.mem → sPre.cpu.os = s.cpu.os → sPre.dev = s.dev →
      sPre.cpu.readReg64 .x15 = reqBuf → sPre.cpu.readReg64 .x9 = reqBuf + 16#64 → sPre.cpu.readReg64 .x10 = 4#64 →
      sPre.cpu.readReg64 .x14 = -EINTR → CalleeSavedEq s sPre → VaneServerStepReachesTrace target done sPre tr) :
    VaneServerStepReachesTrace target done s tr := by
  refine step_ldr32 pcTag .x9 .x15 0#64 reqBuf TAG_RUN_SLOT.toBitVec hrun hpc f0 (by rw [hx15, BitVec.add_zero]) hTagRd hTag ?_ rfl
  refine step_cmpImm (pcTag + 1) .x9 1#12 false hrun rfl f1 ?_
  refine step_bCond_false (pcTag + 2) .NE offBadTag hrun rfl f2
    (by simp only [setPC_pstate_eq, setPState_pstate_eq, setPC_readReg64, readReg64_writeReg64_gpr,
          show (9#5 == 31#5) = false by decide, show (9#5 == 9#5) = true by decide, Bool.false_eq_true, ↓reduceIte]; decide) ?_
  refine step_addImm (pcTag + 3) .x9 .x15 16#12 false (reqBuf + 16#64) hrun rfl f3 (by simp [readReg64_writeReg64_gpr, hx15]) ?_
  refine step_movz (pcTag + 4) .x10 4#16 0 4#64 hrun rfl f4 ?_ rfl
  refine step_movn (pcTag + 5) .x14 3#16 0 (-EINTR) hrun rfl f5 ?_ neg_eintr_eq_movn3_local
  apply with_state; intro sPre hsPre
  exact hcont sPre (by rw [hsPre]; exact hrun) (by rw [hsPre]; rfl) (by rw [hsPre]; rfl) (by rw [hsPre]; rfl) (by rw [hsPre])
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr, hx15]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
    (by rw [hsPre]; simp [readReg64_writeReg64_gpr]) (by rw [hsPre]; simp [readReg64_writeReg64_gpr])
    (fun r hr => by rw [hsPre]; rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [readReg64_writeReg64_gpr])

end Vane.Proofs.Elf.Core.OnnxFramingComb
