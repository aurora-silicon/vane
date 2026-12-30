module


import all Vane.Proofs.Elf.Llm.StepRules
import all Vane.Proofs.Elf.Llm.LeafLoops
public import Vane.Proofs.Elf.Llm.LeafLoopsMem
public section

/-!
# Top-K Scan Helper Lemmas (`Vane.Proofs.Elf.LlmTopKLoopHelpers`)

Top-K slot/buffer representation, the strided logit reader, and the
store/key helper specifications for `Vane.Proofs.Elf.LlmTopKLoop`, in
the same namespace. The shift/update/loop specifications and
`fn_topk_scan_chunk_spec` remain in `LlmTopKLoop`.
-/

namespace Vane.Proofs.Elf.LlmTopKLoop

open Arm64
open Vane.Elf
open Vane.Spec
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmTopKProps
open Vane.Proofs.Elf.LlmLeafLoops

theorem bv64_add_ofNat' (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

-- ============================================================================
-- 1. Top-K Memory Representation & Strided Logit Reader
-- ============================================================================

/-- One 8-byte Top-K accumulator slot in memory at `addr`:
    `+0`: `tokenId : u32`, `+4`: `logitFp16 : u16`, `+6`: `orderKey : u16`. -/
@[expose]
def TopKSlotAt (m : Arm64.Memory) (addr : BitVec 64) (p : UInt16 × TopKEntry) : Prop :=
  m.read32 addr = p.2.tokenId.toBitVec ∧
  m.read16 (addr + 4#64) = p.2.logitFp16.toBitVec ∧
  m.read16 (addr + 6#64) = p.1.toBitVec

/-- All `acc.length` 8-byte Top-K slots starting at `bufAddr` match `acc`. -/
@[expose]
def TopKBufMatches (m : Arm64.Memory) (bufAddr : BitVec 64)
    (acc : List (UInt16 × TopKEntry)) : Prop :=
  ∀ i (hi : i < acc.length), TopKSlotAt m (bufAddr + BitVec.ofNat 64 (8 * i)) (acc[i]'hi)

/-- Read `n` 64 B-strided FP16 logits starting at `lmOutPtr`, paired with token IDs
    `candTok, candTok + 1, ..., candTok + n - 1`. -/
@[expose]
def memReadLmHeadLogits (m : Arm64.Memory) (lmOutPtr : BitVec 64)
    (candTok : Nat) : Nat → List (UInt32 × UInt16)
  | 0 => []
  | n + 1 =>
    (UInt32.ofNat candTok, UInt16.ofBitVec (m.read16 lmOutPtr)) ::
      memReadLmHeadLogits m (lmOutPtr + 64#64) (candTok + 1) n

theorem memReadLmHeadLogits_congr {m1 m2 : Arm64.Memory} {ptr : BitVec 64}
    {candTok n : Nat}
    (h : ∀ i < n, ∀ k < 2,
      m1.read8 (ptr + BitVec.ofNat 64 (64 * i + k)) =
      m2.read8 (ptr + BitVec.ofNat 64 (64 * i + k))) :
    memReadLmHeadLogits m1 ptr candTok n = memReadLmHeadLogits m2 ptr candTok n := by
  induction n generalizing ptr candTok with
  | zero => rfl
  | succ n' ih =>
    unfold memReadLmHeadLogits
    have hr16 : m1.read16 ptr = m2.read16 ptr :=
      read16_eq_of_read8 fun k hk => by
        simpa [Nat.mul_zero, Nat.zero_add] using h 0 (Nat.zero_lt_succ _) k hk
    rw [hr16]
    congr 1
    apply ih
    intro i hi k hk
    have haddr : ptr + 64#64 + BitVec.ofNat 64 (64 * i + k) =
        ptr + BitVec.ofNat 64 (64 * (i + 1) + k) := by
      rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, bv64_add_ofNat_eq]
      congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
    rw [haddr]
    exact h (i + 1) (Nat.succ_lt_succ hi) k hk

theorem topKSlotAt_of_read8_eq {m1 m2 : Arm64.Memory} {addr : BitVec 64}
    {p : UInt16 × TopKEntry}
    (h : ∀ k < 8, m2.read8 (addr + BitVec.ofNat 64 k) = m1.read8 (addr + BitVec.ofNat 64 k))
    (hs : TopKSlotAt m1 addr p) : TopKSlotAt m2 addr p := by
  rcases hs with ⟨h32, h16a, h16b⟩
  refine ⟨(read32_eq_of_read8 fun k hk => h k (by omega)).trans h32, ?_, ?_⟩
  · refine (read16_eq_of_read8 fun k hk => ?_).trans h16a
    have ha : addr + 4#64 + BitVec.ofNat 64 k = addr + BitVec.ofNat 64 (4 + k) := by
      rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat_eq]
    rw [ha]; exact h (4 + k) (by omega)
  · refine (read16_eq_of_read8 fun k hk => ?_).trans h16b
    have ha : addr + 6#64 + BitVec.ofNat 64 k = addr + BitVec.ofNat 64 (6 + k) := by
      rw [show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, bv64_add_ofNat_eq]
    rw [ha]; exact h (6 + k) (by omega)

theorem read64_extract_byte (m : Arm64.Memory) (src : BitVec 64) {k : Nat} (hk : k < 8) :
    (m.read64 src).extractLsb' (8 * k) 8 = m.read8 (src + BitVec.ofNat 64 k) := by
  unfold Mem.read64
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_append]
  match k with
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
  | _ + 8 => omega

theorem topKSlotAt_write64_copy {m : Arm64.Memory} {src dst : BitVec 64}
    {p : UInt16 × TopKEntry} (hs : TopKSlotAt m src p) :
    TopKSlotAt (m.write64 dst (m.read64 src)) dst p := by
  rcases hs with ⟨h32, h16a, h16b⟩
  have hbyte : ∀ k < 8,
      (m.write64 dst (m.read64 src)).read8 (dst + BitVec.ofNat 64 k) =
        m.read8 (src + BitVec.ofNat 64 k) := fun k hk => by
    rw [read8_write64_at m dst (m.read64 src) hk, read64_extract_byte m src hk]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (m.write64 dst (m.read64 src)).read32 dst = m.read32 src by
      unfold Mem.read32
      have h0 := hbyte 0 (by omega); have h1 := hbyte 1 (by omega)
      have h2 := hbyte 2 (by omega); have h3 := hbyte 3 (by omega)
      rw [h0, h1, h2, h3]]
    exact h32
  · rw [show (m.write64 dst (m.read64 src)).read16 (dst + 4#64) = m.read16 (src + 4#64) by
      unfold Mem.read16
      have ha : ∀ b : BitVec 64, b + 4#64 + 0#64 = b + BitVec.ofNat 64 4 ∧
          b + 4#64 + 1#64 = b + BitVec.ofNat 64 5 := fun b =>
        ⟨by simp, by rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl,
          show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_eq]⟩
      rw [(ha dst).1, (ha dst).2, (ha src).1, (ha src).2, hbyte 4 (by omega), hbyte 5 (by omega)]]
    exact h16a
  · rw [show (m.write64 dst (m.read64 src)).read16 (dst + 6#64) = m.read16 (src + 6#64) by
      unfold Mem.read16
      have ha : ∀ b : BitVec 64, b + 6#64 + 0#64 = b + BitVec.ofNat 64 6 ∧
          b + 6#64 + 1#64 = b + BitVec.ofNat 64 7 := fun b =>
        ⟨by simp, by rw [show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl,
          show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_eq]⟩
      rw [(ha dst).1, (ha dst).2, (ha src).1, (ha src).2, hbyte 6 (by omega), hbyte 7 (by omega)]]
    exact h16b

theorem topKSlotAt_store_parts (m : Arm64.Memory) (addr : BitVec 64)
    (tok : UInt32) (logit key : UInt16) :
    let m1 := m.write32 addr tok.toBitVec
    let m2 := m1.write16 (addr + 4#64) logit.toBitVec
    let m3 := m2.write16 (addr + 6#64) key.toBitVec
    TopKSlotAt m3 addr (key, { tokenId := tok, logitFp16 := logit }) ∧
    (∀ a, (∀ k < 8, a ≠ addr + BitVec.ofNat 64 k) → m3.read8 a = m.read8 a) := by
  dsimp only
  have hdisj : ∀ (i j : Nat), i < 8 → j < 8 → i ≠ j →
      addr + BitVec.ofNat 64 i ≠ addr + BitVec.ofNat 64 j := fun i j hi hj hne =>
    bv64_add_ne_of_lt (by omega) (by omega) hne
  have ha4 : ∀ k < 2, addr + 4#64 + BitVec.ofNat 64 k = addr + BitVec.ofNat 64 (4 + k) := fun k _ => by
    rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat_eq]
  have ha6 : ∀ k < 2, addr + 6#64 + BitVec.ofNat 64 k = addr + BitVec.ofNat 64 (6 + k) := fun k _ => by
    rw [show (6#64 : BitVec 64) = BitVec.ofNat 64 6 from rfl, bv64_add_ofNat_eq]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · have h32 : (((m.write32 addr tok.toBitVec).write16 (addr + 4#64) logit.toBitVec).write16
        (addr + 6#64) key.toBitVec).read32 addr = (m.write32 addr tok.toBitVec).read32 addr :=
      read32_eq_of_read8 fun k hk => by
        rw [read8_write16_ne _ _ (fun j hj => by rw [ha6 j hj]; exact hdisj k (6 + j) (by omega) (by omega) (by omega)),
            read8_write16_ne _ _ (fun j hj => by rw [ha4 j hj]; exact hdisj k (4 + j) (by omega) (by omega) (by omega))]
    rw [h32, read32_write32_self]
  · have h16 : (((m.write32 addr tok.toBitVec).write16 (addr + 4#64) logit.toBitVec).write16
        (addr + 6#64) key.toBitVec).read16 (addr + 4#64) =
        ((m.write32 addr tok.toBitVec).write16 (addr + 4#64) logit.toBitVec).read16 (addr + 4#64) :=
      read16_eq_of_read8 fun k hk => by
        rw [ha4 k hk, read8_write16_ne _ _ (fun j hj => by rw [ha6 j hj]; exact hdisj (4 + k) (6 + j) (by omega) (by omega) (by omega))]
    rw [h16, read16_write16_self]
  · exact read16_write16_self _ _ _
  · intro a hout
    rw [read8_write16_ne _ _ (fun k hk => by rw [ha6 k hk]; exact hout (6 + k) (by omega)),
        read8_write16_ne _ _ (fun k hk => by rw [ha4 k hk]; exact hout (4 + k) (by omega)),
        read8_write32_ne _ _ (fun k hk => hout k (by omega))]

-- ============================================================================
-- 2. BitVec Arithmetic Helpers for `fp16OrderKey` & Comparisons
-- ============================================================================

theorem bv16_isNaN_iff_hi (u : BitVec 16) :
    isF16NaN (UInt16.ofBitVec u) = true ↔ (0x7c00#64).toNat < (u.zeroExtend 64 &&& 0x7fff#64).toNat := by
  rw [isF16NaN_iff]
  have h1 : (UInt16.ofBitVec u &&& 0x7fff).toNat = (u.zeroExtend 64 &&& 0x7fff#64).toNat := by
    change (u &&& 0x7fff#16).toNat = (u.zeroExtend 64 &&& 0x7fff#64).toNat
    rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans u.isLt (by decide))]
    rfl
  rw [h1]; rfl

theorem bv16_eq_negZero_iff (u : BitVec 16) :
    UInt16.ofBitVec u = 0x8000 ↔ u.zeroExtend 64 = 0x8000#64 := by
  constructor
  · intro h
    have hn : u.toNat = 0x8000 := congrArg UInt16.toNat h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, hn]; rfl
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans u.isLt (by decide))] at hn
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact hn

theorem bv64_signBit_zero_iff (u : UInt16) :
    u.toBitVec.zeroExtend 64 &&& 0x8000#64 = 0#64 ↔ ((u &&& 0x8000) == 0) = true := by
  have h : (u.toBitVec.zeroExtend 64 &&& 0x8000#64).toNat = (u &&& 0x8000).toNat := by
    change (u.toBitVec.zeroExtend 64 &&& 0x8000#64).toNat = (u.toBitVec &&& 0x8000#16).toNat
    rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (Nat.lt_trans u.toBitVec.isLt (by decide))]
    rfl
  constructor
  · intro hz
    apply beq_iff_eq.mpr; apply u16_eq_of_toNat
    rw [← h, hz]; rfl
  · intro hb
    have h0 : (u &&& 0x8000).toNat = 0 := congrArg UInt16.toNat (eq_of_beq hb)
    apply BitVec.eq_of_toNat_eq; rw [h, h0]; rfl

theorem bv64_fp16OrderKey_pos {u : UInt16}
    (hc : canonicalizeNegZeroU16 u = u)
    (hpos : u.toBitVec.zeroExtend 64 &&& 0x8000#64 = 0#64) :
    u.toBitVec.zeroExtend 64 ^^^ 0x8000#64 = (fp16OrderKey u).toBitVec.zeroExtend 64 := by
  have hb := (bv64_signBit_zero_iff u).mp hpos
  unfold fp16OrderKey; dsimp only; rw [hc, hb]; simp only [↓reduceIte]
  apply BitVec.eq_of_toNat_eq
  change (u.toBitVec.zeroExtend 64 ^^^ 0x8000#64).toNat = ((u.toBitVec ^^^ 0x8000#16).zeroExtend 64).toNat
  rw [BitVec.toNat_xor, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans u.toBitVec.isLt (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans (u.toBitVec ^^^ 0x8000#16).isLt (by decide)),
      BitVec.toNat_xor]
  rfl

theorem bv64_fp16OrderKey_neg {u : UInt16}
    (hc : canonicalizeNegZeroU16 u = u)
    (hneg : u.toBitVec.zeroExtend 64 &&& 0x8000#64 ≠ 0#64) :
    ~~~(u.toBitVec.zeroExtend 64) &&& 0xffff#64 = (fp16OrderKey u).toBitVec.zeroExtend 64 := by
  have hb : ((u &&& 0x8000) == 0) = false :=
    Bool.eq_false_iff.mpr fun h => hneg ((bv64_signBit_zero_iff u).mpr h)
  unfold fp16OrderKey; dsimp only; rw [hc, hb]; simp only [Bool.false_eq_true, ↓reduceIte]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  change (~~~(u.toBitVec.zeroExtend 64) &&& 0xffff#64).getLsbD i = ((~~~u.toBitVec).zeroExtend 64).getLsbD i
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  by_cases h16 : i < 16
  · have hff : (0xffff#64).getLsbD i = true := by
      simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => rfl
      | _ + 16 => omega
    simp [h16, hff]
  · have hff : (0xffff#64).getLsbD i = false := by
      simp only [BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and]
      exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide : (0xffff : Nat) < 2 ^ 16)
        (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [h16, hff]

theorem u16_zeroExtend_toNat (x : UInt16) :
    (x.toBitVec.zeroExtend 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.toBitVec.isLt (by decide))]; rfl

theorem u32_zeroExtend_toNat (x : UInt32) :
    (x.toBitVec.zeroExtend 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.toBitVec.isLt (by decide))]; rfl

theorem u32_ofNat_truncate32 {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 64 n).truncate 32 = (UInt32.ofNat n).toBitVec := by
  apply BitVec.eq_of_toNat_eq
  change (BitVec.ofNat 64 n).toNat % 2 ^ 32 = n % 2 ^ 32
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)]

-- ============================================================================
-- 3. `topk_store` (`pcAt 661 → pcAt 664`) & `topk_key` (`pcAt 632 → pcAt 638`)
-- ============================================================================

theorem topk_store_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {slotPtr : BitVec 64}
    {candTok : Nat} {candLogit candKey : UInt16}
    (htokLt : candTok < 2 ^ 32)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 661)
    (hcode : LlmCodeLoaded s.cpu.mem)
    (hx0 : s.cpu.readReg64 .x0 = slotPtr)
    (hx4 : s.cpu.readReg64 .x4 = BitVec.ofNat 64 candTok)
    (hx9 : s.cpu.readReg64 .x9 = candLogit.toBitVec.zeroExtend 64)
    (hx10 : s.cpu.readReg64 .x10 = candKey.toBitVec.zeroExtend 64)
    (hcw : s.cpu.mem.canWrite slotPtr 8 = true)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = pcAt 664 →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      TopKSlotAt s'.cpu.mem slotPtr (candKey, { tokenId := UInt32.ofNat candTok, logitFp16 := candLogit }) →
      (∀ a, (∀ k < 8, a ≠ slotPtr + BitVec.ofNat 64 k) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hcw4 : s.cpu.mem.canWrite slotPtr 4 = true ∧ s.cpu.mem.canWrite (slotPtr + 4#64) 4 = true := by
    have h := canWrite_split_add (a := 4) (b := 4) (by simpa using hcw)
    exact ⟨h.1, by simpa using h.2⟩
  have hcw2 : s.cpu.mem.canWrite (slotPtr + 4#64) 2 = true ∧ s.cpu.mem.canWrite (slotPtr + 6#64) 2 = true := by
    have h := canWrite_split_add (a := 2) (b := 2) (by simpa using hcw4.2)
    refine ⟨h.1, ?_⟩
    have ha : slotPtr + 4#64 + 2#64 = slotPtr + 6#64 := by rw [BitVec.add_assoc]; rfl
    simpa [ha] using h.2
  refine ls_str32 661 .x4 .x0 0#64 slotPtr (UInt32.ofNat candTok).toBitVec hrun hpc hcode
    (by simp [hx0]) (by rw [hx4]; exact u32_ofNat_truncate32 htokLt) hcw4.1 ?_
  have hf1 := memFramePreserved_write32 (m := s.cpu.mem) (addr := slotPtr) (UInt32.ofNat candTok).toBitVec hcw4.1
  have hcode1 := hf1.codeLoaded hcode
  refine ls_strh 662 .x9 .x0 4#64 (slotPtr + 4#64) candLogit.toBitVec (by simp [hrun]) rfl hcode1
    (by simp [hx0]) (by simp [hx9]) (hf1.canWrite hcw2.1) ?_
  have hf2 := memFramePreserved_write16 (m := s.cpu.mem.write32 slotPtr (UInt32.ofNat candTok).toBitVec)
    (addr := slotPtr + 4#64) candLogit.toBitVec (hf1.canWrite hcw2.1)
  have hcode2 := hf2.codeLoaded hcode1
  refine ls_strh 663 .x10 .x0 6#64 (slotPtr + 6#64) candKey.toBitVec (by simp [hrun]) rfl hcode2
    (by simp [hx0]) (by simp [hx10]) (hf2.canWrite (hf1.canWrite hcw2.2)) ?_
  have hf3 := memFramePreserved_write16
    (m := (s.cpu.mem.write32 slotPtr (UInt32.ofNat candTok).toBitVec).write16 (slotPtr + 4#64) candLogit.toBitVec)
    (addr := slotPtr + 6#64) candKey.toBitVec (hf2.canWrite (hf1.canWrite hcw2.2))
  obtain ⟨hSlot, hOut⟩ := topKSlotAt_store_parts s.cpu.mem slotPtr (UInt32.ofNat candTok) candLogit candKey
  exact hcont _ (by simp [hrun]) rfl (hf1.trans (hf2.trans hf3)) hSlot hOut rfl rfl (fun _ => rfl)

end Vane.Proofs.Elf.LlmTopKLoop
