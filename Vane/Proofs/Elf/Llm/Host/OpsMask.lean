module


import all Vane.Proofs.Elf.Llm.StepRules
import Vane.Proofs.Elf.Server.Inv
public import Vane.Proofs.Elf.Llm.Host.PackHelpers

public section

/-!
# Level-2 Host Mask Subroutines (`Vane.Proofs.Elf.LlmHostOpsMask`)

Machine-level specifications for the two mask-filling Level-2 host subroutines
in `llmServerStartAsmItems`:
1. `fn_fill_decode_mask_spec` (`pcAt 884..900`)
2. `fn_fill_prefill_mask_spec` (`pcAt 901..934`)

Every theorem reuses `fn_memzero8_spec`, `fn_memcpy8_spec`, and `FrozenRead64`,
preserving `MemFramePreserved`, `os`, `dev`, outside memory, and callee-saved
registers `x16..x28`.
-/

namespace Vane.Proofs.Elf.LlmHostOps

open Arm64
open Vane.Elf
open Vane.Spec
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack


private theorem canRead_sub {m : Arm64.Memory} {base : BitVec 64} {total off len : Nat}
    (hcr : m.canRead base total = true) (hfit : off + len ≤ total) :
    m.canRead (base + BitVec.ofNat 64 off) len = true := by
  have h1 := canRead_split_add (a := off) (b := total - off)
    (by rw [Nat.add_sub_of_le (by omega)]; exact hcr)
  exact (canRead_split_add (a := len) (b := total - off - len)
    (by have : len + (total - off - len) = total - off := by omega
        rw [this]; exact h1.2)).1

theorem canWrite_sub {m : Arm64.Memory} {base : BitVec 64} {total off len : Nat}
    (hcw : m.canWrite base total = true) (hfit : off + len ≤ total) :
    m.canWrite (base + BitVec.ofNat 64 off) len = true := by
  have h1 := canWrite_split_add (a := off) (b := total - off)
    (by rw [Nat.add_sub_of_le (by omega)]; exact hcw)
  exact (canWrite_split_add (a := len) (b := total - off - len)
    (by have : len + (total - off - len) = total - off := by omega
        rw [this]; exact h1.2)).1

-- ============================================================================
-- 1. `fn_fill_decode_mask` (`pcAt 884..900`)
-- ============================================================================

private theorem fill_dec_mask_loop_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (rem : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {maskAddr retPc : BitVec 64}
      {col limit : Nat} {maskFP16 : UInt16},
      limit - col = rem →
      2 * limit < 2 ^ 64 →
      col < 2 ^ 64 →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 893 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x3 = BitVec.ofNat 64 col →
      s.cpu.readReg64 .x4 = BitVec.ofNat 64 limit →
      s.cpu.readReg64 .x5 = maskFP16.toBitVec.zeroExtend 64 →
      s.cpu.readReg64 .x6 = maskAddr →
      s.cpu.readReg64 (.gpr 29#5) = retPc →
      (∀ c, col ≤ c → c < limit → s.cpu.mem.canWrite (maskAddr + BitVec.ofNat 64 (2 * c)) 2 = true) →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = retPc →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ c, col ≤ c → c < limit → s'.cpu.mem.read16 (maskAddr + BitVec.ofNat 64 (2 * c)) = maskFP16.toBitVec) →
        (∀ a, (∀ c, col ≤ c → c < limit → ∀ k < 2, a ≠ maskAddr + BitVec.ofNat 64 (2 * c + k)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction rem with
  | zero =>
    intro s tr maskAddr retPc col limit maskFP16 hrem h2l hcolLt hrun hpc hcode hx3 hx4 _ _ hx29 _ hcont
    have hge : limit ≤ col := by omega
    have hCondT : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 col) (~~~(BitVec.ofNat 64 limit)) true).2 = true := by
      rw [condHolds_hs_after_cmp64, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hcolLt, Nat.mod_eq_of_lt (by omega)]; exact hge
    refine ls_cmpReg 893 .x3 .x4 hrun hpc hcode ?_
    refine ls_bCond_true 894 899 .CS 0x14#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, hx3, hx4]; exact hCondT) ?_
    refine ls_movReg 899 (.gpr 30#5) (.gpr 29#5) retPc (by simp [hrun]) rfl hcode (by simp [hx29]) ?_
    refine ls_ret 900 retPc (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr]) ?_
    refine hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun _ h1 h2 => by omega) (fun _ _ => rfl) rfl rfl ?_
    intro r hr1 hr2
    have hne := reg_ne_of_range hr1 hr2
    simp [readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega))]
  | succ rem' ih =>
    intro s tr maskAddr retPc col limit maskFP16 hrem h2l hcolLt hrun hpc hcode hx3 hx4 hx5 hx6 hx29 hcw hcont
    have hlt : col < limit := by omega
    have hCondF : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 col) (~~~(BitVec.ofNat 64 limit)) true).2 = false := by
      rw [condHolds_hs_after_cmp64, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hcolLt, Nat.mod_eq_of_lt (by omega)]; omega
    have hcw0 := hcw col (Nat.le_refl _) hlt
    refine ls_cmpReg 893 .x3 .x4 hrun hpc hcode ?_
    refine ls_bCond_false 894 .CS 0x14#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, hx3, hx4]; exact hCondF) ?_
    refine ls_addRegLsl 895 .x7 .x6 .x3 1 (maskAddr + BitVec.ofNat 64 (2 * col)) (by simp [hrun]) rfl hcode
      (by simp [hx6, hx3]; rw [bv64_shl1_ofNat (by omega)]) ?_
    refine ls_strh 896 .x5 .x7 0#64 (maskAddr + BitVec.ofNat 64 (2 * col)) maskFP16.toBitVec (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr, hx5]) hcw0 ?_
    have hf1 := memFramePreserved_write16 (m := s.cpu.mem) (addr := maskAddr + BitVec.ofNat 64 (2 * col)) maskFP16.toBitVec hcw0
    have hcode1 := hf1.codeLoaded hcode
    refine ls_addImm 897 .x3 .x3 1#12 false (BitVec.ofNat 64 (col + 1)) (by simp [hrun]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr, hx3, show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_pack]) ?_
    refine ls_b 898 893 0xffffffffffffffec#64 (by simp [hrun]) rfl hcode1 ?_
    apply srv_with_state; intro s1 hs1
    have h1_mem : s1.cpu.mem = s.cpu.mem.write16 (maskAddr + BitVec.ofNat 64 (2 * col)) maskFP16.toBitVec := by rw [hs1]; rfl
    refine ih (s := s1) (maskAddr := maskAddr) (retPc := retPc) (col := col + 1) (limit := limit) (maskFP16 := maskFP16)
      (by omega) h2l (by omega)
      (by rw [hs1]; simp [hrun]) (by rw [hs1]; rfl) (h1_mem ▸ hcode1)
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx4])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx5])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx6])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx29])
      (fun c hc1 hc2 => by rw [h1_mem]; exact hf1.canWrite (hcw c (by omega) hc2)) ?_
    intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
    refine hcont s' hrun' hpc' (hf1.trans (h1_mem ▸ hf')) ?_ ?_
      (hos'.trans (by rw [hs1]; rfl)) (hdev'.trans (by rw [hs1])) ?_
    · intro c hc1 hc2
      by_cases heq : col = c
      · rcases heq with rfl
        have heq1 := read16_eq_of_read8 (m1 := s'.cpu.mem) (m2 := s1.cpu.mem)
          (addr := maskAddr + BitVec.ofNat 64 (2 * col)) fun k hk => by
            rw [bv64_add_ofNat_eq]
            exact hout' _ fun c' hc'1 hc'2 b hb => bv64_add_ne_of_lt (by omega) (by omega) (by omega)
        rw [heq1, h1_mem, read16_write16_self]
      · exact hvals' c (by omega) hc2
    · intro a ha
      rw [hout' a fun c hc1 hc2 k hk => ha c (by omega) hc2 k hk, h1_mem]
      exact read8_write16_ne s.cpu.mem _ fun k hk => by
        rw [bv64_add_ofNat_eq]; exact ha col (Nat.le_refl _) hlt k hk
    · intro r hr1 hr2
      rw [hreg' r hr1 hr2, hs1]
      have hne := reg_ne_of_range hr1 hr2
      simp [readReg64_writeReg64_gpr,
        beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 3 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 7 (Or.inl (by omega)) (by omega))]

/-- Exact specification of `fn_fill_decode_mask` (`pcAt 884`): zeroes `maskDecBytes` bytes at
    `maskScratchAddr`, then writes `maskFP16` into columns `[pos, ctxLen - 1)`. -/
theorem fn_fill_decode_mask_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {cfgPtr maskAddr retPc : BitVec 64}
    {pos ctxLen maskDecBytes : Nat} {maskFP16 : UInt16}
    (hCtxPos : 1 ≤ ctxLen)
    (hMod8 : maskDecBytes % 8 = 0)
    (h2c : 2 * ctxLen ≤ maskDecBytes)
    (hDecLt : maskDecBytes < 2 ^ 64)
    (hPosLt : pos < 2 ^ 64)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 884)
    (hcode : LlmCodeLoaded s.cpu.mem)
    (hx0 : s.cpu.readReg64 .x0 = BitVec.ofNat 64 pos)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = cfgPtr)
    (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hMaskAddr : FrozenRead64 s.cpu.mem (cfgPtr + 0x108#64) maskAddr)
    (hMaskBytes : FrozenRead64 s.cpu.mem (cfgPtr + 0x1c0#64) (BitVec.ofNat 64 maskDecBytes))
    (hCtx : FrozenRead64 s.cpu.mem (cfgPtr + 0x90#64) (BitVec.ofNat 64 ctxLen))
    (hMaskVal : FrozenRead64 s.cpu.mem (cfgPtr + 0xc8#64) (maskFP16.toBitVec.zeroExtend 64))
    (hcwMask : s.cpu.mem.canWrite maskAddr maskDecBytes = true)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = retPc →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      (∀ c < ctxLen, s'.cpu.mem.read16 (maskAddr + BitVec.ofNat 64 (2 * c)) =
        if pos ≤ c ∧ c < ctxLen - 1 then maskFP16.toBitVec else 0#16) →
      (∀ b, 2 * ctxLen ≤ b → b < maskDecBytes →
        s'.cpu.mem.read8 (maskAddr + BitVec.ofNat 64 b) = 0#8) →
      (∀ a, (∀ j < maskDecBytes, a ≠ maskAddr + BitVec.ofNat 64 j) →
        s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have h8q : 8 * (maskDecBytes / 8) = maskDecBytes := by omega
  refine ls_movReg 884 (.gpr 29#5) (.gpr 30#5) retPc hrun hpc hcode hlr ?_
  refine ls_movReg 885 .x3 .x0 (BitVec.ofNat 64 pos) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hx0]) ?_
  refine ls_ldr64 886 .x0 (.gpr 19#5) 0x108#64 (cfgPtr + 0x108#64) maskAddr
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hMaskAddr.1 hMaskAddr.2.1 ?_
  refine ls_ldr64 887 .x1 (.gpr 19#5) 0x1c0#64 (cfgPtr + 0x1c0#64) (BitVec.ofNat 64 maskDecBytes)
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hMaskBytes.1 hMaskBytes.2.1 ?_
  refine ls_bl 888 527 0xfffffffffffffa5c#64 (by simp [hrun]) rfl hcode ?_
  refine fn_memzero8_spec (maskDecBytes / 8) (dst := maskAddr) (retPc := pcAt 889) (by omega)
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, h8q]) (by simp [readReg64_writeReg64_gpr])
    (by rw [h8q]; exact hcwMask) ?_
  intro s1 hrun1 hpc1 hf1 hzero1 hout1 hos1 hdev1 hreg1
  have hcode1 := hf1.codeLoaded hcode
  have hCtx1 := hCtx.of_frame hf1; have hMV1 := hMaskVal.of_frame hf1; have hMA1 := hMaskAddr.of_frame hf1
  have h1_x3 : s1.cpu.readReg64 .x3 = BitVec.ofNat 64 pos := by
    rw [hreg1 3#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr]
  have h1_x19 : s1.cpu.readReg64 (.gpr 19#5) = cfgPtr := by
    rw [hreg1 19#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hx19]
  have h1_x29 : s1.cpu.readReg64 (.gpr 29#5) = retPc := by
    rw [hreg1 29#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr]
  refine ls_ldr64 889 .x4 (.gpr 19#5) 0x90#64 (cfgPtr + 0x90#64) (BitVec.ofNat 64 ctxLen)
    hrun1 hpc1 hcode1 (by simp [h1_x19]) hCtx1.1 hCtx1.2.1 ?_
  refine ls_subImm 890 .x4 .x4 1#12 false (BitVec.ofNat 64 (ctxLen - 1)) (by simp [hrun1]) rfl hcode1
    (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          show (4#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
        rw [bv64_sub_ofNat (by omega) (by omega)]) ?_
  refine ls_ldr64 891 .x5 (.gpr 19#5) 0xc8#64 (cfgPtr + 0xc8#64) (maskFP16.toBitVec.zeroExtend 64)
    (by simp [hrun1]) rfl hcode1 (by simp [readReg64_writeReg64_gpr, h1_x19]) hMV1.1 hMV1.2.1 ?_
  refine ls_ldr64 892 .x6 (.gpr 19#5) 0x108#64 (cfgPtr + 0x108#64) maskAddr
    (by simp [hrun1]) rfl hcode1 (by simp [readReg64_writeReg64_gpr, h1_x19]) hMA1.1 hMA1.2.1 ?_
  refine fill_dec_mask_loop_spec ((ctxLen - 1) - pos) (maskAddr := maskAddr) (retPc := retPc)
    (col := pos) (limit := ctxLen - 1) (maskFP16 := maskFP16) rfl (by omega) hPosLt
    (by simp [hrun1]) rfl hcode1
    (by simp [readReg64_writeReg64_gpr, h1_x3])
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, h1_x29])
    (fun c _ hc2 => hf1.canWrite (canWrite_sub2 hcwMask (by omega))) ?_
  intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
  refine hcont s' hrun' hpc' (hf1.trans hf') ?_ ?_ ?_ (hos'.trans hos1) (hdev'.trans hdev1) ?_
  · intro c hc
    by_cases hIn : pos ≤ c ∧ c < ctxLen - 1
    · simp only [hIn]; exact hvals' c hIn.1 hIn.2
    · simp only [hIn, ↓reduceIte]
      have h0 : s'.cpu.mem.read8 (maskAddr + BitVec.ofNat 64 (2 * c) + 0#64) = 0#8 := by
        rw [BitVec.add_zero, hout' _ fun c' hc'1 hc'2 k hk => bv64_add_ne_of_lt (by omega) (by omega) (by omega)]
        exact hzero1 (2 * c) (by omega)
      have h1 : s'.cpu.mem.read8 (maskAddr + BitVec.ofNat 64 (2 * c) + 1#64) = 0#8 := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_eq,
            hout' _ fun c' hc'1 hc'2 k hk => bv64_add_ne_of_lt (by omega) (by omega) (by omega)]
        exact hzero1 (2 * c + 1) (by omega)
      unfold Mem.read16; rw [h0, h1]; rfl
  · intro b hb1 hb2
    rw [hout' _ fun c _ hc2 k hk => bv64_add_ne_of_lt (by omega) (by omega) (by omega)]
    exact hzero1 b (by omega)
  · intro a ha
    rw [hout' a fun c _ hc2 k hk => ha (2 * c + k) (by omega)]
    exact hout1 a fun j hj => ha j (by omega)
  · intro r hr1 hr2
    rw [hreg' r hr1 hr2]
    have hne := reg_ne_of_range hr1 hr2
    simp only [setPC_readReg64, readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 6 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 5 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 4 (Or.inl (by omega)) (by omega)), Bool.false_eq_true, ↓reduceIte]
    rw [hreg1 r (hne 0 (Or.inl (by omega)) (by omega)) (hne 1 (Or.inl (by omega)) (by omega))]
    simp [readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 29 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 3 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 1 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 0 (Or.inl (by omega)) (by omega))]

-- ============================================================================
-- 2. `fn_fill_prefill_mask` (`pcAt 901..934`)
-- ============================================================================

private theorem fill_pre_mask_p1_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (rem : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {rowPtr : BitVec 64}
      {col limit : Nat} {maskFP16 : UInt16},
      limit - col = rem →
      2 * limit < 2 ^ 64 →
      col < 2 ^ 64 →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 916 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x6 = BitVec.ofNat 64 limit →
      s.cpu.readReg64 .x7 = maskFP16.toBitVec.zeroExtend 64 →
      s.cpu.readReg64 .x10 = rowPtr →
      s.cpu.readReg64 .x12 = BitVec.ofNat 64 col →
      (∀ c, col ≤ c → c < limit → s.cpu.mem.canWrite (rowPtr + BitVec.ofNat 64 (2 * c)) 2 = true) →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = pcAt 922 →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ c, col ≤ c → c < limit → s'.cpu.mem.read16 (rowPtr + BitVec.ofNat 64 (2 * c)) = maskFP16.toBitVec) →
        (∀ a, (∀ c, col ≤ c → c < limit → ∀ k < 2, a ≠ rowPtr + BitVec.ofNat 64 (2 * c + k)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, r ≠ 12#5 → r ≠ 13#5 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction rem with
  | zero =>
    intro s tr _ col limit _ hrem h2l hcolLt hrun hpc hcode hx6 _ _ hx12 _ hcont
    have hCondT : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 col) (~~~(BitVec.ofNat 64 limit)) true).2 = true := by
      rw [condHolds_hs_after_cmp64, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hcolLt, Nat.mod_eq_of_lt (by omega)]; omega
    refine ls_cmpReg 916 .x12 .x6 hrun hpc hcode ?_
    refine ls_bCond_true 917 922 .CS 0x14#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, hx12, hx6]; exact hCondT) ?_
    exact hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun _ h1 h2 => by omega) (fun _ _ => rfl) rfl rfl (fun _ _ _ => rfl)
  | succ rem' ih =>
    intro s tr rowPtr col limit maskFP16 hrem h2l hcolLt hrun hpc hcode hx6 hx7 hx10 hx12 hcw hcont
    have hlt : col < limit := by omega
    have hCondF : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 col) (~~~(BitVec.ofNat 64 limit)) true).2 = false := by
      rw [condHolds_hs_after_cmp64, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hcolLt, Nat.mod_eq_of_lt (by omega)]; omega
    have hcw0 := hcw col (Nat.le_refl _) hlt
    refine ls_cmpReg 916 .x12 .x6 hrun hpc hcode ?_
    refine ls_bCond_false 917 .CS 0x14#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, hx12, hx6]; exact hCondF) ?_
    refine ls_addRegLsl 918 .x13 .x10 .x12 1 (rowPtr + BitVec.ofNat 64 (2 * col)) (by simp [hrun]) rfl hcode
      (by simp [hx10, hx12]; rw [bv64_shl1_ofNat (by omega)]) ?_
    refine ls_strh 919 .x7 .x13 0#64 (rowPtr + BitVec.ofNat 64 (2 * col)) maskFP16.toBitVec (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr, hx7]) hcw0 ?_
    have hf1 := memFramePreserved_write16 (m := s.cpu.mem) (addr := rowPtr + BitVec.ofNat 64 (2 * col)) maskFP16.toBitVec hcw0
    have hcode1 := hf1.codeLoaded hcode
    refine ls_addImm 920 .x12 .x12 1#12 false (BitVec.ofNat 64 (col + 1)) (by simp [hrun]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr, hx12, show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_pack]) ?_
    refine ls_b 921 916 0xffffffffffffffec#64 (by simp [hrun]) rfl hcode1 ?_
    apply srv_with_state; intro s1 hs1
    have h1_mem : s1.cpu.mem = s.cpu.mem.write16 (rowPtr + BitVec.ofNat 64 (2 * col)) maskFP16.toBitVec := by rw [hs1]; rfl
    refine ih (s := s1) (rowPtr := rowPtr) (col := col + 1) (limit := limit) (maskFP16 := maskFP16)
      (by omega) h2l (by omega)
      (by rw [hs1]; simp [hrun]) (by rw [hs1]; rfl) (h1_mem ▸ hcode1)
      (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx6])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx7])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx10])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (fun c hc1 hc2 => by rw [h1_mem]; exact hf1.canWrite (hcw c (by omega) hc2)) ?_
    intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
    refine hcont s' hrun' hpc' (hf1.trans (h1_mem ▸ hf')) ?_ ?_
      (hos'.trans (by rw [hs1]; rfl)) (hdev'.trans (by rw [hs1])) ?_
    · intro c hc1 hc2
      by_cases heq : col = c
      · rcases heq with rfl
        have heq1 := read16_eq_of_read8 (m1 := s'.cpu.mem) (m2 := s1.cpu.mem)
          (addr := rowPtr + BitVec.ofNat 64 (2 * col)) fun k hk => by
            rw [bv64_add_ofNat_eq]
            exact hout' _ fun c' hc'1 hc'2 b hb => bv64_add_ne_of_lt (by omega) (by omega) (by omega)
        rw [heq1, h1_mem, read16_write16_self]
      · exact hvals' c (by omega) hc2
    · intro a ha
      rw [hout' a fun c hc1 hc2 k hk => ha c (by omega) hc2 k hk, h1_mem]
      exact read8_write16_ne s.cpu.mem _ fun k hk => by
        rw [bv64_add_ofNat_eq]; exact ha col (Nat.le_refl _) hlt k hk
    · intro r h12 h13
      rw [hreg' r h12 h13, hs1]
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h12, beq_false_of_ne h13]

private theorem fill_pre_mask_p2_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (rem : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {rowPtr : BitVec 64}
      {col limit : Nat} {maskFP16 : UInt16},
      limit - col = rem →
      2 * limit < 2 ^ 64 →
      col < 2 ^ 64 →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 924 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x4 = BitVec.ofNat 64 limit →
      s.cpu.readReg64 .x7 = maskFP16.toBitVec.zeroExtend 64 →
      s.cpu.readReg64 .x10 = rowPtr →
      s.cpu.readReg64 .x12 = BitVec.ofNat 64 col →
      (∀ c, col ≤ c → c < limit → s.cpu.mem.canWrite (rowPtr + BitVec.ofNat 64 (2 * c)) 2 = true) →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = pcAt 930 →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ c, col ≤ c → c < limit → s'.cpu.mem.read16 (rowPtr + BitVec.ofNat 64 (2 * c)) = maskFP16.toBitVec) →
        (∀ a, (∀ c, col ≤ c → c < limit → ∀ k < 2, a ≠ rowPtr + BitVec.ofNat 64 (2 * c + k)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, r ≠ 12#5 → r ≠ 13#5 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction rem with
  | zero =>
    intro s tr _ col limit _ hrem h2l hcolLt hrun hpc hcode hx4 _ _ hx12 _ hcont
    have hCondT : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 col) (~~~(BitVec.ofNat 64 limit)) true).2 = true := by
      rw [condHolds_hs_after_cmp64, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hcolLt, Nat.mod_eq_of_lt (by omega)]; omega
    refine ls_cmpReg 924 .x12 .x4 hrun hpc hcode ?_
    refine ls_bCond_true 925 930 .CS 0x14#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, hx12, hx4]; exact hCondT) ?_
    exact hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun _ h1 h2 => by omega) (fun _ _ => rfl) rfl rfl (fun _ _ _ => rfl)
  | succ rem' ih =>
    intro s tr rowPtr col limit maskFP16 hrem h2l hcolLt hrun hpc hcode hx4 hx7 hx10 hx12 hcw hcont
    have hlt : col < limit := by omega
    have hCondF : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 col) (~~~(BitVec.ofNat 64 limit)) true).2 = false := by
      rw [condHolds_hs_after_cmp64, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hcolLt, Nat.mod_eq_of_lt (by omega)]; omega
    have hcw0 := hcw col (Nat.le_refl _) hlt
    refine ls_cmpReg 924 .x12 .x4 hrun hpc hcode ?_
    refine ls_bCond_false 925 .CS 0x14#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, hx12, hx4]; exact hCondF) ?_
    refine ls_addRegLsl 926 .x13 .x10 .x12 1 (rowPtr + BitVec.ofNat 64 (2 * col)) (by simp [hrun]) rfl hcode
      (by simp [hx10, hx12]; rw [bv64_shl1_ofNat (by omega)]) ?_
    refine ls_strh 927 .x7 .x13 0#64 (rowPtr + BitVec.ofNat 64 (2 * col)) maskFP16.toBitVec (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr, hx7]) hcw0 ?_
    have hf1 := memFramePreserved_write16 (m := s.cpu.mem) (addr := rowPtr + BitVec.ofNat 64 (2 * col)) maskFP16.toBitVec hcw0
    have hcode1 := hf1.codeLoaded hcode
    refine ls_addImm 928 .x12 .x12 1#12 false (BitVec.ofNat 64 (col + 1)) (by simp [hrun]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr, hx12, show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_pack]) ?_
    refine ls_b 929 924 0xffffffffffffffec#64 (by simp [hrun]) rfl hcode1 ?_
    apply srv_with_state; intro s1 hs1
    have h1_mem : s1.cpu.mem = s.cpu.mem.write16 (rowPtr + BitVec.ofNat 64 (2 * col)) maskFP16.toBitVec := by rw [hs1]; rfl
    refine ih (s := s1) (rowPtr := rowPtr) (col := col + 1) (limit := limit) (maskFP16 := maskFP16)
      (by omega) h2l (by omega)
      (by rw [hs1]; simp [hrun]) (by rw [hs1]; rfl) (h1_mem ▸ hcode1)
      (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx4])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx7])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx10])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (fun c hc1 hc2 => by rw [h1_mem]; exact hf1.canWrite (hcw c (by omega) hc2)) ?_
    intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
    refine hcont s' hrun' hpc' (hf1.trans (h1_mem ▸ hf')) ?_ ?_
      (hos'.trans (by rw [hs1]; rfl)) (hdev'.trans (by rw [hs1])) ?_
    · intro c hc1 hc2
      by_cases heq : col = c
      · rcases heq with rfl
        have heq1 := read16_eq_of_read8 (m1 := s'.cpu.mem) (m2 := s1.cpu.mem)
          (addr := rowPtr + BitVec.ofNat 64 (2 * col)) fun k hk => by
            rw [bv64_add_ofNat_eq]
            exact hout' _ fun c' hc'1 hc'2 b hb => bv64_add_ne_of_lt (by omega) (by omega) (by omega)
        rw [heq1, h1_mem, read16_write16_self]
      · exact hvals' c (by omega) hc2
    · intro a ha
      rw [hout' a fun c hc1 hc2 k hk => ha c (by omega) hc2 k hk, h1_mem]
      exact read8_write16_ne s.cpu.mem _ fun k hk => by
        rw [bv64_add_ofNat_eq]; exact ha col (Nat.le_refl _) hlt k hk
    · intro r h12 h13
      rw [hreg' r h12 h13, hs1]
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h12, beq_false_of_ne h13]

private theorem fill_pre_mask_row_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (remR : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {maskAddr retPc : BitVec 64}
      {r p0 prefillLen ctxLen rowBytes : Nat} {maskFP16 : UInt16},
      r + remR = prefillLen →
      prefillLen ≤ ctxLen →
      2 * ctxLen ≤ rowBytes →
      rowBytes < 2 ^ 64 →
      prefillLen * rowBytes < 2 ^ 64 →
      p0 < 2 ^ 64 →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 913 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x3 = BitVec.ofNat 64 p0 →
      s.cpu.readReg64 .x4 = BitVec.ofNat 64 ctxLen →
      s.cpu.readReg64 .x5 = BitVec.ofNat 64 prefillLen →
      s.cpu.readReg64 .x6 = BitVec.ofNat 64 (ctxLen - prefillLen) →
      s.cpu.readReg64 .x7 = maskFP16.toBitVec.zeroExtend 64 →
      s.cpu.readReg64 .x8 = BitVec.ofNat 64 rowBytes →
      s.cpu.readReg64 .x10 = maskAddr + BitVec.ofNat 64 (r * rowBytes) →
      s.cpu.readReg64 .x11 = BitVec.ofNat 64 r →
      s.cpu.readReg64 (.gpr 29#5) = retPc →
      s.cpu.mem.canWrite maskAddr (prefillLen * rowBytes) = true →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = retPc →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ r', r ≤ r' → r' < prefillLen → ∀ c < ctxLen,
          ((p0 ≤ c ∧ c < ctxLen - prefillLen) ∨ ctxLen - prefillLen + r' + 1 ≤ c) →
          s'.cpu.mem.read16 (maskAddr + BitVec.ofNat 64 (r' * rowBytes + 2 * c)) = maskFP16.toBitVec) →
        (∀ a,
          (∀ r', r ≤ r' → r' < prefillLen → ∀ c < ctxLen,
            ((p0 ≤ c ∧ c < ctxLen - prefillLen) ∨ ctxLen - prefillLen + r' + 1 ≤ c) →
            ∀ k < 2, a ≠ maskAddr + BitVec.ofNat 64 (r' * rowBytes + 2 * c + k)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r0 : BitVec 5, 16 ≤ r0.toNat → r0.toNat ≤ 28 →
          s'.cpu.readReg64 (.gpr r0) = s.cpu.readReg64 (.gpr r0)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction remR with
  | zero =>
    intro s tr _ retPc r _ prefillLen _ _ _ hrSum _ _ _ _ _ hrun hpc hcode _ _ hx5 _ _ _ _ hx11 hx29 _ hcont
    have hrEq : r = prefillLen := by omega
    refine ls_cmpReg 913 .x11 .x5 hrun hpc hcode ?_
    refine ls_bCond_true 914 933 .CS 0x4c#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, hx11, hx5, hrEq, condHolds_hs_after_cmp64,
            decide_eq_true_eq]; exact Nat.le_refl _) ?_
    refine ls_movReg 933 (.gpr 30#5) (.gpr 29#5) retPc (by simp [hrun]) rfl hcode (by simp [hx29]) ?_
    refine ls_ret 934 retPc (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr]) ?_
    refine hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun _ h1 h2 => by omega) (fun _ _ => rfl) rfl rfl ?_
    intro r0 hr1 hr2
    have hne := reg_ne_of_range hr1 hr2
    simp [readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega))]
  | succ remR' ih =>
    intro s tr maskAddr retPc r p0 prefillLen ctxLen rowBytes maskFP16
      hrSum hPreCtx h2c hRowLt hMulLt hp0Lt hrun hpc hcode
      hx3 hx4 hx5 hx6 hx7 hx8 hx10 hx11 hx29 hcwMask hcont
    have hrl : r < prefillLen := by omega
    let rowPtr := maskAddr + BitVec.ofNat 64 (r * rowBytes)
    have hCondF : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 r) (~~~(BitVec.ofNat 64 prefillLen)) true).2 = false := by
      rw [condHolds_hs_after_cmp64, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    refine ls_cmpReg 913 .x11 .x5 hrun hpc hcode ?_
    refine ls_bCond_false 914 .CS 0x4c#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, hx11, hx5]; exact hCondF) ?_
    refine ls_movReg 915 .x12 .x3 (BitVec.ofNat 64 p0) (by simp [hrun]) rfl hcode
      (by simp [hx3]) ?_
    have hcwRow : ∀ c < ctxLen, s.cpu.mem.canWrite (rowPtr + BitVec.ofNat 64 (2 * c)) 2 = true := fun c hc => by
      dsimp only [rowPtr]; rw [bv64_add_ofNat_eq]
      have h1 : (r + 1) * rowBytes ≤ prefillLen * rowBytes := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact canWrite_sub2 hcwMask (by omega)
    refine fill_pre_mask_p1_spec ((ctxLen - prefillLen) - p0) (rowPtr := rowPtr)
      (col := p0) (limit := ctxLen - prefillLen) (maskFP16 := maskFP16) rfl (by omega) hp0Lt
      (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx6])
      (by simp [readReg64_writeReg64_gpr, hx7])
      (by simp [readReg64_writeReg64_gpr, hx10, rowPtr])
      (by simp [readReg64_writeReg64_gpr])
      (fun c _ hc2 => hcwRow c (by omega)) ?_
    intro s1 hrun1 hpc1 hf1 hvals1 hout1 hos1 hdev1 hreg1
    have hcode1 := hf1.codeLoaded hcode
    have h1_reg : ∀ r0 : BitVec 5, r0 ≠ 12#5 → r0 ≠ 13#5 → s1.cpu.readReg64 (.gpr r0) = s.cpu.readReg64 (.gpr r0) :=
      fun r0 h12 h13 => by
        rw [hreg1 r0 h12 h13]
        by_cases h31 : r0 = 31#5; · subst h31; rfl
        · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h12]
    refine ls_addRegLsl 922 .x12 .x6 .x11 0 (BitVec.ofNat 64 (ctxLen - prefillLen + r)) hrun1 hpc1 hcode1
      (by rw [h1_reg 6#5 (by decide) (by decide), h1_reg 11#5 (by decide) (by decide), hx6, hx11]
          simp [bv64_add_ofNat_pack]) ?_
    refine ls_addImm 923 .x12 .x12 1#12 false (BitVec.ofNat 64 (ctxLen - prefillLen + r + 1)) (by simp [hrun1]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr, show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_pack]) ?_
    refine fill_pre_mask_p2_spec (ctxLen - (ctxLen - prefillLen + r + 1)) (rowPtr := rowPtr)
      (col := ctxLen - prefillLen + r + 1) (limit := ctxLen) (maskFP16 := maskFP16) rfl (by omega) (by omega)
      (by simp [hrun1]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr, h1_reg 4#5 (by decide) (by decide), hx4])
      (by simp [readReg64_writeReg64_gpr, h1_reg 7#5 (by decide) (by decide), hx7])
      (by simp [readReg64_writeReg64_gpr, h1_reg 10#5 (by decide) (by decide), hx10, rowPtr])
      (by simp [readReg64_writeReg64_gpr])
      (fun c _ hc2 => hf1.canWrite (hcwRow c hc2)) ?_
    intro s2 hrun2 hpc2 hf2 hvals2 hout2 hos2 hdev2 hreg2
    have hf12 := hf1.trans hf2; have hcode2 := hf2.codeLoaded hcode1
    have h2_reg : ∀ r0 : BitVec 5, r0 ≠ 12#5 → r0 ≠ 13#5 → s2.cpu.readReg64 (.gpr r0) = s.cpu.readReg64 (.gpr r0) :=
      fun r0 h12 h13 => by
        rw [hreg2 r0 h12 h13]
        by_cases h31 : r0 = 31#5; · subst h31; rfl
        · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h12, h1_reg r0 h12 h13]
    have hNextRow : rowPtr + BitVec.ofNat 64 rowBytes = maskAddr + BitVec.ofNat 64 ((r + 1) * rowBytes) := by
      dsimp only [rowPtr]; rw [bv64_add_ofNat_eq]
      congr 1; exact congrArg (BitVec.ofNat 64) (by rw [Nat.add_mul, Nat.one_mul])
    refine ls_addRegLsl 930 .x10 .x10 .x8 0 (maskAddr + BitVec.ofNat 64 ((r + 1) * rowBytes)) hrun2 hpc2 hcode2
      (by rw [h2_reg 10#5 (by decide) (by decide), h2_reg 8#5 (by decide) (by decide), hx10, hx8]; simpa [rowPtr] using hNextRow) ?_
    refine ls_addImm 931 .x11 .x11 1#12 false (BitVec.ofNat 64 (r + 1)) (by simp [hrun2]) rfl hcode2
      (by simp [readReg64_writeReg64_gpr, h2_reg 11#5 (by decide) (by decide), hx11,
            show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_pack]) ?_
    refine ls_b 932 913 0xffffffffffffffb4#64 (by simp [hrun2]) rfl hcode2 ?_
    apply srv_with_state; intro s3 hs3
    have h3_mem : s3.cpu.mem = s2.cpu.mem := by rw [hs3]; rfl
    refine ih (s := s3) (maskAddr := maskAddr) (retPc := retPc) (r := r + 1) (p0 := p0)
      (prefillLen := prefillLen) (ctxLen := ctxLen) (rowBytes := rowBytes) (maskFP16 := maskFP16)
      (by omega) hPreCtx h2c hRowLt hMulLt hp0Lt
      (by rw [hs3]; simp [hrun2]) (by rw [hs3]; rfl) (h3_mem ▸ hcode2)
      (by rw [hs3]; simp [readReg64_writeReg64_gpr, h2_reg 3#5 (by decide) (by decide), hx3])
      (by rw [hs3]; simp [readReg64_writeReg64_gpr, h2_reg 4#5 (by decide) (by decide), hx4])
      (by rw [hs3]; simp [readReg64_writeReg64_gpr, h2_reg 5#5 (by decide) (by decide), hx5])
      (by rw [hs3]; simp [readReg64_writeReg64_gpr, h2_reg 6#5 (by decide) (by decide), hx6])
      (by rw [hs3]; simp [readReg64_writeReg64_gpr, h2_reg 7#5 (by decide) (by decide), hx7])
      (by rw [hs3]; simp [readReg64_writeReg64_gpr, h2_reg 8#5 (by decide) (by decide), hx8])
      (by rw [hs3]; simp [readReg64_writeReg64_gpr])
      (by rw [hs3]; simp [readReg64_writeReg64_gpr])
      (by rw [hs3]; simp [readReg64_writeReg64_gpr, h2_reg 29#5 (by decide) (by decide), hx29])
      (by rw [h3_mem]; exact hf12.canWrite hcwMask) ?_
    intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
    refine hcont s' hrun' hpc' (hf12.trans (h3_mem ▸ hf')) ?_ ?_
      (hos'.trans (by rw [hs3]; exact hos2.trans hos1))
      (hdev'.trans (by rw [hs3]; exact hdev2.trans hdev1)) ?_
    · intro r' hr1 hr2 c hc hMask
      by_cases heq : r = r'
      · rcases heq with rfl
        have hltCell : ∀ r0 < prefillLen, ∀ c0 < ctxLen, ∀ k < 2, r0 * rowBytes + 2 * c0 + k < prefillLen * rowBytes :=
          fun r0 hr0 c0 hc0 k hk => by
            have h1 : (r0 + 1) * rowBytes ≤ prefillLen * rowBytes := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have heq2 : s'.cpu.mem.read16 (maskAddr + BitVec.ofNat 64 (r * rowBytes + 2 * c)) =
            s2.cpu.mem.read16 (maskAddr + BitVec.ofNat 64 (r * rowBytes + 2 * c)) :=
          read16_eq_of_read8 fun k hk => by
            rw [bv64_add_ofNat_eq, hout' _ fun r'' hr''1 hr''2 c'' hc'' _ b hb => by
              have hne : r * rowBytes + 2 * c + k ≠ r'' * rowBytes + 2 * c'' + b := by
                have h1 : (r + 1) * rowBytes ≤ r'' * rowBytes := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, Nat.one_mul] at h1; omega
              exact bv64_add_ne_of_lt (by have := hltCell r hrl c hc k hk; omega)
                (by have := hltCell r'' hr''2 c'' hc'' b hb; omega) hne, h3_mem]
        rw [heq2]
        have hAddr : maskAddr + BitVec.ofNat 64 (r * rowBytes + 2 * c) = rowPtr + BitVec.ofNat 64 (2 * c) := by
          dsimp only [rowPtr]; rw [bv64_add_ofNat_eq]
        rw [hAddr]
        rcases hMask with ⟨hp1, hp2⟩ | hp3
        · have heq1 : s2.cpu.mem.read16 (rowPtr + BitVec.ofNat 64 (2 * c)) =
              s1.cpu.mem.read16 (rowPtr + BitVec.ofNat 64 (2 * c)) :=
            read16_eq_of_read8 fun k hk => by
              rw [bv64_add_ofNat_eq]
              exact hout2 _ fun c' hc'1 hc'2 b hb => bv64_add_ne_of_lt (by omega) (by omega) (by omega)
          rw [heq1]; exact hvals1 c hp1 hp2
        · exact hvals2 c hp3 hc
      · exact hvals' r' (by omega) hr2 c hc hMask
    · intro a ha
      rw [hout' a fun r' hr1 hr2 c hc hm k hk => ha r' (by omega) hr2 c hc hm k hk, h3_mem]
      rw [hout2 a fun c hc1 hc2 k hk => by
            dsimp only [rowPtr]; rw [bv64_add_ofNat_eq]
            have hA : r * rowBytes + (2 * c + k) = r * rowBytes + 2 * c + k := by omega
            rw [hA]; exact ha r (Nat.le_refl _) hrl c hc2 (Or.inr hc1) k hk]
      exact hout1 a fun c hc1 hc2 k hk => by
        dsimp only [rowPtr]; rw [bv64_add_ofNat_eq]
        have hA : r * rowBytes + (2 * c + k) = r * rowBytes + 2 * c + k := by omega
        rw [hA]; exact ha r (Nat.le_refl _) hrl c (by omega) (Or.inl ⟨hc1, hc2⟩) k hk
    · intro r0 hr1 hr2
      rw [hreg' r0 hr1 hr2, hs3]
      have hne := reg_ne_of_range hr1 hr2
      simp only [setPC_readReg64, readReg64_writeReg64_gpr,
        beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 11 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 10 (Or.inl (by omega)) (by omega)), Bool.false_eq_true, ↓reduceIte]
      exact h2_reg r0 (hne 12 (Or.inl (by omega)) (by omega)) (hne 13 (Or.inl (by omega)) (by omega))

/-- Exact specification of `fn_fill_prefill_mask` (`pcAt 901`): zeroes `prefillLen * rowBytes`
    bytes at `maskScratchAddr`, then fills each row `r < prefillLen` with `maskFP16` at columns
    `[p0, ctxLen - prefillLen)` and `[ctxLen - prefillLen + r + 1, ctxLen)` (matching `fillPrefillMask`). -/
theorem fn_fill_prefill_mask_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {cfgPtr maskAddr retPc : BitVec 64}
    {p0 prefillLen ctxLen rowBytes : Nat} {maskFP16 : UInt16}
    (hMod8 : (prefillLen * rowBytes) % 8 = 0)
    (hPreCtx : prefillLen ≤ ctxLen)
    (h2c : 2 * ctxLen ≤ rowBytes)
    (hRowLt : rowBytes < 2 ^ 64)
    (hMulLt : prefillLen * rowBytes < 2 ^ 64)
    (hp0Lt : p0 < 2 ^ 64)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 901)
    (hcode : LlmCodeLoaded s.cpu.mem)
    (hx0 : s.cpu.readReg64 .x0 = BitVec.ofNat 64 p0)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = cfgPtr)
    (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hMaskAddr : FrozenRead64 s.cpu.mem (cfgPtr + 0x108#64) maskAddr)
    (hMaskPre : FrozenRead64 s.cpu.mem (cfgPtr + 0x1c8#64) (BitVec.ofNat 64 (prefillLen * rowBytes)))
    (hCtx : FrozenRead64 s.cpu.mem (cfgPtr + 0x90#64) (BitVec.ofNat 64 ctxLen))
    (hPre : FrozenRead64 s.cpu.mem (cfgPtr + 0x98#64) (BitVec.ofNat 64 prefillLen))
    (hMaskVal : FrozenRead64 s.cpu.mem (cfgPtr + 0xc8#64) (maskFP16.toBitVec.zeroExtend 64))
    (hRow : FrozenRead64 s.cpu.mem (cfgPtr + 0x1d8#64) (BitVec.ofNat 64 rowBytes))
    (hcwMask : s.cpu.mem.canWrite maskAddr (prefillLen * rowBytes) = true)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = retPc →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      (∀ r < prefillLen, ∀ c < ctxLen,
        s'.cpu.mem.read16 (maskAddr + BitVec.ofNat 64 (r * rowBytes + 2 * c)) =
          if (p0 ≤ c ∧ c < ctxLen - prefillLen) ∨ ctxLen - prefillLen + r + 1 ≤ c then
            maskFP16.toBitVec
          else 0#16) →
      (∀ r < prefillLen, ∀ b, 2 * ctxLen ≤ b → b < rowBytes →
        s'.cpu.mem.read8 (maskAddr + BitVec.ofNat 64 (r * rowBytes + b)) = 0#8) →
      (∀ a, (∀ j < prefillLen * rowBytes, a ≠ maskAddr + BitVec.ofNat 64 j) →
        s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r0 : BitVec 5, 16 ≤ r0.toNat → r0.toNat ≤ 28 →
        s'.cpu.readReg64 (.gpr r0) = s.cpu.readReg64 (.gpr r0)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have h8q : 8 * (prefillLen * rowBytes / 8) = prefillLen * rowBytes := by omega
  refine ls_movReg 901 (.gpr 29#5) (.gpr 30#5) retPc hrun hpc hcode hlr ?_
  refine ls_movReg 902 .x3 .x0 (BitVec.ofNat 64 p0) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hx0]) ?_
  refine ls_ldr64 903 .x0 (.gpr 19#5) 0x108#64 (cfgPtr + 0x108#64) maskAddr
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hMaskAddr.1 hMaskAddr.2.1 ?_
  refine ls_ldr64 904 .x1 (.gpr 19#5) 0x1c8#64 (cfgPtr + 0x1c8#64) (BitVec.ofNat 64 (prefillLen * rowBytes))
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hMaskPre.1 hMaskPre.2.1 ?_
  refine ls_bl 905 527 0xfffffffffffffa18#64 (by simp [hrun]) rfl hcode ?_
  refine fn_memzero8_spec (prefillLen * rowBytes / 8) (dst := maskAddr) (retPc := pcAt 906) (by omega)
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, h8q]) (by simp [readReg64_writeReg64_gpr])
    (by rw [h8q]; exact hcwMask) ?_
  intro s1 hrun1 hpc1 hf1 hzero1 hout1 hos1 hdev1 hreg1
  have hcode1 := hf1.codeLoaded hcode
  have hCtx1 := hCtx.of_frame hf1; have hPre1 := hPre.of_frame hf1
  have hMV1 := hMaskVal.of_frame hf1; have hRow1 := hRow.of_frame hf1; have hMA1 := hMaskAddr.of_frame hf1
  have h1_x3 : s1.cpu.readReg64 .x3 = BitVec.ofNat 64 p0 := by
    rw [hreg1 3#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr]
  have h1_x19 : s1.cpu.readReg64 (.gpr 19#5) = cfgPtr := by
    rw [hreg1 19#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hx19]
  have h1_x29 : s1.cpu.readReg64 (.gpr 29#5) = retPc := by
    rw [hreg1 29#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr]
  refine ls_ldr64 906 .x4 (.gpr 19#5) 0x90#64 (cfgPtr + 0x90#64) (BitVec.ofNat 64 ctxLen)
    hrun1 hpc1 hcode1 (by simp [h1_x19]) hCtx1.1 hCtx1.2.1 ?_
  refine ls_ldr64 907 .x5 (.gpr 19#5) 0x98#64 (cfgPtr + 0x98#64) (BitVec.ofNat 64 prefillLen)
    (by simp [hrun1]) rfl hcode1 (by simp [readReg64_writeReg64_gpr, h1_x19]) hPre1.1 hPre1.2.1 ?_
  refine ls_subReg 908 .x6 .x4 .x5 (BitVec.ofNat 64 (ctxLen - prefillLen)) (by simp [hrun1]) rfl hcode1
    (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          show (4#5 == 31#5) = false by decide, show (4#5 == 5#5) = false by decide,
          show (5#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        rw [bv64_sub_ofNat hPreCtx (by omega)]) ?_
  refine ls_ldr64 909 .x7 (.gpr 19#5) 0xc8#64 (cfgPtr + 0xc8#64) (maskFP16.toBitVec.zeroExtend 64)
    (by simp [hrun1]) rfl hcode1 (by simp [readReg64_writeReg64_gpr, h1_x19]) hMV1.1 hMV1.2.1 ?_
  refine ls_ldr64 910 .x8 (.gpr 19#5) 0x1d8#64 (cfgPtr + 0x1d8#64) (BitVec.ofNat 64 rowBytes)
    (by simp [hrun1]) rfl hcode1 (by simp [readReg64_writeReg64_gpr, h1_x19]) hRow1.1 hRow1.2.1 ?_
  refine ls_ldr64 911 .x10 (.gpr 19#5) 0x108#64 (cfgPtr + 0x108#64) maskAddr
    (by simp [hrun1]) rfl hcode1 (by simp [readReg64_writeReg64_gpr, h1_x19]) hMA1.1 hMA1.2.1 ?_
  refine ls_movz 912 .x11 0#16 0 0#64 (by simp [hrun1]) rfl hcode1 ?_
  refine fill_pre_mask_row_spec prefillLen (maskAddr := maskAddr) (retPc := retPc)
    (r := 0) (p0 := p0) (prefillLen := prefillLen) (ctxLen := ctxLen) (rowBytes := rowBytes) (maskFP16 := maskFP16)
    (by omega) hPreCtx h2c hRowLt hMulLt hp0Lt
    (by simp [hrun1]) rfl hcode1
    (by simp [readReg64_writeReg64_gpr, h1_x3])
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, h1_x29])
    (hf1.canWrite hcwMask) ?_
  intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
  have hltCell : ∀ r0 < prefillLen, ∀ off < rowBytes, r0 * rowBytes + off < prefillLen * rowBytes := fun r0 hr0 off hoff => by
    have h1 : (r0 + 1) * rowBytes ≤ prefillLen * rowBytes := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  have hneRow : ∀ r1 r2 off1 off2, r1 ≠ r2 → off1 < rowBytes → off2 < rowBytes →
      r1 * rowBytes + off1 ≠ r2 * rowBytes + off2 := fun r1 r2 o1 o2 hne ho1 ho2 => by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (r1 + 1) * rowBytes ≤ r2 * rowBytes := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    · have : (r2 + 1) * rowBytes ≤ r1 * rowBytes := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at this; omega
  refine hcont s' hrun' hpc' (hf1.trans hf') ?_ ?_ ?_ (hos'.trans hos1) (hdev'.trans hdev1) ?_
  · intro r hr c hc
    by_cases hM : (p0 ≤ c ∧ c < ctxLen - prefillLen) ∨ ctxLen - prefillLen + r + 1 ≤ c
    · simp only [hM, ↓reduceIte]; exact hvals' r (Nat.zero_le _) hr c hc hM
    · simp only [hM, ↓reduceIte]
      have h0 : s'.cpu.mem.read8 (maskAddr + BitVec.ofNat 64 (r * rowBytes + 2 * c) + 0#64) = 0#8 := by
        rw [BitVec.add_zero, hout' _ fun r' _ hr' c' hc' hM' k hk => by
          have hne : r * rowBytes + 2 * c ≠ r' * rowBytes + 2 * c' + k := by
            by_cases hre : r = r'
            · subst hre
              have hcne : c ≠ c' := fun hce => by subst hce; exact hM hM'
              omega
            · simpa [Nat.add_assoc] using hneRow r r' (2 * c) (2 * c' + k) hre (by omega) (by omega)
          exact bv64_add_ne_of_lt (by have := hltCell r hr (2 * c) (by omega); omega)
            (by have := hltCell r' hr' (2 * c' + k) (by omega); omega) hne]
        exact hzero1 (r * rowBytes + 2 * c) (by have := hltCell r hr (2 * c) (by omega); omega)
      have h1 : s'.cpu.mem.read8 (maskAddr + BitVec.ofNat 64 (r * rowBytes + 2 * c) + 1#64) = 0#8 := by
        rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_eq,
            hout' _ fun r' _ hr' c' hc' hM' k hk => by
          have hne : r * rowBytes + 2 * c + 1 ≠ r' * rowBytes + 2 * c' + k := by
            by_cases hre : r = r'
            · subst hre
              have hcne : c ≠ c' := fun hce => by subst hce; exact hM hM'
              omega
            · simpa [Nat.add_assoc] using hneRow r r' (2 * c + 1) (2 * c' + k) hre (by omega) (by omega)
          exact bv64_add_ne_of_lt (by have := hltCell r hr (2 * c + 1) (by omega); omega)
            (by have := hltCell r' hr' (2 * c' + k) (by omega); omega) hne]
        exact hzero1 (r * rowBytes + 2 * c + 1) (by have := hltCell r hr (2 * c + 1) (by omega); omega)
      unfold Mem.read16; rw [h0, h1]; rfl
  · intro r hr b hb1 hb2
    rw [hout' _ fun r' _ hr' c' hc' _ k hk => by
      have hne : r * rowBytes + b ≠ r' * rowBytes + 2 * c' + k := by
        by_cases hre : r = r'
        · subst hre; omega
        · simpa [Nat.add_assoc] using hneRow r r' b (2 * c' + k) hre hb2 (by omega)
      exact bv64_add_ne_of_lt (by have := hltCell r hr b hb2; omega)
        (by have := hltCell r' hr' (2 * c' + k) (by omega); omega) hne]
    exact hzero1 (r * rowBytes + b) (by have := hltCell r hr b hb2; omega)
  · intro a ha
    rw [hout' a fun r' _ hr' c' hc' _ k hk => ha (r' * rowBytes + 2 * c' + k) (by simpa [Nat.add_assoc] using hltCell r' hr' (2 * c' + k) (by omega))]
    exact hout1 a fun j hj => ha j (by omega)
  · intro r0 hr1 hr2
    rw [hreg' r0 hr1 hr2]
    have hne := reg_ne_of_range hr1 hr2
    simp only [setPC_readReg64, readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 11 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 10 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 8 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 7 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 6 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 5 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 4 (Or.inl (by omega)) (by omega)), Bool.false_eq_true, ↓reduceIte]
    rw [hreg1 r0 (hne 0 (Or.inl (by omega)) (by omega)) (hne 1 (Or.inl (by omega)) (by omega))]
    simp [readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 29 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 3 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 1 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 0 (Or.inl (by omega)) (by omega))]


end Vane.Proofs.Elf.LlmHostOps
