module


import all Vane.Proofs.Elf.Llm.StepRules
import Vane.Proofs.Elf.Server.Inv
public import Vane.Proofs.Elf.Llm.Host.PackHelpers

public section

/-!
# Level-2 Host KV-Cache Write Subroutines (`Vane.Proofs.Elf.LlmHostOpsKv`)

Machine-level specifications for the two KV-cache writing Level-2 host
subroutines in `llmServerStartAsmItems`:
1. `fn_write_kv_decode_spec` (`pcAt 935..969`, including explicit
   `pos ≥ ctxLen - 1` no-op)
2. `fn_write_kv_prefill_spec` (`pcAt 970..1011`, skipping rows `≥ ctxLen - 1`)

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


-- ============================================================================
-- 3. `fn_write_kv_decode` (`pcAt 935..969`)
-- ============================================================================

private theorem write_kv_dec_head_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (remH : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {headSrc headDst : BitVec 64}
      {kvRowBytes persistPlaneBytes : Nat},
      remH < 2 ^ 64 →
      kvRowBytes % 8 = 0 →
      kvRowBytes ≤ persistPlaneBytes →
      remH * persistPlaneBytes < 2 ^ 64 →
      (∀ h1 < remH, ∀ i < kvRowBytes, ∀ h2 < remH, ∀ j < kvRowBytes,
        headDst + BitVec.ofNat 64 (h1 * persistPlaneBytes + i) ≠
          headSrc + BitVec.ofNat 64 (h2 * kvRowBytes + j)) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 955 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x4 = BitVec.ofNat 64 kvRowBytes →
      s.cpu.readReg64 .x6 = BitVec.ofNat 64 persistPlaneBytes →
      s.cpu.readReg64 .x10 = BitVec.ofNat 64 remH →
      s.cpu.readReg64 .x11 = headSrc →
      s.cpu.readReg64 .x12 = headDst →
      (∀ h < remH, s.cpu.mem.canRead (headSrc + BitVec.ofNat 64 (h * kvRowBytes)) kvRowBytes = true) →
      (∀ h < remH, s.cpu.mem.canWrite (headDst + BitVec.ofNat 64 (h * persistPlaneBytes)) kvRowBytes = true) →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = pcAt 964 →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ h < remH, ∀ b < kvRowBytes,
          s'.cpu.mem.read8 (headDst + BitVec.ofNat 64 (h * persistPlaneBytes + b)) =
            s.cpu.mem.read8 (headSrc + BitVec.ofNat 64 (h * kvRowBytes + b))) →
        (∀ a, (∀ h < remH, ∀ b < kvRowBytes, a ≠ headDst + BitVec.ofNat 64 (h * persistPlaneBytes + b)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 30#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction remH with
  | zero =>
    intro s tr _ _ _ _ _ _ _ _ _ hrun hpc hcode _ _ hx10 _ _ _ _ hcont
    refine ls_cbz_true 955 964 .x10 0x24#64 hrun hpc hcode (by simpa using hx10) ?_
    exact hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun _ h => by omega) (fun _ _ => rfl) rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl)
  | succ remH' ih =>
    intro s tr headSrc headDst kvRowBytes persistPlaneBytes hRemLt hMod8 hLe hMulLt hDisj
      hrun hpc hcode hx4 hx6 hx10 hx11 hx12 hcr hcw hcont
    have hne0 : BitVec.ofNat 64 (remH' + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt] at this; omega
    have h8q : 8 * (kvRowBytes / 8) = kvRowBytes := by omega
    have hRowLt : kvRowBytes < 2 ^ 64 := by
      have : persistPlaneBytes ≤ (remH' + 1) * persistPlaneBytes := Nat.le_mul_of_pos_left _ (by omega)
      omega
    refine ls_cbz_false 955 .x10 0x24#64 hrun hpc hcode (by rw [hx10]; exact hne0) ?_
    refine ls_movReg 956 .x0 .x12 headDst (by simp [hrun]) rfl hcode (by simp [hx12]) ?_
    refine ls_movReg 957 .x1 .x11 headSrc (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx11]) ?_
    refine ls_movReg 958 .x2 .x4 (BitVec.ofNat 64 kvRowBytes) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx4]) ?_
    refine ls_bl 959 533 0xfffffffffffff958#64 (by simp [hrun]) rfl hcode ?_
    refine fn_memcpy8_spec (kvRowBytes / 8) (dst := headDst) (src := headSrc) (retPc := pcAt 960)
      (by omega) (fun i hi j hj => by simpa using hDisj 0 (Nat.zero_lt_succ _) i (by omega) 0 (Nat.zero_lt_succ _) j (by omega))
      (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr])
      (by simp [readReg64_writeReg64_gpr])
      (by simp [readReg64_writeReg64_gpr, h8q])
      (by simp [readReg64_writeReg64_gpr])
      (by rw [h8q]; simpa using hcw 0 (Nat.zero_lt_succ _))
      (by rw [h8q]; simpa using hcr 0 (Nat.zero_lt_succ _)) ?_
    intro s1 hrun1 hpc1 hf1 hcp1 hout1 hos1 hdev1 hreg1
    have hcode1 := hf1.codeLoaded hcode
    have h1_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 9#5 → r ≠ 30#5 →
        s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h9 h30 => by
      rw [hreg1 r h0 h1 h2 h9]
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0, beq_false_of_ne h1,
          beq_false_of_ne h2, beq_false_of_ne h30]
    refine ls_addRegLsl 960 .x11 .x11 .x4 0 (headSrc + BitVec.ofNat 64 kvRowBytes) hrun1 hpc1 hcode1
      (by rw [h1_reg 11#5 (by decide) (by decide) (by decide) (by decide) (by decide),
              h1_reg 4#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx11, hx4]; simp) ?_
    refine ls_addRegLsl 961 .x12 .x12 .x6 0 (headDst + BitVec.ofNat 64 persistPlaneBytes) (by simp [hrun1]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr,
            h1_reg 12#5 (by decide) (by decide) (by decide) (by decide) (by decide),
            h1_reg 6#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx12, hx6]) ?_
    refine ls_subImm 962 .x10 .x10 1#12 false (BitVec.ofNat 64 remH') (by simp [hrun1]) rfl hcode1
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            show (10#5 == 31#5) = false by decide, show (10#5 == 12#5) = false by decide,
            show (10#5 == 11#5) = false by decide, Bool.false_eq_true, ↓reduceIte,
            h1_reg 10#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx10,
            show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
          rw [bv64_sub_ofNat (by omega) (by omega)]; congr 1) ?_
    refine ls_b 963 955 0xffffffffffffffe0#64 (by simp [hrun1]) rfl hcode1 ?_
    apply srv_with_state; intro s2 hs2
    have h2_mem : s2.cpu.mem = s1.cpu.mem := by rw [hs2]; rfl
    have hShP : ∀ (p : BitVec 64) (h b : Nat),
        p + BitVec.ofNat 64 persistPlaneBytes + BitVec.ofNat 64 (h * persistPlaneBytes + b) =
        p + BitVec.ofNat 64 ((h + 1) * persistPlaneBytes + b) := fun p h b => by
      rw [bv64_add_ofNat_eq]; congr 1
      exact congrArg (BitVec.ofNat 64) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have hShR : ∀ (p : BitVec 64) (h b : Nat),
        p + BitVec.ofNat 64 kvRowBytes + BitVec.ofNat 64 (h * kvRowBytes + b) =
        p + BitVec.ofNat 64 ((h + 1) * kvRowBytes + b) := fun p h b => by
      rw [bv64_add_ofNat_eq]; congr 1
      exact congrArg (BitVec.ofNat 64) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    refine ih (s := s2) (headSrc := headSrc + BitVec.ofNat 64 kvRowBytes)
      (headDst := headDst + BitVec.ofNat 64 persistPlaneBytes)
      (kvRowBytes := kvRowBytes) (persistPlaneBytes := persistPlaneBytes)
      (by omega) hMod8 hLe (by have : remH' * persistPlaneBytes ≤ (remH' + 1) * persistPlaneBytes := Nat.mul_le_mul_right _ (by omega); omega)
      (fun h1 hh1 i hi h2 hh2 j hj => by
        rw [hShP, hShR]; exact hDisj (h1 + 1) (Nat.succ_lt_succ hh1) i hi (h2 + 1) (Nat.succ_lt_succ hh2) j hj)
      (by rw [hs2]; simp [hrun1]) (by rw [hs2]; rfl) (h2_mem ▸ hcode1)
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 4#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx4])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 6#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx6])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (fun h hh => by rw [h2_mem]; have := hShR headSrc h 0; simp only [Nat.add_zero] at this; rw [this]; exact hf1.canRead (hcr (h + 1) (Nat.succ_lt_succ hh)))
      (fun h hh => by rw [h2_mem]; have := hShP headDst h 0; simp only [Nat.add_zero] at this; rw [this]; exact hf1.canWrite (hcw (h + 1) (Nat.succ_lt_succ hh))) ?_
    intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
    refine hcont s' hrun' hpc' (hf1.trans (h2_mem ▸ hf')) ?_ ?_
      (hos'.trans (by rw [hs2]; exact hos1)) (hdev'.trans (by rw [hs2]; exact hdev1)) ?_
    · intro h hh b hb
      cases h with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add]
        rw [hout' _ fun h' hh' b' hb' => by
          rw [hShP]
          have hlt2 : (h' + 1) * persistPlaneBytes + b' < (remH' + 1) * persistPlaneBytes := by
            have h1 : (h' + 1 + 1) * persistPlaneBytes ≤ (remH' + 1) * persistPlaneBytes := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          have hge : persistPlaneBytes ≤ (h' + 1) * persistPlaneBytes := Nat.le_mul_of_pos_left _ (by omega)
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega), h2_mem]
        exact hcp1 b (by omega)
      | succ h' =>
        have hh' : h' < remH' := by omega
        rw [← hShP, ← hShR, hvals' h' hh' b hb, h2_mem, hShR]
        exact hout1 _ fun j hj => by simpa using (hDisj 0 (Nat.zero_lt_succ _) j (by omega) (h' + 1) hh b hb).symm
    · intro a ha
      rw [hout' a fun h hh b hb => by rw [hShP]; exact ha (h + 1) (Nat.succ_lt_succ hh) b hb, h2_mem]
      exact hout1 a fun b hb => by simpa using ha 0 (Nat.zero_lt_succ _) b (by omega)
    · intro r h0 h1 h2 h9 h10 h11 h12 h30
      rw [hreg' r h0 h1 h2 h9 h10 h11 h12 h30, hs2]
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h10,
          beq_false_of_ne h11, beq_false_of_ne h12, h1_reg r h0 h1 h2 h9 h30]

private theorem write_kv_dec_surf_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (remS : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {srcSurf dstSurf retPc : BitVec 64}
      {posRowOff kvRowBytes persistPlaneBytes kvPersistBytes kvNewDecBytes numKVHeads : Nat},
      remS < 2 ^ 64 →
      numKVHeads < 2 ^ 64 →
      kvRowBytes % 8 = 0 →
      kvRowBytes ≤ persistPlaneBytes →
      posRowOff + kvRowBytes ≤ persistPlaneBytes →
      numKVHeads * persistPlaneBytes ≤ kvPersistBytes →
      remS * kvPersistBytes < 2 ^ 64 →
      (∀ s1 < remS, ∀ h1 < numKVHeads, ∀ i < kvRowBytes, ∀ s2 < remS, ∀ h2 < numKVHeads, ∀ j < kvRowBytes,
        dstSurf + BitVec.ofNat 64 (s1 * kvPersistBytes + posRowOff + h1 * persistPlaneBytes + i) ≠
          srcSurf + BitVec.ofNat 64 (s2 * kvNewDecBytes + h2 * kvRowBytes + j)) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 951 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x3 = BitVec.ofNat 64 remS →
      s.cpu.readReg64 .x4 = BitVec.ofNat 64 kvRowBytes →
      s.cpu.readReg64 .x5 = BitVec.ofNat 64 posRowOff →
      s.cpu.readReg64 .x6 = BitVec.ofNat 64 persistPlaneBytes →
      s.cpu.readReg64 .x7 = srcSurf →
      s.cpu.readReg64 .x8 = dstSurf →
      s.cpu.readReg64 .x13 = BitVec.ofNat 64 kvPersistBytes →
      s.cpu.readReg64 .x14 = BitVec.ofNat 64 kvNewDecBytes →
      s.cpu.readReg64 .x15 = BitVec.ofNat 64 numKVHeads →
      s.cpu.readReg64 (.gpr 29#5) = retPc →
      (∀ si < remS, ∀ h < numKVHeads,
        s.cpu.mem.canRead (srcSurf + BitVec.ofNat 64 (si * kvNewDecBytes + h * kvRowBytes)) kvRowBytes = true) →
      (∀ si < remS, ∀ h < numKVHeads,
        s.cpu.mem.canWrite (dstSurf + BitVec.ofNat 64 (si * kvPersistBytes + posRowOff + h * persistPlaneBytes)) kvRowBytes = true) →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = retPc →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ si < remS, ∀ h < numKVHeads, ∀ b < kvRowBytes,
          s'.cpu.mem.read8 (dstSurf + BitVec.ofNat 64 (si * kvPersistBytes + posRowOff + h * persistPlaneBytes + b)) =
            s.cpu.mem.read8 (srcSurf + BitVec.ofNat 64 (si * kvNewDecBytes + h * kvRowBytes + b))) →
        (∀ a, (∀ si < remS, ∀ h < numKVHeads, ∀ b < kvRowBytes,
          a ≠ dstSurf + BitVec.ofNat 64 (si * kvPersistBytes + posRowOff + h * persistPlaneBytes + b)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction remS with
  | zero =>
    intro s tr _ _ retPc _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun hpc hcode hx3 _ _ _ _ _ _ _ _ hx29 _ _ hcont
    refine ls_cbz_true 951 968 .x3 0x44#64 hrun hpc hcode (by simpa using hx3) ?_
    refine ls_movReg 968 (.gpr 30#5) (.gpr 29#5) retPc (by simp [hrun]) rfl hcode (by simp [hx29]) ?_
    refine ls_ret 969 retPc (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr]) ?_
    refine hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun _ h => by omega) (fun _ _ => rfl) rfl rfl ?_
    intro r hr1 hr2
    have hne := reg_ne_of_range hr1 hr2
    simp [readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega))]
  | succ remS' ih =>
    intro s tr srcSurf dstSurf retPc posRowOff kvRowBytes persistPlaneBytes kvPersistBytes kvNewDecBytes numKVHeads
      hRemLt hHeadsLt hMod8 hLe hPosFit hHeadsLe hMulLt hDisj hrun hpc hcode
      hx3 hx4 hx5 hx6 hx7 hx8 hx13 hx14 hx15 hx29 hcr hcw hcont
    have hne0 : BitVec.ofNat 64 (remS' + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt] at this; omega
    have hPersLe : kvPersistBytes ≤ (remS' + 1) * kvPersistBytes := Nat.le_mul_of_pos_left _ (by omega)
    refine ls_cbz_false 951 .x3 0x44#64 hrun hpc hcode (by rw [hx3]; exact hne0) ?_
    refine ls_movReg 952 .x10 .x15 (BitVec.ofNat 64 numKVHeads) (by simp [hrun]) rfl hcode (by simp [hx15]) ?_
    refine ls_movReg 953 .x11 .x7 srcSurf (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx7]) ?_
    refine ls_addRegLsl 954 .x12 .x8 .x5 0 (dstSurf + BitVec.ofNat 64 posRowOff) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx8, hx5]) ?_
    refine write_kv_dec_head_spec numKVHeads (headSrc := srcSurf) (headDst := dstSurf + BitVec.ofNat 64 posRowOff)
      (kvRowBytes := kvRowBytes) (persistPlaneBytes := persistPlaneBytes) hHeadsLt hMod8 hLe (by omega)
      (fun h1 hh1 i hi h2 hh2 j hj => by
        rw [bv64_add_ofNat_eq]
        simpa [Nat.zero_mul, Nat.zero_add, Nat.add_assoc] using
          hDisj 0 (Nat.zero_lt_succ _) h1 hh1 i hi 0 (Nat.zero_lt_succ _) h2 hh2 j hj)
      (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx4]) (by simp [readReg64_writeReg64_gpr, hx6])
      (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr])
      (fun h hh => by simpa [Nat.zero_mul, Nat.zero_add] using hcr 0 (Nat.zero_lt_succ _) h hh)
      (fun h hh => by rw [bv64_add_ofNat_eq]; simpa [Nat.zero_mul, Nat.zero_add] using hcw 0 (Nat.zero_lt_succ _) h hh) ?_
    intro s1 hrun1 hpc1 hf1 hvals1 hout1 hos1 hdev1 hreg1
    have hcode1 := hf1.codeLoaded hcode
    have h1_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 30#5 →
        s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h9 h10 h11 h12 h30 => by
      rw [hreg1 r h0 h1 h2 h9 h10 h11 h12 h30]
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h10, beq_false_of_ne h11, beq_false_of_ne h12]
    refine ls_addRegLsl 964 .x7 .x7 .x14 0 (srcSurf + BitVec.ofNat 64 kvNewDecBytes) hrun1 hpc1 hcode1
      (by rw [h1_reg 7#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
              h1_reg 14#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx7, hx14]; simp) ?_
    refine ls_addRegLsl 965 .x8 .x8 .x13 0 (dstSurf + BitVec.ofNat 64 kvPersistBytes) (by simp [hrun1]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr,
            h1_reg 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            h1_reg 13#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx8, hx13]) ?_
    refine ls_subImm 966 .x3 .x3 1#12 false (BitVec.ofNat 64 remS') (by simp [hrun1]) rfl hcode1
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            show (3#5 == 31#5) = false by decide, show (3#5 == 8#5) = false by decide,
            show (3#5 == 7#5) = false by decide, Bool.false_eq_true, ↓reduceIte,
            h1_reg 3#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx3,
            show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
          rw [bv64_sub_ofNat (by omega) (by omega)]; congr 1) ?_
    refine ls_b 967 951 0xffffffffffffffc0#64 (by simp [hrun1]) rfl hcode1 ?_
    apply srv_with_state; intro s2 hs2
    have h2_mem : s2.cpu.mem = s1.cpu.mem := by rw [hs2]; rfl
    have hShD : ∀ (si h b : Nat),
        dstSurf + BitVec.ofNat 64 kvPersistBytes + BitVec.ofNat 64 (si * kvPersistBytes + posRowOff + h * persistPlaneBytes + b) =
        dstSurf + BitVec.ofNat 64 ((si + 1) * kvPersistBytes + posRowOff + h * persistPlaneBytes + b) := fun si h b => by
      rw [bv64_add_ofNat_eq]; congr 1
      exact congrArg (BitVec.ofNat 64) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have hShS : ∀ (si h b : Nat),
        srcSurf + BitVec.ofNat 64 kvNewDecBytes + BitVec.ofNat 64 (si * kvNewDecBytes + h * kvRowBytes + b) =
        srcSurf + BitVec.ofNat 64 ((si + 1) * kvNewDecBytes + h * kvRowBytes + b) := fun si h b => by
      rw [bv64_add_ofNat_eq]; congr 1
      exact congrArg (BitVec.ofNat 64) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    refine ih (s := s2) (srcSurf := srcSurf + BitVec.ofNat 64 kvNewDecBytes)
      (dstSurf := dstSurf + BitVec.ofNat 64 kvPersistBytes) (retPc := retPc)
      (posRowOff := posRowOff) (kvRowBytes := kvRowBytes) (persistPlaneBytes := persistPlaneBytes)
      (kvPersistBytes := kvPersistBytes) (kvNewDecBytes := kvNewDecBytes) (numKVHeads := numKVHeads)
      (by omega) hHeadsLt hMod8 hLe hPosFit hHeadsLe (by have : remS' * kvPersistBytes ≤ (remS' + 1) * kvPersistBytes := Nat.mul_le_mul_right _ (by omega); omega)
      (fun s1' hs1' h1 hh1 i hi s2' hs2' h2 hh2 j hj => by
        rw [hShD, hShS]; exact hDisj (s1' + 1) (Nat.succ_lt_succ hs1') h1 hh1 i hi (s2' + 1) (Nat.succ_lt_succ hs2') h2 hh2 j hj)
      (by rw [hs2]; simp [hrun1]) (by rw [hs2]; rfl) (h2_mem ▸ hcode1)
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 4#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx4])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 5#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx5])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 6#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx6])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 13#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx13])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 14#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx14])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 15#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx15])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 29#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx29])
      (fun si hsi h hh => by rw [h2_mem]; have := hShS si h 0; simp only [Nat.add_zero] at this; rw [this]; exact hf1.canRead (hcr (si + 1) (Nat.succ_lt_succ hsi) h hh))
      (fun si hsi h hh => by rw [h2_mem]; have := hShD si h 0; simp only [Nat.add_zero] at this; rw [this]; exact hf1.canWrite (hcw (si + 1) (Nat.succ_lt_succ hsi) h hh)) ?_
    intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
    refine hcont s' hrun' hpc' (hf1.trans (h2_mem ▸ hf')) ?_ ?_
      (hos'.trans (by rw [hs2]; exact hos1)) (hdev'.trans (by rw [hs2]; exact hdev1)) ?_
    · intro si hsi h hh b hb
      cases si with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add]
        have hlt0 : posRowOff + h * persistPlaneBytes + b < kvPersistBytes := by
          have h1 : (h + 1) * persistPlaneBytes ≤ numKVHeads * persistPlaneBytes := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        rw [hout' _ fun si' hsi' h' hh' b' hb' => by
          rw [hShD]
          have hlt2 : (si' + 1) * kvPersistBytes + posRowOff + h' * persistPlaneBytes + b' < (remS' + 1) * kvPersistBytes := by
            have h1 : (h' + 1) * persistPlaneBytes ≤ numKVHeads * persistPlaneBytes := Nat.mul_le_mul_right _ (by omega)
            have h2 : (si' + 1 + 1) * kvPersistBytes ≤ (remS' + 1) * kvPersistBytes := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1
            rw [Nat.add_mul, Nat.one_mul] at h2; omega
          have hge : kvPersistBytes ≤ (si' + 1) * kvPersistBytes := Nat.le_mul_of_pos_left _ (by omega)
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega), h2_mem]
        have ha : dstSurf + BitVec.ofNat 64 (posRowOff + h * persistPlaneBytes + b) =
            dstSurf + BitVec.ofNat 64 posRowOff + BitVec.ofNat 64 (h * persistPlaneBytes + b) := by
          rw [bv64_add_ofNat_eq]; congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
        rw [ha]; exact hvals1 h hh b hb
      | succ si' =>
        have hsi' : si' < remS' := by omega
        rw [← hShD, ← hShS, hvals' si' hsi' h hh b hb, h2_mem, hShS]
        exact hout1 _ fun h1 hh1 i hi => by
          rw [bv64_add_ofNat_eq]
          have hA : posRowOff + (h1 * persistPlaneBytes + i) = 0 * kvPersistBytes + posRowOff + h1 * persistPlaneBytes + i := by omega
          rw [hA]; exact (hDisj 0 (Nat.zero_lt_succ _) h1 hh1 i hi (si' + 1) hsi h hh b hb).symm
    · intro a ha
      rw [hout' a fun si hsi h hh b hb => by rw [hShD]; exact ha (si + 1) (Nat.succ_lt_succ hsi) h hh b hb, h2_mem]
      exact hout1 a fun h hh b hb => by
        rw [bv64_add_ofNat_eq]
        have hA : posRowOff + (h * persistPlaneBytes + b) = 0 * kvPersistBytes + posRowOff + h * persistPlaneBytes + b := by omega
        rw [hA]; exact ha 0 (Nat.zero_lt_succ _) h hh b hb
    · intro r hr1 hr2
      rw [hreg' r hr1 hr2, hs2]
      have hne := reg_ne_of_range hr1 hr2
      simp only [setPC_readReg64, readReg64_writeReg64_gpr,
        beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 3 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 8 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 7 (Or.inl (by omega)) (by omega)), Bool.false_eq_true, ↓reduceIte]
      exact h1_reg r (hne 0 (Or.inl (by omega)) (by omega)) (hne 1 (Or.inl (by omega)) (by omega))
        (hne 2 (Or.inl (by omega)) (by omega)) (hne 9 (Or.inl (by omega)) (by omega))
        (hne 10 (Or.inl (by omega)) (by omega)) (hne 11 (Or.inl (by omega)) (by omega))
        (hne 12 (Or.inl (by omega)) (by omega)) (hne 30 (Or.inr (by omega)) (by omega))

/-- Exact specification of `fn_write_kv_decode` (`pcAt 935`):
    - When `pos ≥ ctxLen - 1`, performs an explicit no-op (memory completely unchanged!).
    - When `pos < ctxLen - 1`, copies `2 * layerCount` surfaces × `numKVHeads` heads × `kvRowBytes`
      from `kvNewScratchAddr` into `kvSlotBase + 2 * layerStart * kvPersistBytes + pos * kvRowBytes`. -/
theorem fn_write_kv_decode_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    {cfgPtr kvSlotBase kvNewScratch retPc : BitVec 64}
    {layerStart layerCount pos ctxLen kvRowBytes persistPlaneBytes kvPersistBytes kvNewDecBytes numKVHeads : Nat}
    (hCtxPos : 1 ≤ ctxLen)
    (hCtxLt : ctxLen < 2 ^ 64)
    (hPosLt : pos < 2 ^ 64)
    (hHeadsLt : numKVHeads < 2 ^ 64)
    (hSurfsLt : 2 * layerCount < 2 ^ 64)
    (hMod8 : kvRowBytes % 8 = 0)
    (hLe : kvRowBytes ≤ persistPlaneBytes)
    (hPersPlaneLt : persistPlaneBytes < 2 ^ 64)
    (hPosFit : pos < ctxLen - 1 → pos * kvRowBytes + kvRowBytes ≤ persistPlaneBytes)
    (hHeadsLe : numKVHeads * persistPlaneBytes ≤ kvPersistBytes)
    (hMulDst : (2 * layerStart + 2 * layerCount) * kvPersistBytes < 2 ^ 64)
    (hDisj : pos < ctxLen - 1 →
      ∀ s1 < 2 * layerCount, ∀ h1 < numKVHeads, ∀ i < kvRowBytes,
      ∀ s2 < 2 * layerCount, ∀ h2 < numKVHeads, ∀ j < kvRowBytes,
        kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * kvPersistBytes) +
          BitVec.ofNat 64 (s1 * kvPersistBytes + pos * kvRowBytes + h1 * persistPlaneBytes + i) ≠
        kvNewScratch + BitVec.ofNat 64 (s2 * kvNewDecBytes + h2 * kvRowBytes + j))
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 935)
    (hcode : LlmCodeLoaded s.cpu.mem)
    (hx0 : s.cpu.readReg64 .x0 = BitVec.ofNat 64 layerStart)
    (hx1 : s.cpu.readReg64 .x1 = BitVec.ofNat 64 layerCount)
    (hx2 : s.cpu.readReg64 .x2 = BitVec.ofNat 64 pos)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = cfgPtr)
    (hx26 : s.cpu.readReg64 (.gpr 26#5) = kvSlotBase)
    (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hCtx : FrozenRead64 s.cpu.mem (cfgPtr + 0x90#64) (BitVec.ofNat 64 ctxLen))
    (hRow : FrozenRead64 s.cpu.mem (cfgPtr + 0x158#64) (BitVec.ofNat 64 kvRowBytes))
    (hPersPlane : FrozenRead64 s.cpu.mem (cfgPtr + 0x1e0#64) (BitVec.ofNat 64 persistPlaneBytes))
    (hKvNew : FrozenRead64 s.cpu.mem (cfgPtr + 0x110#64) kvNewScratch)
    (hKvPers : FrozenRead64 s.cpu.mem (cfgPtr + 0x138#64) (BitVec.ofNat 64 kvPersistBytes))
    (hKvNewDec : FrozenRead64 s.cpu.mem (cfgPtr + 0x148#64) (BitVec.ofNat 64 kvNewDecBytes))
    (hNumH : FrozenRead64 s.cpu.mem (cfgPtr + 0xb8#64) (BitVec.ofNat 64 numKVHeads))
    (hcr : pos < ctxLen - 1 → ∀ si < 2 * layerCount, ∀ h < numKVHeads,
      s.cpu.mem.canRead (kvNewScratch + BitVec.ofNat 64 (si * kvNewDecBytes + h * kvRowBytes)) kvRowBytes = true)
    (hcw : pos < ctxLen - 1 → ∀ si < 2 * layerCount, ∀ h < numKVHeads,
      s.cpu.mem.canWrite (kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * kvPersistBytes) +
        BitVec.ofNat 64 (si * kvPersistBytes + pos * kvRowBytes + h * persistPlaneBytes)) kvRowBytes = true)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = retPc →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      (if pos < ctxLen - 1 then
        (∀ si < 2 * layerCount, ∀ h < numKVHeads, ∀ b < kvRowBytes,
          s'.cpu.mem.read8 (kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * kvPersistBytes) +
            BitVec.ofNat 64 (si * kvPersistBytes + pos * kvRowBytes + h * persistPlaneBytes + b)) =
          s.cpu.mem.read8 (kvNewScratch + BitVec.ofNat 64 (si * kvNewDecBytes + h * kvRowBytes + b))) ∧
        (∀ a, (∀ si < 2 * layerCount, ∀ h < numKVHeads, ∀ b < kvRowBytes,
          a ≠ kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * kvPersistBytes) +
            BitVec.ofNat 64 (si * kvPersistBytes + pos * kvRowBytes + h * persistPlaneBytes + b)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a)
       else s'.cpu.mem = s.cpu.mem) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  refine ls_movReg 935 (.gpr 29#5) (.gpr 30#5) retPc hrun hpc hcode hlr ?_
  refine ls_ldr64 936 .x3 (.gpr 19#5) 0x90#64 (cfgPtr + 0x90#64) (BitVec.ofNat 64 ctxLen)
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hCtx.1 hCtx.2.1 ?_
  refine ls_subImm 937 .x3 .x3 1#12 false (BitVec.ofNat 64 (ctxLen - 1)) (by simp [hrun]) rfl hcode
    (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          show (3#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
        rw [bv64_sub_ofNat hCtxPos hCtxLt]) ?_
  refine ls_cmpReg 938 .x2 .x3 (by simp [hrun]) rfl hcode ?_
  by_cases hPosGe : ctxLen - 1 ≤ pos
  · have hNotLt : ¬ (pos < ctxLen - 1) := by omega
    have hCondT : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 pos) (~~~(BitVec.ofNat 64 (ctxLen - 1))) true).2 = true := by
      rw [condHolds_hs_after_cmp64, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hPosLt, Nat.mod_eq_of_lt (by omega)]; exact hPosGe
    refine ls_bCond_true 939 968 .CS 0x74#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
            show (2#5 == 31#5) = false by decide, show (2#5 == 3#5) = false by decide,
            show (2#5 == 29#5) = false by decide, show (3#5 == 31#5) = false by decide,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx2]; exact hCondT) ?_
    refine ls_movReg 968 (.gpr 30#5) (.gpr 29#5) retPc (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr]) ?_
    refine ls_ret 969 retPc (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr]) ?_
    refine hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _) (by simp [hNotLt]) rfl rfl ?_
    intro r hr1 hr2
    have hne := reg_ne_of_range hr1 hr2
    simp [readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 29 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 3 (Or.inl (by omega)) (by omega))]
  · have hPosIn : pos < ctxLen - 1 := by omega
    have hCondF : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 pos) (~~~(BitVec.ofNat 64 (ctxLen - 1))) true).2 = false := by
      rw [condHolds_hs_after_cmp64, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hPosLt, Nat.mod_eq_of_lt (by omega)]; omega
    have hDstMul : (2 * layerStart) * kvPersistBytes < 2 ^ 64 := by
      rw [Nat.add_mul] at hMulDst; omega
    have hRemMul : (2 * layerCount) * kvPersistBytes < 2 ^ 64 := by
      rw [Nat.add_mul] at hMulDst; omega
    have hPosRowLt : pos * kvRowBytes < 2 ^ 64 := by have := hPosFit hPosIn; omega
    let dstSurf := kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * kvPersistBytes)
    refine ls_bCond_false 939 .CS 0x74#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
            show (2#5 == 31#5) = false by decide, show (2#5 == 3#5) = false by decide,
            show (2#5 == 29#5) = false by decide, show (3#5 == 31#5) = false by decide,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx2]; exact hCondF) ?_
    refine ls_addRegLsl 940 .x3 .x1 .x1 0 (BitVec.ofNat 64 (2 * layerCount)) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx1, bv64_add_self_ofNat]) ?_
    refine ls_ldr64 941 .x4 (.gpr 19#5) 0x158#64 (cfgPtr + 0x158#64) (BitVec.ofNat 64 kvRowBytes)
      (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hRow.1 hRow.2.1 ?_
    refine ls_mul 942 .x5 .x2 .x4 (BitVec.ofNat 64 (pos * kvRowBytes)) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx2]; exact bv64_mul_ofNat hPosRowLt) ?_
    refine ls_ldr64 943 .x6 (.gpr 19#5) 0x1e0#64 (cfgPtr + 0x1e0#64) (BitVec.ofNat 64 persistPlaneBytes)
      (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hPersPlane.1 hPersPlane.2.1 ?_
    refine ls_ldr64 944 .x7 (.gpr 19#5) 0x110#64 (cfgPtr + 0x110#64) kvNewScratch
      (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hKvNew.1 hKvNew.2.1 ?_
    refine ls_addRegLsl 945 .x8 .x0 .x0 0 (BitVec.ofNat 64 (2 * layerStart)) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx0, bv64_add_self_ofNat]) ?_
    refine ls_ldr64 946 .x13 (.gpr 19#5) 0x138#64 (cfgPtr + 0x138#64) (BitVec.ofNat 64 kvPersistBytes)
      (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hKvPers.1 hKvPers.2.1 ?_
    refine ls_mul 947 .x8 .x8 .x13 (BitVec.ofNat 64 ((2 * layerStart) * kvPersistBytes)) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr]; exact bv64_mul_ofNat hDstMul) ?_
    refine ls_addRegLsl 948 .x8 .x8 (.gpr 26#5) 0 dstSurf (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx26, dstSurf, BitVec.add_comm]) ?_
    refine ls_ldr64 949 .x14 (.gpr 19#5) 0x148#64 (cfgPtr + 0x148#64) (BitVec.ofNat 64 kvNewDecBytes)
      (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hKvNewDec.1 hKvNewDec.2.1 ?_
    refine ls_ldr64 950 .x15 (.gpr 19#5) 0xb8#64 (cfgPtr + 0xb8#64) (BitVec.ofNat 64 numKVHeads)
      (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hNumH.1 hNumH.2.1 ?_
    refine write_kv_dec_surf_spec (2 * layerCount) (srcSurf := kvNewScratch) (dstSurf := dstSurf) (retPc := retPc)
      (posRowOff := pos * kvRowBytes) (kvRowBytes := kvRowBytes) (persistPlaneBytes := persistPlaneBytes)
      (kvPersistBytes := kvPersistBytes) (kvNewDecBytes := kvNewDecBytes) (numKVHeads := numKVHeads)
      hSurfsLt hHeadsLt hMod8 hLe (hPosFit hPosIn) hHeadsLe hRemMul (hDisj hPosIn)
      (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr])
      (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr])
      (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr])
      (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr])
      (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr])
      (hcr hPosIn) (hcw hPosIn) ?_
    intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
    refine hcont s' hrun' hpc' hf' (by simp only [hPosIn, ↓reduceIte]; exact ⟨hvals', hout'⟩) hos' hdev' ?_
    intro r hr1 hr2
    rw [hreg' r hr1 hr2]
    have hne := reg_ne_of_range hr1 hr2
    simp [readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 29 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 15 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 14 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 13 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 8 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 7 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 6 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 5 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 4 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 3 (Or.inl (by omega)) (by omega))]
end Vane.Proofs.Elf.LlmHostOps
