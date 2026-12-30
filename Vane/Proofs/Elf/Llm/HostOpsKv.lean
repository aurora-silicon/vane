module

import all Vane.Proofs.Elf.Llm.StepRules
public import Vane.Proofs.Elf.Llm.HostOpsKv.Decode

import Vane.Proofs.Elf.Server.Inv
public import Vane.Proofs.Elf.Llm.HostPackHelpers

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
-- 4. `fn_write_kv_prefill` (`pcAt 970..1011`)
-- ============================================================================

private theorem write_kv_pre_head_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (remH : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {headSrc headDst : BitVec 64}
      {copyBytes persistPlaneBytes prefillNewPlaneBytes : Nat},
      remH < 2 ^ 64 →
      copyBytes % 8 = 0 →
      copyBytes ≤ persistPlaneBytes →
      remH * persistPlaneBytes < 2 ^ 64 →
      (∀ h1 < remH, ∀ i < copyBytes, ∀ h2 < remH, ∀ j < copyBytes,
        headDst + BitVec.ofNat 64 (h1 * persistPlaneBytes + i) ≠
          headSrc + BitVec.ofNat 64 (h2 * prefillNewPlaneBytes + j)) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 996 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x6 = BitVec.ofNat 64 persistPlaneBytes →
      s.cpu.readReg64 .x10 = BitVec.ofNat 64 remH →
      s.cpu.readReg64 .x11 = headSrc →
      s.cpu.readReg64 .x12 = headDst →
      s.cpu.readReg64 .x13 = BitVec.ofNat 64 copyBytes →
      s.cpu.readReg64 .x14 = BitVec.ofNat 64 prefillNewPlaneBytes →
      (∀ h < remH, s.cpu.mem.canRead (headSrc + BitVec.ofNat 64 (h * prefillNewPlaneBytes)) copyBytes = true) →
      (∀ h < remH, s.cpu.mem.canWrite (headDst + BitVec.ofNat 64 (h * persistPlaneBytes)) copyBytes = true) →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = pcAt 1005 →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ h < remH, ∀ b < copyBytes,
          s'.cpu.mem.read8 (headDst + BitVec.ofNat 64 (h * persistPlaneBytes + b)) =
            s.cpu.mem.read8 (headSrc + BitVec.ofNat 64 (h * prefillNewPlaneBytes + b))) →
        (∀ a, (∀ h < remH, ∀ b < copyBytes, a ≠ headDst + BitVec.ofNat 64 (h * persistPlaneBytes + b)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 30#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction remH with
  | zero =>
    intro s tr _ _ _ _ _ _ _ _ _ _ hrun hpc hcode _ hx10 _ _ _ _ _ _ hcont
    refine ls_cbz_true 996 1005 .x10 0x24#64 hrun hpc hcode (by simpa using hx10) ?_
    exact hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun _ h => by omega) (fun _ _ => rfl) rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl)
  | succ remH' ih =>
    intro s tr headSrc headDst copyBytes persistPlaneBytes prefillNewPlaneBytes hRemLt hMod8 hLe hMulLt hDisj
      hrun hpc hcode hx6 hx10 hx11 hx12 hx13 hx14 hcr hcw hcont
    have hne0 : BitVec.ofNat 64 (remH' + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt] at this; omega
    have h8q : 8 * (copyBytes / 8) = copyBytes := by omega
    have hCopyLt : copyBytes < 2 ^ 64 := by
      have : persistPlaneBytes ≤ (remH' + 1) * persistPlaneBytes := Nat.le_mul_of_pos_left _ (by omega)
      omega
    refine ls_cbz_false 996 .x10 0x24#64 hrun hpc hcode (by rw [hx10]; exact hne0) ?_
    refine ls_movReg 997 .x0 .x12 headDst (by simp [hrun]) rfl hcode (by simp [hx12]) ?_
    refine ls_movReg 998 .x1 .x11 headSrc (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx11]) ?_
    refine ls_movReg 999 .x2 .x13 (BitVec.ofNat 64 copyBytes) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx13]) ?_
    refine ls_bl 1000 533 0xfffffffffffff8b4#64 (by simp [hrun]) rfl hcode ?_
    refine fn_memcpy8_spec (copyBytes / 8) (dst := headDst) (src := headSrc) (retPc := pcAt 1001)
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
    refine ls_addRegLsl 1001 .x11 .x11 .x14 0 (headSrc + BitVec.ofNat 64 prefillNewPlaneBytes) hrun1 hpc1 hcode1
      (by rw [h1_reg 11#5 (by decide) (by decide) (by decide) (by decide) (by decide),
              h1_reg 14#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx11, hx14]; simp) ?_
    refine ls_addRegLsl 1002 .x12 .x12 .x6 0 (headDst + BitVec.ofNat 64 persistPlaneBytes) (by simp [hrun1]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr,
            h1_reg 12#5 (by decide) (by decide) (by decide) (by decide) (by decide),
            h1_reg 6#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx12, hx6]) ?_
    refine ls_subImm 1003 .x10 .x10 1#12 false (BitVec.ofNat 64 remH') (by simp [hrun1]) rfl hcode1
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            show (10#5 == 31#5) = false by decide, show (10#5 == 12#5) = false by decide,
            show (10#5 == 11#5) = false by decide, Bool.false_eq_true, ↓reduceIte,
            h1_reg 10#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx10,
            show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
          rw [bv64_sub_ofNat (by omega) (by omega)]; congr 1) ?_
    refine ls_b 1004 996 0xffffffffffffffe0#64 (by simp [hrun1]) rfl hcode1 ?_
    apply srv_with_state; intro s2 hs2
    have h2_mem : s2.cpu.mem = s1.cpu.mem := by rw [hs2]; rfl
    have hShP : ∀ (p : BitVec 64) (h b : Nat),
        p + BitVec.ofNat 64 persistPlaneBytes + BitVec.ofNat 64 (h * persistPlaneBytes + b) =
        p + BitVec.ofNat 64 ((h + 1) * persistPlaneBytes + b) := fun p h b => by
      rw [bv64_add_ofNat_eq]; congr 1
      exact congrArg (BitVec.ofNat 64) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have hShN : ∀ (p : BitVec 64) (h b : Nat),
        p + BitVec.ofNat 64 prefillNewPlaneBytes + BitVec.ofNat 64 (h * prefillNewPlaneBytes + b) =
        p + BitVec.ofNat 64 ((h + 1) * prefillNewPlaneBytes + b) := fun p h b => by
      rw [bv64_add_ofNat_eq]; congr 1
      exact congrArg (BitVec.ofNat 64) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    refine ih (s := s2) (headSrc := headSrc + BitVec.ofNat 64 prefillNewPlaneBytes)
      (headDst := headDst + BitVec.ofNat 64 persistPlaneBytes)
      (copyBytes := copyBytes) (persistPlaneBytes := persistPlaneBytes) (prefillNewPlaneBytes := prefillNewPlaneBytes)
      (by omega) hMod8 hLe (by have : remH' * persistPlaneBytes ≤ (remH' + 1) * persistPlaneBytes := Nat.mul_le_mul_right _ (by omega); omega)
      (fun h1 hh1 i hi h2 hh2 j hj => by
        rw [hShP, hShN]; exact hDisj (h1 + 1) (Nat.succ_lt_succ hh1) i hi (h2 + 1) (Nat.succ_lt_succ hh2) j hj)
      (by rw [hs2]; simp [hrun1]) (by rw [hs2]; rfl) (h2_mem ▸ hcode1)
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 6#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx6])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 13#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx13])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 14#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx14])
      (fun h hh => by rw [h2_mem]; have := hShN headSrc h 0; simp only [Nat.add_zero] at this; rw [this]; exact hf1.canRead (hcr (h + 1) (Nat.succ_lt_succ hh)))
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
        rw [← hShP, ← hShN, hvals' h' hh' b hb, h2_mem, hShN]
        exact hout1 _ fun j hj => by simpa using (hDisj 0 (Nat.zero_lt_succ _) j (by omega) (h' + 1) hh b hb).symm
    · intro a ha
      rw [hout' a fun h hh b hb => by rw [hShP]; exact ha (h + 1) (Nat.succ_lt_succ hh) b hb, h2_mem]
      exact hout1 a fun b hb => by simpa using ha 0 (Nat.zero_lt_succ _) b (by omega)
    · intro r h0 h1 h2 h9 h10 h11 h12 h30
      rw [hreg' r h0 h1 h2 h9 h10 h11 h12 h30, hs2]
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h10,
          beq_false_of_ne h11, beq_false_of_ne h12, h1_reg r h0 h1 h2 h9 h30]

private theorem write_kv_pre_surf_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (remS : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {cfgPtr srcSurf dstSurf retPc : BitVec 64}
      {p0RowOff copyBytes persistPlaneBytes prefillNewPlaneBytes kvPersistBytes kvNewPreBytes numKVHeads : Nat},
      remS < 2 ^ 64 →
      numKVHeads < 2 ^ 64 →
      copyBytes % 8 = 0 →
      copyBytes ≤ persistPlaneBytes →
      p0RowOff + copyBytes ≤ persistPlaneBytes →
      numKVHeads * persistPlaneBytes ≤ kvPersistBytes →
      remS * kvPersistBytes < 2 ^ 64 →
      (∀ s1 < remS, ∀ h1 < numKVHeads, ∀ i < copyBytes, ∀ s2 < remS, ∀ h2 < numKVHeads, ∀ j < copyBytes,
        dstSurf + BitVec.ofNat 64 (s1 * kvPersistBytes + p0RowOff + h1 * persistPlaneBytes + i) ≠
          srcSurf + BitVec.ofNat 64 (s2 * kvNewPreBytes + h2 * prefillNewPlaneBytes + j)) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 992 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x3 = BitVec.ofNat 64 remS →
      s.cpu.readReg64 .x4 = BitVec.ofNat 64 kvPersistBytes →
      s.cpu.readReg64 .x5 = BitVec.ofNat 64 p0RowOff →
      s.cpu.readReg64 .x6 = BitVec.ofNat 64 persistPlaneBytes →
      s.cpu.readReg64 .x7 = srcSurf →
      s.cpu.readReg64 .x8 = dstSurf →
      s.cpu.readReg64 .x13 = BitVec.ofNat 64 copyBytes →
      s.cpu.readReg64 .x14 = BitVec.ofNat 64 prefillNewPlaneBytes →
      s.cpu.readReg64 .x15 = BitVec.ofNat 64 numKVHeads →
      s.cpu.readReg64 (.gpr 19#5) = cfgPtr →
      s.cpu.readReg64 (.gpr 29#5) = retPc →
      FrozenRead64 s.cpu.mem (cfgPtr + 0x150#64) (BitVec.ofNat 64 kvNewPreBytes) →
      (∀ si < remS, ∀ h < numKVHeads,
        s.cpu.mem.canRead (srcSurf + BitVec.ofNat 64 (si * kvNewPreBytes + h * prefillNewPlaneBytes)) copyBytes = true) →
      (∀ si < remS, ∀ h < numKVHeads,
        s.cpu.mem.canWrite (dstSurf + BitVec.ofNat 64 (si * kvPersistBytes + p0RowOff + h * persistPlaneBytes)) copyBytes = true) →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = retPc →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ si < remS, ∀ h < numKVHeads, ∀ b < copyBytes,
          s'.cpu.mem.read8 (dstSurf + BitVec.ofNat 64 (si * kvPersistBytes + p0RowOff + h * persistPlaneBytes + b)) =
            s.cpu.mem.read8 (srcSurf + BitVec.ofNat 64 (si * kvNewPreBytes + h * prefillNewPlaneBytes + b))) →
        (∀ a, (∀ si < remS, ∀ h < numKVHeads, ∀ b < copyBytes,
          a ≠ dstSurf + BitVec.ofNat 64 (si * kvPersistBytes + p0RowOff + h * persistPlaneBytes + b)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction remS with
  | zero =>
    intro s tr _ _ _ retPc _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hrun hpc hcode hx3 _ _ _ _ _ _ _ _ _ hx29 _ _ _ hcont
    refine ls_cbz_true 992 1010 .x3 0x48#64 hrun hpc hcode (by simpa using hx3) ?_
    refine ls_movReg 1010 (.gpr 30#5) (.gpr 29#5) retPc (by simp [hrun]) rfl hcode (by simp [hx29]) ?_
    refine ls_ret 1011 retPc (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr]) ?_
    refine hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun _ h => by omega) (fun _ _ => rfl) rfl rfl ?_
    intro r hr1 hr2
    have hne := reg_ne_of_range hr1 hr2
    simp [readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega))]
  | succ remS' ih =>
    intro s tr cfgPtr srcSurf dstSurf retPc p0RowOff copyBytes persistPlaneBytes prefillNewPlaneBytes kvPersistBytes kvNewPreBytes numKVHeads
      hRemLt hHeadsLt hMod8 hLe hP0Fit hHeadsLe hMulLt hDisj hrun hpc hcode
      hx3 hx4 hx5 hx6 hx7 hx8 hx13 hx14 hx15 hx19 hx29 hKvNewPre hcr hcw hcont
    have hne0 : BitVec.ofNat 64 (remS' + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt] at this; omega
    have hPersLe : kvPersistBytes ≤ (remS' + 1) * kvPersistBytes := Nat.le_mul_of_pos_left _ (by omega)
    refine ls_cbz_false 992 .x3 0x48#64 hrun hpc hcode (by rw [hx3]; exact hne0) ?_
    refine ls_movReg 993 .x10 .x15 (BitVec.ofNat 64 numKVHeads) (by simp [hrun]) rfl hcode (by simp [hx15]) ?_
    refine ls_movReg 994 .x11 .x7 srcSurf (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx7]) ?_
    refine ls_addRegLsl 995 .x12 .x8 .x5 0 (dstSurf + BitVec.ofNat 64 p0RowOff) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx8, hx5]) ?_
    refine write_kv_pre_head_spec numKVHeads (headSrc := srcSurf) (headDst := dstSurf + BitVec.ofNat 64 p0RowOff)
      (copyBytes := copyBytes) (persistPlaneBytes := persistPlaneBytes) (prefillNewPlaneBytes := prefillNewPlaneBytes)
      hHeadsLt hMod8 hLe (by omega)
      (fun h1 hh1 i hi h2 hh2 j hj => by
        rw [bv64_add_ofNat_eq]
        simpa [Nat.zero_mul, Nat.zero_add, Nat.add_assoc] using
          hDisj 0 (Nat.zero_lt_succ _) h1 hh1 i hi 0 (Nat.zero_lt_succ _) h2 hh2 j hj)
      (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx6]) (by simp [readReg64_writeReg64_gpr])
      (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr])
      (by simp [readReg64_writeReg64_gpr, hx13]) (by simp [readReg64_writeReg64_gpr, hx14])
      (fun h hh => by simpa [Nat.zero_mul, Nat.zero_add] using hcr 0 (Nat.zero_lt_succ _) h hh)
      (fun h hh => by rw [bv64_add_ofNat_eq]; simpa [Nat.zero_mul, Nat.zero_add] using hcw 0 (Nat.zero_lt_succ _) h hh) ?_
    intro s1 hrun1 hpc1 hf1 hvals1 hout1 hos1 hdev1 hreg1
    have hcode1 := hf1.codeLoaded hcode
    have hNP1 := hKvNewPre.of_frame hf1
    have h1_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 30#5 →
        s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h9 h10 h11 h12 h30 => by
      rw [hreg1 r h0 h1 h2 h9 h10 h11 h12 h30]
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h10, beq_false_of_ne h11, beq_false_of_ne h12]
    refine ls_ldr64 1005 .x9 (.gpr 19#5) 0x150#64 (cfgPtr + 0x150#64) (BitVec.ofNat 64 kvNewPreBytes)
      hrun1 hpc1 hcode1 (by rw [h1_reg 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx19])
      hNP1.1 hNP1.2.1 ?_
    refine ls_addRegLsl 1006 .x7 .x7 .x9 0 (srcSurf + BitVec.ofNat 64 kvNewPreBytes) (by simp [hrun1]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr,
            h1_reg 7#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx7]) ?_
    refine ls_addRegLsl 1007 .x8 .x8 .x4 0 (dstSurf + BitVec.ofNat 64 kvPersistBytes) (by simp [hrun1]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr,
            h1_reg 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            h1_reg 4#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx8, hx4]) ?_
    refine ls_subImm 1008 .x3 .x3 1#12 false (BitVec.ofNat 64 remS') (by simp [hrun1]) rfl hcode1
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            show (3#5 == 31#5) = false by decide, show (3#5 == 8#5) = false by decide,
            show (3#5 == 7#5) = false by decide, show (3#5 == 9#5) = false by decide,
            Bool.false_eq_true, ↓reduceIte,
            h1_reg 3#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx3,
            show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
          rw [bv64_sub_ofNat (by omega) (by omega)]; congr 1) ?_
    refine ls_b 1009 992 0xffffffffffffffbc#64 (by simp [hrun1]) rfl hcode1 ?_
    apply srv_with_state; intro s2 hs2
    have h2_mem : s2.cpu.mem = s1.cpu.mem := by rw [hs2]; rfl
    have hShD : ∀ (si h b : Nat),
        dstSurf + BitVec.ofNat 64 kvPersistBytes + BitVec.ofNat 64 (si * kvPersistBytes + p0RowOff + h * persistPlaneBytes + b) =
        dstSurf + BitVec.ofNat 64 ((si + 1) * kvPersistBytes + p0RowOff + h * persistPlaneBytes + b) := fun si h b => by
      rw [bv64_add_ofNat_eq]; congr 1
      exact congrArg (BitVec.ofNat 64) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have hShS : ∀ (si h b : Nat),
        srcSurf + BitVec.ofNat 64 kvNewPreBytes + BitVec.ofNat 64 (si * kvNewPreBytes + h * prefillNewPlaneBytes + b) =
        srcSurf + BitVec.ofNat 64 ((si + 1) * kvNewPreBytes + h * prefillNewPlaneBytes + b) := fun si h b => by
      rw [bv64_add_ofNat_eq]; congr 1
      exact congrArg (BitVec.ofNat 64) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    refine ih (s := s2) (cfgPtr := cfgPtr) (srcSurf := srcSurf + BitVec.ofNat 64 kvNewPreBytes)
      (dstSurf := dstSurf + BitVec.ofNat 64 kvPersistBytes) (retPc := retPc)
      (p0RowOff := p0RowOff) (copyBytes := copyBytes) (persistPlaneBytes := persistPlaneBytes)
      (prefillNewPlaneBytes := prefillNewPlaneBytes) (kvPersistBytes := kvPersistBytes)
      (kvNewPreBytes := kvNewPreBytes) (numKVHeads := numKVHeads)
      (by omega) hHeadsLt hMod8 hLe hP0Fit hHeadsLe (by have : remS' * kvPersistBytes ≤ (remS' + 1) * kvPersistBytes := Nat.mul_le_mul_right _ (by omega); omega)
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
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx19])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 29#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx29])
      (h2_mem ▸ hNP1)
      (fun si hsi h hh => by rw [h2_mem]; have := hShS si h 0; simp only [Nat.add_zero] at this; rw [this]; exact hf1.canRead (hcr (si + 1) (Nat.succ_lt_succ hsi) h hh))
      (fun si hsi h hh => by rw [h2_mem]; have := hShD si h 0; simp only [Nat.add_zero] at this; rw [this]; exact hf1.canWrite (hcw (si + 1) (Nat.succ_lt_succ hsi) h hh)) ?_
    intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
    refine hcont s' hrun' hpc' (hf1.trans (h2_mem ▸ hf')) ?_ ?_
      (hos'.trans (by rw [hs2]; exact hos1)) (hdev'.trans (by rw [hs2]; exact hdev1)) ?_
    · intro si hsi h hh b hb
      cases si with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add]
        have hlt0 : p0RowOff + h * persistPlaneBytes + b < kvPersistBytes := by
          have h1 : (h + 1) * persistPlaneBytes ≤ numKVHeads * persistPlaneBytes := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        rw [hout' _ fun si' hsi' h' hh' b' hb' => by
          rw [hShD]
          have hlt2 : (si' + 1) * kvPersistBytes + p0RowOff + h' * persistPlaneBytes + b' < (remS' + 1) * kvPersistBytes := by
            have h1 : (h' + 1) * persistPlaneBytes ≤ numKVHeads * persistPlaneBytes := Nat.mul_le_mul_right _ (by omega)
            have h2 : (si' + 1 + 1) * kvPersistBytes ≤ (remS' + 1) * kvPersistBytes := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; rw [Nat.add_mul, Nat.one_mul] at h2; omega
          have hge : kvPersistBytes ≤ (si' + 1) * kvPersistBytes := Nat.le_mul_of_pos_left _ (by omega)
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega), h2_mem]
        have ha : dstSurf + BitVec.ofNat 64 (p0RowOff + h * persistPlaneBytes + b) =
            dstSurf + BitVec.ofNat 64 p0RowOff + BitVec.ofNat 64 (h * persistPlaneBytes + b) := by
          rw [bv64_add_ofNat_eq]; congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
        rw [ha]; exact hvals1 h hh b hb
      | succ si' =>
        have hsi' : si' < remS' := by omega
        rw [← hShD, ← hShS, hvals' si' hsi' h hh b hb, h2_mem, hShS]
        exact hout1 _ fun h1 hh1 i hi => by
          rw [bv64_add_ofNat_eq]
          have hA : p0RowOff + (h1 * persistPlaneBytes + i) = 0 * kvPersistBytes + p0RowOff + h1 * persistPlaneBytes + i := by omega
          rw [hA]; exact (hDisj 0 (Nat.zero_lt_succ _) h1 hh1 i hi (si' + 1) hsi h hh b hb).symm
    · intro a ha
      rw [hout' a fun si hsi h hh b hb => by rw [hShD]; exact ha (si + 1) (Nat.succ_lt_succ hsi) h hh b hb, h2_mem]
      exact hout1 a fun h hh b hb => by
        rw [bv64_add_ofNat_eq]
        have hA : p0RowOff + (h * persistPlaneBytes + b) = 0 * kvPersistBytes + p0RowOff + h * persistPlaneBytes + b := by omega
        rw [hA]; exact ha 0 (Nat.zero_lt_succ _) h hh b hb
    · intro r hr1 hr2
      rw [hreg' r hr1 hr2, hs2]
      have hne := reg_ne_of_range hr1 hr2
      simp only [setPC_readReg64, readReg64_writeReg64_gpr,
        beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 3 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 8 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 7 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 9 (Or.inl (by omega)) (by omega)), Bool.false_eq_true, ↓reduceIte]
      exact h1_reg r (hne 0 (Or.inl (by omega)) (by omega)) (hne 1 (Or.inl (by omega)) (by omega))
        (hne 2 (Or.inl (by omega)) (by omega)) (hne 9 (Or.inl (by omega)) (by omega))
        (hne 10 (Or.inl (by omega)) (by omega)) (hne 11 (Or.inl (by omega)) (by omega))
        (hne 12 (Or.inl (by omega)) (by omega)) (hne 30 (Or.inr (by omega)) (by omega))

private theorem write_kv_pre_after_min_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {sM : VaneState} {tr : List VaneEffect}
    {cfgPtr kvSlotBase kvNewScratch retPc : BitVec 64}
    {layerStart layerCount p0 rows kvRowBytes persistPlaneBytes prefillNewPlaneBytes kvPersistBytes kvNewPreBytes numKVHeads : Nat}
    (hHeadsLt : numKVHeads < 2 ^ 64)
    (hSurfsLt : 2 * layerCount < 2 ^ 64)
    (hMod8 : kvRowBytes % 8 = 0)
    (hPersPlaneLt : persistPlaneBytes < 2 ^ 64)
    (hFit : p0 * kvRowBytes + rows * kvRowBytes ≤ persistPlaneBytes)
    (hHeadsLe : numKVHeads * persistPlaneBytes ≤ kvPersistBytes)
    (hMulDst : (2 * layerStart + 2 * layerCount) * kvPersistBytes < 2 ^ 64)
    (hDisj :
      ∀ s1 < 2 * layerCount, ∀ h1 < numKVHeads, ∀ i < rows * kvRowBytes,
      ∀ s2 < 2 * layerCount, ∀ h2 < numKVHeads, ∀ j < rows * kvRowBytes,
        kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * kvPersistBytes) +
          BitVec.ofNat 64 (s1 * kvPersistBytes + p0 * kvRowBytes + h1 * persistPlaneBytes + i) ≠
        kvNewScratch + BitVec.ofNat 64 (s2 * kvNewPreBytes + h2 * prefillNewPlaneBytes + j))
    (hMrun : sM.cpu.status = .Running)
    (hMpc : sM.cpu.pc = pcAt 980)
    (hMcode : LlmCodeLoaded sM.cpu.mem)
    (hMx0 : sM.cpu.readReg64 .x0 = BitVec.ofNat 64 layerStart)
    (hMx1 : sM.cpu.readReg64 .x1 = BitVec.ofNat 64 layerCount)
    (hMx2 : sM.cpu.readReg64 .x2 = BitVec.ofNat 64 p0)
    (hMx5 : sM.cpu.readReg64 .x5 = BitVec.ofNat 64 rows)
    (hMx19 : sM.cpu.readReg64 (.gpr 19#5) = cfgPtr)
    (hMx26 : sM.cpu.readReg64 (.gpr 26#5) = kvSlotBase)
    (hMx29 : sM.cpu.readReg64 (.gpr 29#5) = retPc)
    (hRow : FrozenRead64 sM.cpu.mem (cfgPtr + 0x158#64) (BitVec.ofNat 64 kvRowBytes))
    (hPersPlane : FrozenRead64 sM.cpu.mem (cfgPtr + 0x1e0#64) (BitVec.ofNat 64 persistPlaneBytes))
    (hNewPlane : FrozenRead64 sM.cpu.mem (cfgPtr + 0x1f0#64) (BitVec.ofNat 64 prefillNewPlaneBytes))
    (hKvNew : FrozenRead64 sM.cpu.mem (cfgPtr + 0x110#64) kvNewScratch)
    (hKvPers : FrozenRead64 sM.cpu.mem (cfgPtr + 0x138#64) (BitVec.ofNat 64 kvPersistBytes))
    (hKvNewPre : FrozenRead64 sM.cpu.mem (cfgPtr + 0x150#64) (BitVec.ofNat 64 kvNewPreBytes))
    (hNumH : FrozenRead64 sM.cpu.mem (cfgPtr + 0xb8#64) (BitVec.ofNat 64 numKVHeads))
    (hcr : ∀ si < 2 * layerCount, ∀ h < numKVHeads,
      sM.cpu.mem.canRead (kvNewScratch + BitVec.ofNat 64 (si * kvNewPreBytes + h * prefillNewPlaneBytes)) (rows * kvRowBytes) = true)
    (hcw : ∀ si < 2 * layerCount, ∀ h < numKVHeads,
      sM.cpu.mem.canWrite (kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * kvPersistBytes) +
        BitVec.ofNat 64 (si * kvPersistBytes + p0 * kvRowBytes + h * persistPlaneBytes)) (rows * kvRowBytes) = true)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = retPc →
      MemFramePreserved sM.cpu.mem s'.cpu.mem →
      (∀ si < 2 * layerCount, ∀ h < numKVHeads, ∀ b < rows * kvRowBytes,
        s'.cpu.mem.read8 (kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * kvPersistBytes) +
          BitVec.ofNat 64 (si * kvPersistBytes + p0 * kvRowBytes + h * persistPlaneBytes + b)) =
        sM.cpu.mem.read8 (kvNewScratch + BitVec.ofNat 64 (si * kvNewPreBytes + h * prefillNewPlaneBytes + b))) →
      (∀ a, (∀ si < 2 * layerCount, ∀ h < numKVHeads, ∀ b < rows * kvRowBytes,
        a ≠ kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * kvPersistBytes) +
          BitVec.ofNat 64 (si * kvPersistBytes + p0 * kvRowBytes + h * persistPlaneBytes + b)) →
        s'.cpu.mem.read8 a = sM.cpu.mem.read8 a) →
      s'.cpu.os = sM.cpu.os →
      s'.dev = sM.dev →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
        s'.cpu.readReg64 (.gpr r) = sM.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done sM tr := by
  let copyBytes := rows * kvRowBytes
  let dstSurf := kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * kvPersistBytes)
  have hDstMul : (2 * layerStart) * kvPersistBytes < 2 ^ 64 := by rw [Nat.add_mul] at hMulDst; omega
  have hRemMul : (2 * layerCount) * kvPersistBytes < 2 ^ 64 := by rw [Nat.add_mul] at hMulDst; omega
  refine ls_ldr64 980 .x4 (.gpr 19#5) 0x158#64 (cfgPtr + 0x158#64) (BitVec.ofNat 64 kvRowBytes)
    hMrun hMpc hMcode (by simp [hMx19]) hRow.1 hRow.2.1 ?_
  refine ls_mul 981 .x13 .x5 .x4 (BitVec.ofNat 64 copyBytes) (by simp [hMrun]) rfl hMcode
    (by simp [readReg64_writeReg64_gpr, hMx5, copyBytes]; exact bv64_mul_ofNat (by omega)) ?_
  refine ls_mul 982 .x5 .x2 .x4 (BitVec.ofNat 64 (p0 * kvRowBytes)) (by simp [hMrun]) rfl hMcode
    (by simp [readReg64_writeReg64_gpr, hMx2]; exact bv64_mul_ofNat (by omega)) ?_
  refine ls_addRegLsl 983 .x3 .x1 .x1 0 (BitVec.ofNat 64 (2 * layerCount)) (by simp [hMrun]) rfl hMcode
    (by simp [readReg64_writeReg64_gpr, hMx1, bv64_add_self_ofNat]) ?_
  refine ls_ldr64 984 .x6 (.gpr 19#5) 0x1e0#64 (cfgPtr + 0x1e0#64) (BitVec.ofNat 64 persistPlaneBytes)
    (by simp [hMrun]) rfl hMcode (by simp [readReg64_writeReg64_gpr, hMx19]) hPersPlane.1 hPersPlane.2.1 ?_
  refine ls_ldr64 985 .x14 (.gpr 19#5) 0x1f0#64 (cfgPtr + 0x1f0#64) (BitVec.ofNat 64 prefillNewPlaneBytes)
    (by simp [hMrun]) rfl hMcode (by simp [readReg64_writeReg64_gpr, hMx19]) hNewPlane.1 hNewPlane.2.1 ?_
  refine ls_ldr64 986 .x7 (.gpr 19#5) 0x110#64 (cfgPtr + 0x110#64) kvNewScratch
    (by simp [hMrun]) rfl hMcode (by simp [readReg64_writeReg64_gpr, hMx19]) hKvNew.1 hKvNew.2.1 ?_
  refine ls_addRegLsl 987 .x8 .x0 .x0 0 (BitVec.ofNat 64 (2 * layerStart)) (by simp [hMrun]) rfl hMcode
    (by simp [readReg64_writeReg64_gpr, hMx0, bv64_add_self_ofNat]) ?_
  refine ls_ldr64 988 .x4 (.gpr 19#5) 0x138#64 (cfgPtr + 0x138#64) (BitVec.ofNat 64 kvPersistBytes)
    (by simp [hMrun]) rfl hMcode (by simp [readReg64_writeReg64_gpr, hMx19]) hKvPers.1 hKvPers.2.1 ?_
  refine ls_mul 989 .x8 .x8 .x4 (BitVec.ofNat 64 ((2 * layerStart) * kvPersistBytes)) (by simp [hMrun]) rfl hMcode
    (by simp [readReg64_writeReg64_gpr]; exact bv64_mul_ofNat hDstMul) ?_
  refine ls_addRegLsl 990 .x8 .x8 (.gpr 26#5) 0 dstSurf (by simp [hMrun]) rfl hMcode
    (by simp [readReg64_writeReg64_gpr, hMx26, dstSurf, BitVec.add_comm]) ?_
  refine ls_ldr64 991 .x15 (.gpr 19#5) 0xb8#64 (cfgPtr + 0xb8#64) (BitVec.ofNat 64 numKVHeads)
    (by simp [hMrun]) rfl hMcode (by simp [readReg64_writeReg64_gpr, hMx19]) hNumH.1 hNumH.2.1 ?_
  apply srv_with_state; intro s2 hs2
  have h2_mem : s2.cpu.mem = sM.cpu.mem := by rw [hs2]; rfl
  refine write_kv_pre_surf_spec (2 * layerCount) (s := s2) (cfgPtr := cfgPtr) (srcSurf := kvNewScratch)
    (dstSurf := dstSurf) (retPc := retPc) (p0RowOff := p0 * kvRowBytes) (copyBytes := copyBytes)
    (persistPlaneBytes := persistPlaneBytes) (prefillNewPlaneBytes := prefillNewPlaneBytes)
    (kvPersistBytes := kvPersistBytes) (kvNewPreBytes := kvNewPreBytes) (numKVHeads := numKVHeads)
    hSurfsLt hHeadsLt (by dsimp only [copyBytes]; rw [Nat.mul_mod, hMod8]; simp) (by dsimp only [copyBytes]; omega)
    hFit hHeadsLe hRemMul hDisj
    (by rw [hs2]; simp [hMrun]) (by rw [hs2]; rfl) (h2_mem ▸ hMcode)
    (by rw [hs2]; simp [readReg64_writeReg64_gpr]) (by rw [hs2]; simp [readReg64_writeReg64_gpr])
    (by rw [hs2]; simp [readReg64_writeReg64_gpr]) (by rw [hs2]; simp [readReg64_writeReg64_gpr])
    (by rw [hs2]; simp [readReg64_writeReg64_gpr]) (by rw [hs2]; simp [readReg64_writeReg64_gpr])
    (by rw [hs2]; simp [readReg64_writeReg64_gpr]) (by rw [hs2]; simp [readReg64_writeReg64_gpr])
    (by rw [hs2]; simp [readReg64_writeReg64_gpr]) (by rw [hs2]; simp [readReg64_writeReg64_gpr, hMx19])
    (by rw [hs2]; simp [readReg64_writeReg64_gpr, hMx29]) (h2_mem ▸ hKvNewPre)
    (by rw [h2_mem]; exact hcr) (by rw [h2_mem]; exact hcw) ?_
  intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
  refine hcont s' hrun' hpc' (h2_mem ▸ hf')
    (fun si hsi h hh b hb => by rw [hvals' si hsi h hh b hb, h2_mem])
    (fun a ha => by rw [hout' a ha, h2_mem])
    (hos'.trans (by rw [hs2]; rfl)) (hdev'.trans (by rw [hs2])) ?_
  intro r hr1 hr2
  rw [hreg' r hr1 hr2, hs2]
  have hne := reg_ne_of_range hr1 hr2
  simp [readReg64_writeReg64_gpr,
    beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
    beq_false_of_ne (hne 15 (Or.inl (by omega)) (by omega)),
    beq_false_of_ne (hne 8 (Or.inl (by omega)) (by omega)),
    beq_false_of_ne (hne 4 (Or.inl (by omega)) (by omega)),
    beq_false_of_ne (hne 7 (Or.inl (by omega)) (by omega)),
    beq_false_of_ne (hne 14 (Or.inl (by omega)) (by omega)),
    beq_false_of_ne (hne 6 (Or.inl (by omega)) (by omega)),
    beq_false_of_ne (hne 3 (Or.inl (by omega)) (by omega)),
    beq_false_of_ne (hne 5 (Or.inl (by omega)) (by omega)),
    beq_false_of_ne (hne 13 (Or.inl (by omega)) (by omega))]

/-- Exact specification of `fn_write_kv_prefill` (`pcAt 970`):
    - When `p0 ≥ ctxLen - 1`, performs an explicit no-op.
    - When `p0 < ctxLen - 1`, copies `rows = min prefillLen ((ctxLen - 1) - p0)` rows
      (`rows * kvRowBytes` bytes, skipping any row `≥ ctxLen - 1`) for every surface & head. -/
theorem fn_write_kv_prefill_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    {cfgPtr kvSlotBase kvNewScratch retPc : BitVec 64}
    {layerStart layerCount p0 ctxLen prefillLen kvRowBytes persistPlaneBytes prefillNewPlaneBytes kvPersistBytes kvNewPreBytes numKVHeads : Nat}
    (hCtxPos : 1 ≤ ctxLen)
    (hCtxLt : ctxLen < 2 ^ 64)
    (hPreLt : prefillLen < 2 ^ 64)
    (hP0Lt : p0 < 2 ^ 64)
    (hHeadsLt : numKVHeads < 2 ^ 64)
    (hSurfsLt : 2 * layerCount < 2 ^ 64)
    (hMod8 : kvRowBytes % 8 = 0)
    (hPersPlaneLt : persistPlaneBytes < 2 ^ 64)
    (hP0Fit : p0 < ctxLen - 1 →
      p0 * kvRowBytes + min prefillLen ((ctxLen - 1) - p0) * kvRowBytes ≤ persistPlaneBytes)
    (hHeadsLe : numKVHeads * persistPlaneBytes ≤ kvPersistBytes)
    (hMulDst : (2 * layerStart + 2 * layerCount) * kvPersistBytes < 2 ^ 64)
    (hDisj : p0 < ctxLen - 1 →
      let copyBytes := min prefillLen ((ctxLen - 1) - p0) * kvRowBytes
      ∀ s1 < 2 * layerCount, ∀ h1 < numKVHeads, ∀ i < copyBytes,
      ∀ s2 < 2 * layerCount, ∀ h2 < numKVHeads, ∀ j < copyBytes,
        kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * kvPersistBytes) +
          BitVec.ofNat 64 (s1 * kvPersistBytes + p0 * kvRowBytes + h1 * persistPlaneBytes + i) ≠
        kvNewScratch + BitVec.ofNat 64 (s2 * kvNewPreBytes + h2 * prefillNewPlaneBytes + j))
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 970)
    (hcode : LlmCodeLoaded s.cpu.mem)
    (hx0 : s.cpu.readReg64 .x0 = BitVec.ofNat 64 layerStart)
    (hx1 : s.cpu.readReg64 .x1 = BitVec.ofNat 64 layerCount)
    (hx2 : s.cpu.readReg64 .x2 = BitVec.ofNat 64 p0)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = cfgPtr)
    (hx26 : s.cpu.readReg64 (.gpr 26#5) = kvSlotBase)
    (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hCtx : FrozenRead64 s.cpu.mem (cfgPtr + 0x90#64) (BitVec.ofNat 64 ctxLen))
    (hPre : FrozenRead64 s.cpu.mem (cfgPtr + 0x98#64) (BitVec.ofNat 64 prefillLen))
    (hRow : FrozenRead64 s.cpu.mem (cfgPtr + 0x158#64) (BitVec.ofNat 64 kvRowBytes))
    (hPersPlane : FrozenRead64 s.cpu.mem (cfgPtr + 0x1e0#64) (BitVec.ofNat 64 persistPlaneBytes))
    (hNewPlane : FrozenRead64 s.cpu.mem (cfgPtr + 0x1f0#64) (BitVec.ofNat 64 prefillNewPlaneBytes))
    (hKvNew : FrozenRead64 s.cpu.mem (cfgPtr + 0x110#64) kvNewScratch)
    (hKvPers : FrozenRead64 s.cpu.mem (cfgPtr + 0x138#64) (BitVec.ofNat 64 kvPersistBytes))
    (hKvNewPre : FrozenRead64 s.cpu.mem (cfgPtr + 0x150#64) (BitVec.ofNat 64 kvNewPreBytes))
    (hNumH : FrozenRead64 s.cpu.mem (cfgPtr + 0xb8#64) (BitVec.ofNat 64 numKVHeads))
    (hcr : p0 < ctxLen - 1 →
      let copyBytes := min prefillLen ((ctxLen - 1) - p0) * kvRowBytes
      ∀ si < 2 * layerCount, ∀ h < numKVHeads,
        s.cpu.mem.canRead (kvNewScratch + BitVec.ofNat 64 (si * kvNewPreBytes + h * prefillNewPlaneBytes)) copyBytes = true)
    (hcw : p0 < ctxLen - 1 →
      let copyBytes := min prefillLen ((ctxLen - 1) - p0) * kvRowBytes
      ∀ si < 2 * layerCount, ∀ h < numKVHeads,
        s.cpu.mem.canWrite (kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * kvPersistBytes) +
          BitVec.ofNat 64 (si * kvPersistBytes + p0 * kvRowBytes + h * persistPlaneBytes)) copyBytes = true)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = retPc →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      (if p0 < ctxLen - 1 then
        let copyBytes := min prefillLen ((ctxLen - 1) - p0) * kvRowBytes
        (∀ si < 2 * layerCount, ∀ h < numKVHeads, ∀ b < copyBytes,
          s'.cpu.mem.read8 (kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * kvPersistBytes) +
            BitVec.ofNat 64 (si * kvPersistBytes + p0 * kvRowBytes + h * persistPlaneBytes + b)) =
          s.cpu.mem.read8 (kvNewScratch + BitVec.ofNat 64 (si * kvNewPreBytes + h * prefillNewPlaneBytes + b))) ∧
        (∀ a, (∀ si < 2 * layerCount, ∀ h < numKVHeads, ∀ b < copyBytes,
          a ≠ kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * kvPersistBytes) +
            BitVec.ofNat 64 (si * kvPersistBytes + p0 * kvRowBytes + h * persistPlaneBytes + b)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a)
       else s'.cpu.mem = s.cpu.mem) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  refine ls_movReg 970 (.gpr 29#5) (.gpr 30#5) retPc hrun hpc hcode hlr ?_
  refine ls_ldr64 971 .x3 (.gpr 19#5) 0x90#64 (cfgPtr + 0x90#64) (BitVec.ofNat 64 ctxLen)
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hCtx.1 hCtx.2.1 ?_
  refine ls_subImm 972 .x3 .x3 1#12 false (BitVec.ofNat 64 (ctxLen - 1)) (by simp [hrun]) rfl hcode
    (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          show (3#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
        rw [bv64_sub_ofNat hCtxPos hCtxLt]) ?_
  refine ls_cmpReg 973 .x2 .x3 (by simp [hrun]) rfl hcode ?_
  by_cases hP0Ge : ctxLen - 1 ≤ p0
  · have hNotLt : ¬ (p0 < ctxLen - 1) := by omega
    have hCondT : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 p0) (~~~(BitVec.ofNat 64 (ctxLen - 1))) true).2 = true := by
      rw [condHolds_hs_after_cmp64, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hP0Lt, Nat.mod_eq_of_lt (by omega)]; exact hP0Ge
    refine ls_bCond_true 974 1010 .CS 0x90#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
            show (2#5 == 31#5) = false by decide, show (2#5 == 3#5) = false by decide,
            show (2#5 == 29#5) = false by decide, show (3#5 == 31#5) = false by decide,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx2]; exact hCondT) ?_
    refine ls_movReg 1010 (.gpr 30#5) (.gpr 29#5) retPc (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr]) ?_
    refine ls_ret 1011 retPc (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr]) ?_
    refine hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _) (by simp [hNotLt]) rfl rfl ?_
    intro r hr1 hr2
    have hne := reg_ne_of_range hr1 hr2
    simp [readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 29 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 3 (Or.inl (by omega)) (by omega))]
  · have hP0In : p0 < ctxLen - 1 := by omega
    have hCondF : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 p0) (~~~(BitVec.ofNat 64 (ctxLen - 1))) true).2 = false := by
      rw [condHolds_hs_after_cmp64, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hP0Lt, Nat.mod_eq_of_lt (by omega)]; omega
    refine ls_bCond_false 974 .CS 0x90#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
            show (2#5 == 31#5) = false by decide, show (2#5 == 3#5) = false by decide,
            show (2#5 == 29#5) = false by decide, show (3#5 == 31#5) = false by decide,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx2]; exact hCondF) ?_
    refine ls_subReg 975 .x4 .x3 .x2 (BitVec.ofNat 64 ((ctxLen - 1) - p0)) (by simp [hrun]) rfl hcode
      (by simp only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr,
            show (3#5 == 31#5) = false by decide, show (2#5 == 31#5) = false by decide,
            show (2#5 == 3#5) = false by decide, show (2#5 == 29#5) = false by decide,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx2]
          rw [bv64_sub_ofNat (by omega) (by omega)]) ?_
    refine ls_ldr64 976 .x5 (.gpr 19#5) 0x98#64 (cfgPtr + 0x98#64) (BitVec.ofNat 64 prefillLen)
      (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hPre.1 hPre.2.1 ?_
    refine ls_cmpReg 977 .x5 .x4 (by simp [hrun]) rfl hcode ?_
    let rows := min prefillLen ((ctxLen - 1) - p0)
    have hAfterMin : ∀ sM : VaneState,
        sM.cpu.status = .Running → sM.cpu.pc = pcAt 980 → sM.cpu.mem = s.cpu.mem →
        sM.cpu.os = s.cpu.os → sM.dev = s.dev →
        sM.cpu.readReg64 .x0 = BitVec.ofNat 64 layerStart →
        sM.cpu.readReg64 .x1 = BitVec.ofNat 64 layerCount →
        sM.cpu.readReg64 .x2 = BitVec.ofNat 64 p0 →
        sM.cpu.readReg64 .x5 = BitVec.ofNat 64 rows →
        sM.cpu.readReg64 (.gpr 19#5) = cfgPtr →
        sM.cpu.readReg64 (.gpr 26#5) = kvSlotBase →
        sM.cpu.readReg64 (.gpr 29#5) = retPc →
        (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
          sM.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done sM tr := by
      intro sM hMrun hMpc hMmem hMos hMdev hMx0 hMx1 hMx2 hMx5 hMx19 hMx26 hMx29 hMreg
      refine write_kv_pre_after_min_spec (sM := sM) (cfgPtr := cfgPtr) (kvSlotBase := kvSlotBase)
        (kvNewScratch := kvNewScratch) (retPc := retPc) (layerStart := layerStart) (layerCount := layerCount)
        (p0 := p0) (rows := rows) (kvRowBytes := kvRowBytes) (persistPlaneBytes := persistPlaneBytes)
        (prefillNewPlaneBytes := prefillNewPlaneBytes) (kvPersistBytes := kvPersistBytes)
        (kvNewPreBytes := kvNewPreBytes) (numKVHeads := numKVHeads)
        hHeadsLt hSurfsLt hMod8 hPersPlaneLt (hP0Fit hP0In) hHeadsLe hMulDst (hDisj hP0In)
        hMrun hMpc (hMmem ▸ hcode) hMx0 hMx1 hMx2 hMx5 hMx19 hMx26 hMx29
        (hMmem ▸ hRow) (hMmem ▸ hPersPlane) (hMmem ▸ hNewPlane) (hMmem ▸ hKvNew)
        (hMmem ▸ hKvPers) (hMmem ▸ hKvNewPre) (hMmem ▸ hNumH)
        (by rw [hMmem]; exact hcr hP0In) (by rw [hMmem]; exact hcw hP0In) ?_
      intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
      refine hcont s' hrun' hpc' (hMmem ▸ hf')
        (by simp only [hP0In, ↓reduceIte]
            exact ⟨fun si hsi h hh b hb => by rw [hvals' si hsi h hh b hb, hMmem],
                   fun a ha => by rw [hout' a ha, hMmem]⟩)
        (hos'.trans hMos) (hdev'.trans hMdev)
        (fun r hr1 hr2 => (hreg' r hr1 hr2).trans (hMreg r hr1 hr2))
    by_cases hLs : prefillLen ≤ (ctxLen - 1) - p0
    · have hRowsEq : rows = prefillLen := Nat.min_eq_left hLs
      have hCondT : ConditionHolds .LS (AddWithCarry64 (BitVec.ofNat 64 prefillLen)
          (~~~(BitVec.ofNat 64 ((ctxLen - 1) - p0))) true).2 = true := by
        rw [condHolds_ls_after_cmp64, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hPreLt, Nat.mod_eq_of_lt (by omega)]; exact hLs
      refine ls_bCond_true 978 980 .LS 0x8#64 (by simp [hrun]) rfl hcode
        (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64,
              readReg64_writeReg64_gpr,
              show (5#5 == 31#5) = false by decide, show (4#5 == 31#5) = false by decide,
              show (4#5 == 5#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; exact hCondT) ?_
      refine hAfterMin _ (by simp [hrun]) rfl rfl rfl rfl
        (by simp [readReg64_writeReg64_gpr, hx0]) (by simp [readReg64_writeReg64_gpr, hx1])
        (by simp [readReg64_writeReg64_gpr, hx2]) (by simp [readReg64_writeReg64_gpr, hRowsEq])
        (by simp [readReg64_writeReg64_gpr, hx19]) (by simp [readReg64_writeReg64_gpr, hx26])
        (by simp [readReg64_writeReg64_gpr]) ?_
      intro r hr1 hr2; have hne := reg_ne_of_range hr1 hr2
      simp [readReg64_writeReg64_gpr,
        beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 29 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 5 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 4 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 3 (Or.inl (by omega)) (by omega))]
    · have hRowsEq : rows = (ctxLen - 1) - p0 := Nat.min_eq_right (by omega)
      have hCondF : ConditionHolds .LS (AddWithCarry64 (BitVec.ofNat 64 prefillLen)
          (~~~(BitVec.ofNat 64 ((ctxLen - 1) - p0))) true).2 = false := by
        rw [condHolds_ls_after_cmp64, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hPreLt, Nat.mod_eq_of_lt (by omega)]; exact hLs
      refine ls_bCond_false 978 .LS 0x8#64 (by simp [hrun]) rfl hcode
        (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64,
              readReg64_writeReg64_gpr,
              show (5#5 == 31#5) = false by decide, show (4#5 == 31#5) = false by decide,
              show (4#5 == 5#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]; exact hCondF) ?_
      refine ls_movReg 979 .x5 .x4 (BitVec.ofNat 64 rows) (by simp [hrun]) rfl hcode
        (by simp [readReg64_writeReg64_gpr, hRowsEq]) ?_
      refine hAfterMin _ (by simp [hrun]) rfl rfl rfl rfl
        (by simp [readReg64_writeReg64_gpr, hx0]) (by simp [readReg64_writeReg64_gpr, hx1])
        (by simp [readReg64_writeReg64_gpr, hx2]) (by simp [readReg64_writeReg64_gpr])
        (by simp [readReg64_writeReg64_gpr, hx19]) (by simp [readReg64_writeReg64_gpr, hx26])
        (by simp [readReg64_writeReg64_gpr]) ?_
      intro r hr1 hr2; have hne := reg_ne_of_range hr1 hr2
      simp [readReg64_writeReg64_gpr,
        beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 29 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 5 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 4 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 3 (Or.inl (by omega)) (by omega))]


end Vane.Proofs.Elf.LlmHostOps
