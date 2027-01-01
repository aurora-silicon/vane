module

import all Vane.Proofs.Elf.Llm.StepRules
public import Vane.Proofs.Elf.Llm.Host.OpsKv.Decode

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
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.Core.BlockStepper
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
        (∀ r : BitVec 5, regNotIn r [0#5, 1#5, 2#5, 9#5, 10#5, 11#5, 12#5, 30#5] = true →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction remH with
  | zero =>
    intro s tr _ _ _ _ _ _ _ _ _ _ hrun hpc hcode _ hx10 _ _ _ _ _ _ hcont
    refine ls_cbz_true 996 1005 .x10 0x24#64 hrun hpc hcode hx10 ?_
    exact hcont _ hrun rfl (MemFramePreserved.refl _) (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun _ _ => rfl) rfl rfl (fun _ _ => rfl)
  | succ remH' ih =>
    intro s tr headSrc headDst copyBytes persistPlaneBytes prefillNewPlaneBytes hRemLt hMod8 hLe hMulLt hDisj
      hrun hpc hcode hx6 hx10 hx11 hx12 hx13 hx14 hcr hcw hcont
    have h8q : 8 * (copyBytes / 8) = copyBytes := by omega
    have hCopyLt : copyBytes < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans hLe (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) hMulLt
    refine ls_cbz_false 996 .x10 0x24#64 hrun hpc hcode (hx10 ▸ bv64_ofNat_succ_ne_zero hRemLt) ?_
    refine ls_block_ro 997 3 hrun rfl hcode trivial ?_
    intro s0 hrun0 hpc0 hmem0 _ hos0 hdev0 hreg0 hpres0
    refine ls_bl 1000 533 0xfffffffffffff8b4#64 hrun0 hpc0 (hmem0 ▸ hcode) ?_
    refine fn_memcpy8_spec (copyBytes / 8) (dst := headDst) (src := headSrc) (retPc := pcAt 1001)
      (by omega) (fun i hi j hj => by simpa [Nat.zero_mul, Nat.zero_add] using hDisj 0 (Nat.zero_lt_succ _) i (by omega) 0 (Nat.zero_lt_succ _) j (by omega))
      hrun0 rfl (hmem0 ▸ hcode)
      (by rw [setPC_readReg64, readReg64_writeReg64_gpr_ne _ (by decide)]; exact (hreg0 0#5).trans hx12)
      (by rw [setPC_readReg64, readReg64_writeReg64_gpr_ne _ (by decide)]; exact (hreg0 1#5).trans hx11)
      (by rw [setPC_readReg64, readReg64_writeReg64_gpr_ne _ (by decide), h8q]; exact (hreg0 2#5).trans hx13)
      (by rw [setPC_readReg64, readReg64_writeReg64_gpr_self _ (by decide)])
      (by rw [setPC_mem, writeReg64_mem, hmem0, h8q]; simpa using hcw 0 (Nat.zero_lt_succ _))
      (by rw [setPC_mem, writeReg64_mem, hmem0, h8q]; simpa using hcr 0 (Nat.zero_lt_succ _)) ?_
    intro s1 hrun1 hpc1 hf1 hcp1 hout1 hos1 hdev1 hreg1
    simp only [setPC_mem, writeReg64_mem, hmem0, h8q] at hf1 hcp1 hout1
    have hcode1 := hf1.codeLoaded hcode
    have h1_reg : ∀ r : BitVec 5, regNotIn r [0#5, 1#5, 2#5, 9#5, 30#5] = true →
        s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr => by
      rw [hreg1 r (reg_ne_of_notIn hr rfl) (reg_ne_of_notIn hr rfl) (reg_ne_of_notIn hr rfl) (reg_ne_of_notIn hr rfl),
          setPC_readReg64, readReg64_writeReg64_gpr_ne _ (reg_ne_of_notIn hr rfl),
          hpres0 r (blockDoesNotWrite_of_not_contains ((Bool.not_eq_true' _).mp hr) rfl)]
      rfl
    refine ls_block_ro 1001 3 hrun1 hpc1 hcode1 trivial ?_
    intro s1b hrun1b hpc1b hmem1b _ hos1b hdev1b hreg1b hpres1b
    refine ls_b 1004 996 0xffffffffffffffe0#64 hrun1b hpc1b (hmem1b ▸ hcode1) ?_
    refine ih (headSrc := headSrc + BitVec.ofNat 64 prefillNewPlaneBytes)
      (headDst := headDst + BitVec.ofNat 64 persistPlaneBytes)
      (copyBytes := copyBytes) (persistPlaneBytes := persistPlaneBytes) (prefillNewPlaneBytes := prefillNewPlaneBytes)
      (Nat.lt_of_succ_lt hRemLt) hMod8 hLe
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ _)) hMulLt)
      (fun h1 hh1 i hi h2 hh2 j hj => by
        rw [bv64_stride_shift, bv64_stride_shift]
        exact hDisj (h1 + 1) (Nat.succ_lt_succ hh1) i hi (h2 + 1) (Nat.succ_lt_succ hh2) j hj)
      hrun1b rfl (hmem1b ▸ hcode1)
      (by rw [setPC_readReg64, hpres1b 6#5 rfl, h1_reg 6#5 rfl, hx6])
      (by have h10 : s1b.cpu.readReg64 .x10 = s1.cpu.readReg64 .x10 - 1#64 := hreg1b 10#5
          rw [setPC_readReg64, h10, h1_reg 10#5 rfl, hx10]; exact bv64_sub_one_ofNat hRemLt)
      (by have h11 : s1b.cpu.readReg64 .x11 = s1.cpu.readReg64 .x11 + s1.cpu.readReg64 .x14 := hreg1b 11#5
          rw [setPC_readReg64, h11, h1_reg 11#5 rfl, h1_reg 14#5 rfl, hx11, hx14])
      (by have h12 : s1b.cpu.readReg64 .x12 = s1.cpu.readReg64 .x12 + s1.cpu.readReg64 .x6 := hreg1b 12#5
          rw [setPC_readReg64, h12, h1_reg 12#5 rfl, h1_reg 6#5 rfl, hx12, hx6])
      (by rw [setPC_readReg64, hpres1b 13#5 rfl, h1_reg 13#5 rfl, hx13])
      (by rw [setPC_readReg64, hpres1b 14#5 rfl, h1_reg 14#5 rfl, hx14])
      (fun h hh => by
        rw [setPC_mem, hmem1b]; have := bv64_stride_shift headSrc prefillNewPlaneBytes h 0; simp only [Nat.add_zero] at this
        rw [this]; exact hf1.canRead (hcr (h + 1) (Nat.succ_lt_succ hh)))
      (fun h hh => by
        rw [setPC_mem, hmem1b]; have := bv64_stride_shift headDst persistPlaneBytes h 0; simp only [Nat.add_zero] at this
        rw [this]; exact hf1.canWrite (hcw (h + 1) (Nat.succ_lt_succ hh))) ?_
    intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
    simp only [setPC_mem, hmem1b] at hf' hvals' hout'
    refine hcont s' hrun' hpc' (hf1.trans hf') ?_ ?_
      (hos'.trans (hos1b.trans (hos1.trans hos0))) (hdev'.trans (hdev1b.trans (hdev1.trans hdev0))) ?_
    · intro h hh b hb
      cases h with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add]
        rw [hout' _ fun h' hh' b' hb' => by
          rw [bv64_stride_shift]
          exact bv64_add_ne_of_lt (Nat.lt_trans hb hCopyLt)
            (Nat.lt_trans (stride_cell_lt (Nat.succ_lt_succ hh') (Nat.lt_of_lt_of_le hb' hLe)) hMulLt)
            (stride_cell_ne_zero (Nat.lt_of_lt_of_le hb hLe))]
        exact hcp1 b hb
      | succ h' =>
        have hh' := Nat.lt_of_succ_lt_succ hh
        rw [← bv64_stride_shift, ← bv64_stride_shift, hvals' h' hh' b hb, bv64_stride_shift]
        exact hout1 _ fun j hj => by simpa [Nat.zero_mul, Nat.zero_add] using (hDisj 0 (Nat.zero_lt_succ _) j hj (h' + 1) hh b hb).symm
    · intro a ha
      rw [hout' a fun h hh b hb => by rw [bv64_stride_shift]; exact ha (h + 1) (Nat.succ_lt_succ hh) b hb]
      exact hout1 a fun b hb => by simpa [Nat.zero_mul, Nat.zero_add] using ha 0 (Nat.zero_lt_succ _) b hb
    · intro r hr
      rw [hreg' r hr, setPC_readReg64, hpres1b r (blockDoesNotWrite_of_not_contains ((Bool.not_eq_true' _).mp hr) rfl)]
      exact h1_reg r (regNotIn_sub hr rfl)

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
    refine ls_cbz_true 992 1010 .x3 0x48#64 hrun hpc hcode hx3 ?_
    refine ls_movReg 1010 (.gpr 30#5) (.gpr 29#5) retPc hrun rfl hcode hx29 ?_
    refine ls_ret 1011 retPc hrun rfl hcode
      (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_self_reg]) ?_
    refine hcont _ hrun rfl (MemFramePreserved.refl _) (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun _ _ => rfl) rfl rfl (fun r hr1 hr2 => by
        simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_callee (hlo := hr1) (hhi := hr2)])
  | succ remS' ih =>
    intro s tr cfgPtr srcSurf dstSurf retPc p0RowOff copyBytes persistPlaneBytes prefillNewPlaneBytes kvPersistBytes kvNewPreBytes numKVHeads
      hRemLt hHeadsLt hMod8 hLe hP0Fit hHeadsLe hMulLt hDisj hrun hpc hcode
      hx3 hx4 hx5 hx6 hx7 hx8 hx13 hx14 hx15 hx19 hx29 hKvNewPre hcr hcw hcont
    have hPersLe : kvPersistBytes ≤ (remS' + 1) * kvPersistBytes := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    refine ls_cbz_false 992 .x3 0x48#64 hrun hpc hcode (hx3 ▸ bv64_ofNat_succ_ne_zero hRemLt) ?_
    refine ls_block_ro 993 3 hrun rfl hcode trivial ?_
    intro s0 hrun0 hpc0 hmem0 _ hos0 hdev0 hreg0 hpres0
    refine write_kv_pre_head_spec numKVHeads (headSrc := srcSurf) (headDst := dstSurf + BitVec.ofNat 64 p0RowOff)
      (copyBytes := copyBytes) (persistPlaneBytes := persistPlaneBytes) (prefillNewPlaneBytes := prefillNewPlaneBytes)
      hHeadsLt hMod8 hLe (Nat.lt_of_le_of_lt (Nat.le_trans hHeadsLe hPersLe) hMulLt)
      (fun h1 hh1 i hi h2 hh2 j hj => by
        rw [bv64_add_ofNat_eq]
        simpa [Nat.zero_mul, Nat.zero_add, Nat.add_assoc] using
          hDisj 0 (Nat.zero_lt_succ _) h1 hh1 i hi 0 (Nat.zero_lt_succ _) h2 hh2 j hj)
      hrun0 hpc0 (hmem0 ▸ hcode)
      ((hpres0 6#5 rfl).trans hx6)
      ((hreg0 10#5).trans hx15) ((hreg0 11#5).trans hx7)
      (by have h12 : s0.cpu.readReg64 .x12 = s.cpu.readReg64 .x8 + s.cpu.readReg64 .x5 := hreg0 12#5
          rw [h12, hx8, hx5])
      ((hpres0 13#5 rfl).trans hx13) ((hpres0 14#5 rfl).trans hx14)
      (fun h hh => by simpa [hmem0, Nat.zero_mul, Nat.zero_add] using hcr 0 (Nat.zero_lt_succ _) h hh)
      (fun h hh => by rw [hmem0, bv64_add_ofNat_eq]; simpa [Nat.zero_mul, Nat.zero_add] using hcw 0 (Nat.zero_lt_succ _) h hh) ?_
    intro s1 hrun1 hpc1 hf1 hvals1 hout1 hos1 hdev1 hreg1
    rw [hmem0] at hf1 hvals1 hout1
    have hcode1 := hf1.codeLoaded hcode
    have hNP1 := hKvNewPre.of_frame hf1
    have h1_reg : ∀ r : BitVec 5, regNotIn r [0#5, 1#5, 2#5, 9#5, 10#5, 11#5, 12#5, 30#5] = true →
        s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr => by
      rw [hreg1 r hr, hpres0 r (blockDoesNotWrite_of_not_contains ((Bool.not_eq_true' _).mp hr) rfl)]
      rfl
    have h1_x19 : s1.cpu.readReg64 (.gpr 19#5) = cfgPtr := (h1_reg 19#5 rfl).trans hx19
    have hNP1' := hNP1; rw [← h1_x19] at hNP1'
    refine ls_block_ro 1005 4 hrun1 hpc1 hcode1 ⟨hNP1'.1, trivial⟩ ?_
    intro s1b hrun1b hpc1b hmem1b _ hos1b hdev1b hreg1b hpres1b
    refine ls_b 1009 992 0xffffffffffffffbc#64 hrun1b hpc1b (hmem1b ▸ hcode1) ?_
    refine ih (cfgPtr := cfgPtr) (srcSurf := srcSurf + BitVec.ofNat 64 kvNewPreBytes)
      (dstSurf := dstSurf + BitVec.ofNat 64 kvPersistBytes) (retPc := retPc)
      (p0RowOff := p0RowOff) (copyBytes := copyBytes) (persistPlaneBytes := persistPlaneBytes)
      (prefillNewPlaneBytes := prefillNewPlaneBytes) (kvPersistBytes := kvPersistBytes)
      (kvNewPreBytes := kvNewPreBytes) (numKVHeads := numKVHeads)
      (Nat.lt_of_succ_lt hRemLt) hHeadsLt hMod8 hLe hP0Fit hHeadsLe
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ _)) hMulLt)
      (fun s1' hs1' h1 hh1 i hi s2' hs2' h2 hh2 j hj => by
        rw [bv64_stride_shift4, bv64_stride_shift3]
        exact hDisj (s1' + 1) (Nat.succ_lt_succ hs1') h1 hh1 i hi (s2' + 1) (Nat.succ_lt_succ hs2') h2 hh2 j hj)
      hrun1b rfl (hmem1b ▸ hcode1)
      (by have h3 : s1b.cpu.readReg64 .x3 = s1.cpu.readReg64 .x3 - 1#64 := hreg1b 3#5
          rw [setPC_readReg64, h3, h1_reg 3#5 rfl, hx3]; exact bv64_sub_one_ofNat hRemLt)
      (by rw [setPC_readReg64, hpres1b 4#5 rfl, h1_reg 4#5 rfl, hx4])
      (by rw [setPC_readReg64, hpres1b 5#5 rfl, h1_reg 5#5 rfl, hx5])
      (by rw [setPC_readReg64, hpres1b 6#5 rfl, h1_reg 6#5 rfl, hx6])
      (by have h7 : s1b.cpu.readReg64 .x7 = s1.cpu.readReg64 .x7 + s1.cpu.mem.read64 (s1.cpu.readReg64 (.gpr 19#5) + 0x150#64) := hreg1b 7#5
          rw [setPC_readReg64, h7, h1_reg 7#5 rfl, hx7, hNP1'.2.1])
      (by have h8 : s1b.cpu.readReg64 .x8 = s1.cpu.readReg64 .x8 + s1.cpu.readReg64 .x4 := hreg1b 8#5
          rw [setPC_readReg64, h8, h1_reg 8#5 rfl, h1_reg 4#5 rfl, hx8, hx4])
      (by rw [setPC_readReg64, hpres1b 13#5 rfl, h1_reg 13#5 rfl, hx13])
      (by rw [setPC_readReg64, hpres1b 14#5 rfl, h1_reg 14#5 rfl, hx14])
      (by rw [setPC_readReg64, hpres1b 15#5 rfl, h1_reg 15#5 rfl, hx15])
      (by rw [setPC_readReg64, hpres1b 19#5 rfl, h1_x19])
      (by rw [setPC_readReg64, hpres1b 29#5 rfl, h1_reg 29#5 rfl, hx29])
      (hmem1b ▸ hNP1)
      (fun si hsi h hh => by rw [setPC_mem, hmem1b, bv64_stride_shift]; exact hf1.canRead (hcr (si + 1) (Nat.succ_lt_succ hsi) h hh))
      (fun si hsi h hh => by rw [setPC_mem, hmem1b, bv64_stride_shift3]; exact hf1.canWrite (hcw (si + 1) (Nat.succ_lt_succ hsi) h hh)) ?_
    intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
    simp only [setPC_mem, hmem1b] at hf' hvals' hout'
    refine hcont s' hrun' hpc' (hf1.trans hf') ?_ ?_
      (hos'.trans (hos1b.trans (hos1.trans hos0))) (hdev'.trans (hdev1b.trans (hdev1.trans hdev0))) ?_
    · intro si hsi h hh b hb
      cases si with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add]
        have hltCell : ∀ h' < numKVHeads, ∀ b' < copyBytes, p0RowOff + h' * persistPlaneBytes + b' < kvPersistBytes :=
          fun h' hh' b' hb' => by
            have h1 := stride_cell_lt hh' (show p0RowOff + b' < persistPlaneBytes by omega)
            omega
        have hlt0 := hltCell h hh b hb
        rw [hout' _ fun si' hsi' h' hh' b' hb' => by
          rw [bv64_stride_shift4]
          have hlt' := hltCell h' hh' b' hb'
          exact bv64_add_ne_of_lt (Nat.lt_of_lt_of_le hlt0 (Nat.le_trans hPersLe (Nat.le_of_lt hMulLt)))
            (by rw [show (si' + 1) * kvPersistBytes + p0RowOff + h' * persistPlaneBytes + b' =
                  (si' + 1) * kvPersistBytes + (p0RowOff + h' * persistPlaneBytes + b') by omega]
                exact Nat.lt_trans (stride_cell_lt (Nat.succ_lt_succ hsi') hlt') hMulLt)
            (by rw [show (si' + 1) * kvPersistBytes + p0RowOff + h' * persistPlaneBytes + b' =
                  (si' + 1) * kvPersistBytes + (p0RowOff + h' * persistPlaneBytes + b') by omega]
                exact stride_cell_ne_zero hlt0)]
        rw [show dstSurf + BitVec.ofNat 64 (p0RowOff + h * persistPlaneBytes + b) =
            dstSurf + BitVec.ofNat 64 p0RowOff + BitVec.ofNat 64 (h * persistPlaneBytes + b) by
          rw [bv64_add_ofNat_eq, Nat.add_assoc]]
        exact hvals1 h hh b hb
      | succ si' =>
        have hsi' := Nat.lt_of_succ_lt_succ hsi
        rw [← bv64_stride_shift4, ← bv64_stride_shift3, hvals' si' hsi' h hh b hb, bv64_stride_shift3]
        exact hout1 _ fun h1 hh1 i hi => by
          rw [bv64_add_ofNat_eq, show p0RowOff + (h1 * persistPlaneBytes + i) = 0 * kvPersistBytes + p0RowOff + h1 * persistPlaneBytes + i by omega]
          exact (hDisj 0 (Nat.zero_lt_succ _) h1 hh1 i hi (si' + 1) hsi h hh b hb).symm
    · intro a ha
      rw [hout' a fun si hsi h hh b hb => by rw [bv64_stride_shift4]; exact ha (si + 1) (Nat.succ_lt_succ hsi) h hh b hb]
      exact hout1 a fun h hh b hb => by
        rw [bv64_add_ofNat_eq, show p0RowOff + (h * persistPlaneBytes + b) = 0 * kvPersistBytes + p0RowOff + h * persistPlaneBytes + b by omega]
        exact ha 0 (Nat.zero_lt_succ _) h hh b hb
    · intro r hr1 hr2
      rw [hreg' r hr1 hr2, setPC_readReg64, hpres1b r (blockDoesNotWrite_of_callee hr1 hr2 rfl)]
      exact h1_reg r (regNotIn_of_callee hr1 hr2 rfl)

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
  have hCtxM1Lt : ctxLen - 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hCtxLt
  have hCtx' := hCtx; rw [← hx19] at hCtx'
  refine ls_block_ro 970 4 hrun hpc hcode ⟨hCtx'.1, trivial⟩ ?_
  intro s0 hrun0 hpc0 hmem0 hps0 hos0 hdev0 hreg0 hpres0
  have h0_x3 : s0.cpu.readReg64 .x3 = BitVec.ofNat 64 (ctxLen - 1) := by
    have h3 : s0.cpu.readReg64 .x3 = s.cpu.mem.read64 (s.cpu.readReg64 (.gpr 19#5) + 0x90#64) - 1#64 := hreg0 3#5
    rw [h3, hCtx'.2.1, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_sub_ofNat hCtxPos hCtxLt]
  have h0_ps : s0.cpu.pstate = (AddWithCarry64 (BitVec.ofNat 64 p0) (~~~(BitVec.ofNat 64 (ctxLen - 1))) true).2 := by
    have hps : s0.cpu.pstate = (AddWithCarry64 (s.cpu.readReg64 .x2) (~~~(s.cpu.mem.read64 (s.cpu.readReg64 (.gpr 19#5) + 0x90#64) - 1#64)) true).2 := hps0
    rw [hps, hx2, hCtx'.2.1, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_sub_ofNat hCtxPos hCtxLt]
  by_cases hP0Ge : ctxLen - 1 ≤ p0
  · have hNotLt : ¬ (p0 < ctxLen - 1) := Nat.not_lt.mpr hP0Ge
    refine ls_bCond_true 974 1010 .CS 0x90#64 hrun0 hpc0 (hmem0 ▸ hcode)
      (by rw [h0_ps]; exact condHolds_cs_ofNat_true hP0Lt hCtxM1Lt hP0Ge) ?_
    refine ls_movReg 1010 (.gpr 30#5) (.gpr 29#5) retPc hrun0 rfl (hmem0 ▸ hcode)
      (by rw [setPC_readReg64]; exact (hreg0 29#5).trans hlr) ?_
    refine ls_ret 1011 retPc hrun0 rfl (hmem0 ▸ hcode)
      (by rw [setPC_readReg64, readReg64_writeReg64_gpr_self _ (by decide)]) ?_
    refine hcont _ hrun0 rfl (hmem0 ▸ MemFramePreserved.refl _) (by simp only [hNotLt, ↓reduceIte]; exact hmem0) hos0 hdev0
      (fun r hr1 hr2 => by
        rw [setPC_readReg64, setPC_readReg64, readReg64_writeReg64_callee (hlo := hr1) (hhi := hr2) (hrd := rfl),
            setPC_readReg64, hpres0 r (blockDoesNotWrite_of_callee hr1 hr2 rfl)])
  · have hP0In : p0 < ctxLen - 1 := Nat.lt_of_not_ge hP0Ge
    have hRemLt : (ctxLen - 1) - p0 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hCtxM1Lt
    have h0_x19 : s0.cpu.readReg64 (.gpr 19#5) = cfgPtr := (hpres0 19#5 rfl).trans hx19
    have hP0 := hmem0 ▸ hPre; rw [← h0_x19] at hP0
    refine ls_bCond_false 974 .CS 0x90#64 hrun0 hpc0 (hmem0 ▸ hcode)
      (by rw [h0_ps]; exact condHolds_cs_ofNat_false hP0Lt hCtxM1Lt hP0In) ?_
    refine ls_block_ro 975 3 hrun0 rfl (hmem0 ▸ hcode) ⟨hP0.1, trivial⟩ ?_
    intro sC hCrun hCpc hCmem hCps hCos hCdev hCreg hCpres
    have hCmemS : sC.cpu.mem = s.cpu.mem := hCmem.trans hmem0
    have hC_x4 : sC.cpu.readReg64 .x4 = BitVec.ofNat 64 ((ctxLen - 1) - p0) := by
      have h4 : sC.cpu.readReg64 .x4 = s0.cpu.readReg64 .x3 - s0.cpu.readReg64 .x2 := hCreg 4#5
      rw [h4, h0_x3, hpres0 2#5 rfl, hx2, bv64_sub_ofNat (Nat.le_of_lt hP0In) hCtxM1Lt]
    have hC_x5 : sC.cpu.readReg64 .x5 = BitVec.ofNat 64 prefillLen := (hCreg 5#5).trans hP0.2.1
    have hC_ps : sC.cpu.pstate = (AddWithCarry64 (BitVec.ofNat 64 prefillLen) (~~~(BitVec.ofNat 64 ((ctxLen - 1) - p0))) true).2 := by
      have hps : sC.cpu.pstate = (AddWithCarry64 (s0.cpu.mem.read64 (s0.cpu.readReg64 (.gpr 19#5) + 0x98#64)) (~~~(s0.cpu.readReg64 .x3 - s0.cpu.readReg64 .x2)) true).2 := hCps
      rw [hps, hP0.2.1, h0_x3, hpres0 2#5 rfl, hx2, bv64_sub_ofNat (Nat.le_of_lt hP0In) hCtxM1Lt]
    let rows := min prefillLen ((ctxLen - 1) - p0)
    let copyBytes := rows * kvRowBytes
    let dstSurf := kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * kvPersistBytes)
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
      have hMcode := hMmem ▸ hcode
      have hFit := hP0Fit hP0In
      have hDstMul : (2 * layerStart) * kvPersistBytes < 2 ^ 64 := by rw [Nat.add_mul] at hMulDst; omega
      have hRemMul : (2 * layerCount) * kvPersistBytes < 2 ^ 64 := by rw [Nat.add_mul] at hMulDst; omega
      have hR := hMmem ▸ hRow; have hPP := hMmem ▸ hPersPlane; have hNP := hMmem ▸ hNewPlane
      have hKN := hMmem ▸ hKvNew; have hKP := hMmem ▸ hKvPers; have hNH := hMmem ▸ hNumH
      rw [← hMx19] at hR hPP hNP hKN hKP hNH
      refine ls_block_ro 980 12 hMrun hMpc hMcode ⟨hR.1, hPP.1, hNP.1, hKN.1, hKP.1, hNH.1, trivial⟩ ?_
      intro s2 h2run h2pc h2mem _ h2os h2dev h2reg h2pres
      have h2_mem : s2.cpu.mem = s.cpu.mem := h2mem.trans hMmem
      refine write_kv_pre_surf_spec (2 * layerCount) (s := s2) (cfgPtr := cfgPtr) (srcSurf := kvNewScratch)
        (dstSurf := dstSurf) (retPc := retPc) (p0RowOff := p0 * kvRowBytes) (copyBytes := copyBytes)
        (persistPlaneBytes := persistPlaneBytes) (prefillNewPlaneBytes := prefillNewPlaneBytes)
        (kvPersistBytes := kvPersistBytes) (kvNewPreBytes := kvNewPreBytes) (numKVHeads := numKVHeads)
        hSurfsLt hHeadsLt (by dsimp only [copyBytes]; rw [Nat.mul_mod, hMod8, Nat.mul_zero, Nat.zero_mod])
        (Nat.le_trans (Nat.le_add_left _ _) hFit) hFit hHeadsLe hRemMul (hDisj hP0In)
        h2run h2pc (h2_mem ▸ hcode)
        (by have h3 : s2.cpu.readReg64 .x3 = sM.cpu.readReg64 .x1 + sM.cpu.readReg64 .x1 := h2reg 3#5
            rw [h3, hMx1, bv64_add_self_ofNat])
        ((h2reg 4#5).trans hKP.2.1)
        (by have h5 : s2.cpu.readReg64 .x5 = sM.cpu.readReg64 .x2 * sM.cpu.mem.read64 (sM.cpu.readReg64 (.gpr 19#5) + 0x158#64) := h2reg 5#5
            rw [h5, hMx2, hR.2.1]
            exact bv64_mul_ofNat (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hFit) hPersPlaneLt))
        ((h2reg 6#5).trans hPP.2.1)
        ((h2reg 7#5).trans hKN.2.1)
        (by have h8 : s2.cpu.readReg64 .x8 = (sM.cpu.readReg64 .x0 + sM.cpu.readReg64 .x0) * sM.cpu.mem.read64 (sM.cpu.readReg64 (.gpr 19#5) + 0x138#64) + sM.cpu.readReg64 (.gpr 26#5) := h2reg 8#5
            rw [h8, hMx0, hKP.2.1, hMx26, bv64_add_self_ofNat, bv64_mul_ofNat hDstMul, BitVec.add_comm])
        (by have h13 : s2.cpu.readReg64 .x13 = sM.cpu.readReg64 .x5 * sM.cpu.mem.read64 (sM.cpu.readReg64 (.gpr 19#5) + 0x158#64) := h2reg 13#5
            rw [h13, hMx5, hR.2.1]
            exact bv64_mul_ofNat (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) hFit) hPersPlaneLt))
        ((h2reg 14#5).trans hNP.2.1)
        ((h2reg 15#5).trans hNH.2.1)
        ((h2pres 19#5 rfl).trans hMx19) ((h2pres 29#5 rfl).trans hMx29)
        (h2_mem ▸ hKvNewPre) (h2_mem ▸ hcr hP0In) (h2_mem ▸ hcw hP0In) ?_
      intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
      refine hcont s' hrun' hpc' (h2_mem ▸ hf')
        (by simp only [hP0In, ↓reduceIte]
            exact ⟨fun si hsi h hh b hb => by rw [hvals' si hsi h hh b hb, h2_mem],
                   fun a ha => by rw [hout' a ha, h2_mem]⟩)
        (hos'.trans (h2os.trans hMos)) (hdev'.trans (h2dev.trans hMdev))
        (fun r hr1 hr2 => (hreg' r hr1 hr2).trans ((h2pres r (blockDoesNotWrite_of_callee hr1 hr2 rfl)).trans (hMreg r hr1 hr2)))
    by_cases hLs : prefillLen ≤ (ctxLen - 1) - p0
    · refine ls_bCond_true 978 980 .LS 0x8#64 hCrun hCpc (hCmemS ▸ hcode)
        (by rw [hC_ps]; exact condHolds_ls_ofNat_true hPreLt hRemLt hLs) ?_
      refine hAfterMin _ hCrun rfl hCmemS (hCos.trans hos0) (hCdev.trans hdev0)
        (by rw [setPC_readReg64, hCpres 0#5 rfl, setPC_readReg64, hpres0 0#5 rfl, hx0])
        (by rw [setPC_readReg64, hCpres 1#5 rfl, setPC_readReg64, hpres0 1#5 rfl, hx1])
        (by rw [setPC_readReg64, hCpres 2#5 rfl, setPC_readReg64, hpres0 2#5 rfl, hx2])
        (by rw [setPC_readReg64, hC_x5]; dsimp only [rows]; rw [Nat.min_eq_left hLs])
        (by rw [setPC_readReg64, hCpres 19#5 rfl, setPC_readReg64, h0_x19])
        (by rw [setPC_readReg64, hCpres 26#5 rfl, setPC_readReg64, hpres0 26#5 rfl, hx26])
        (by rw [setPC_readReg64, hCpres 29#5 rfl, setPC_readReg64]; exact (hreg0 29#5).trans hlr)
        (fun r hr1 hr2 => by
          rw [setPC_readReg64, hCpres r (blockDoesNotWrite_of_callee hr1 hr2 rfl),
              setPC_readReg64, hpres0 r (blockDoesNotWrite_of_callee hr1 hr2 rfl)])
    · refine ls_bCond_false 978 .LS 0x8#64 hCrun hCpc (hCmemS ▸ hcode)
        (by rw [hC_ps]; exact condHolds_ls_ofNat_false hPreLt hRemLt hLs) ?_
      refine ls_movReg 979 .x5 .x4 (BitVec.ofNat 64 rows) hCrun rfl (hCmemS ▸ hcode)
        (by rw [setPC_readReg64, hC_x4]; dsimp only [rows]; rw [Nat.min_eq_right (Nat.le_of_not_ge hLs)]) ?_
      refine hAfterMin _ hCrun rfl hCmemS (hCos.trans hos0) (hCdev.trans hdev0)
        (by rw [setPC_readReg64, readReg64_writeReg64_gpr_ne _ (by decide), setPC_readReg64, hCpres 0#5 rfl, setPC_readReg64, hpres0 0#5 rfl, hx0])
        (by rw [setPC_readReg64, readReg64_writeReg64_gpr_ne _ (by decide), setPC_readReg64, hCpres 1#5 rfl, setPC_readReg64, hpres0 1#5 rfl, hx1])
        (by rw [setPC_readReg64, readReg64_writeReg64_gpr_ne _ (by decide), setPC_readReg64, hCpres 2#5 rfl, setPC_readReg64, hpres0 2#5 rfl, hx2])
        (by rw [setPC_readReg64, readReg64_writeReg64_gpr_self _ (by decide)])
        (by rw [setPC_readReg64, readReg64_writeReg64_gpr_ne _ (by decide), setPC_readReg64, hCpres 19#5 rfl, setPC_readReg64, h0_x19])
        (by rw [setPC_readReg64, readReg64_writeReg64_gpr_ne _ (by decide), setPC_readReg64, hCpres 26#5 rfl, setPC_readReg64, hpres0 26#5 rfl, hx26])
        (by rw [setPC_readReg64, readReg64_writeReg64_gpr_ne _ (by decide), setPC_readReg64, hCpres 29#5 rfl, setPC_readReg64]; exact (hreg0 29#5).trans hlr)
        (fun r hr1 hr2 => by
          rw [setPC_readReg64, readReg64_writeReg64_callee (hlo := hr1) (hhi := hr2) (hrd := rfl), setPC_readReg64,
              hCpres r (blockDoesNotWrite_of_callee hr1 hr2 rfl), setPC_readReg64,
              hpres0 r (blockDoesNotWrite_of_callee hr1 hr2 rfl)])

end Vane.Proofs.Elf.LlmHostOps
