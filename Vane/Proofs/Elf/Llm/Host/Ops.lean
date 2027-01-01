module

import all Vane.Proofs.Elf.Llm.StepRules
public import Vane.Proofs.Elf.Llm.Host.PackHelpers

public section

/-!
# Level-2 Host KV-Copy Subroutine (`Vane.Proofs.Elf.LlmHostOps`)

Machine-level specification for the remaining Level-2 host subroutine in
`llmServerStartAsmItems`:
1. `fn_copy_kv_to_prefill_spec` (`pcAt 1012..1055`, always zeroing
   `prefillKvScratch` first)

The mask and KV-write specifications live in `LlmHostOpsMask` and
`LlmHostOpsKv`.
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
-- 5. `fn_copy_kv_to_prefill` (`pcAt 1012..1055`)
-- ============================================================================

private theorem copy_kv_pre_head_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (remH : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {headSrc headDst : BitVec 64}
      {copyBytes persistPlaneBytes prefillCachePlaneBytes : Nat},
      remH < 2 ^ 64 →
      copyBytes % 8 = 0 →
      copyBytes ≤ prefillCachePlaneBytes →
      remH * prefillCachePlaneBytes < 2 ^ 64 →
      (∀ h1 < remH, ∀ i < copyBytes, ∀ h2 < remH, ∀ j < copyBytes,
        headDst + BitVec.ofNat 64 (h1 * prefillCachePlaneBytes + i) ≠
          headSrc + BitVec.ofNat 64 (h2 * persistPlaneBytes + j)) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 1040 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x10 = BitVec.ofNat 64 remH →
      s.cpu.readReg64 .x11 = headSrc →
      s.cpu.readReg64 .x12 = headDst →
      s.cpu.readReg64 .x13 = BitVec.ofNat 64 copyBytes →
      s.cpu.readReg64 .x14 = BitVec.ofNat 64 persistPlaneBytes →
      s.cpu.readReg64 .x15 = BitVec.ofNat 64 prefillCachePlaneBytes →
      (∀ h < remH, s.cpu.mem.canRead (headSrc + BitVec.ofNat 64 (h * persistPlaneBytes)) copyBytes = true) →
      (∀ h < remH, s.cpu.mem.canWrite (headDst + BitVec.ofNat 64 (h * prefillCachePlaneBytes)) copyBytes = true) →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = pcAt 1049 →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ h < remH, ∀ b < copyBytes,
          s'.cpu.mem.read8 (headDst + BitVec.ofNat 64 (h * prefillCachePlaneBytes + b)) =
            s.cpu.mem.read8 (headSrc + BitVec.ofNat 64 (h * persistPlaneBytes + b))) →
        (∀ a, (∀ h < remH, ∀ b < copyBytes, a ≠ headDst + BitVec.ofNat 64 (h * prefillCachePlaneBytes + b)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, regNotIn r [0#5, 1#5, 2#5, 9#5, 10#5, 11#5, 12#5, 30#5] = true →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction remH with
  | zero =>
    intro s tr _ _ _ _ _ _ _ _ _ _ hrun hpc hcode hx10 _ _ _ _ _ _ _ hcont
    refine ls_cbz_true 1040 1049 .x10 0x24#64 hrun hpc hcode hx10 ?_
    exact hcont _ hrun rfl (MemFramePreserved.refl _) (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun _ _ => rfl) rfl rfl (fun _ _ => rfl)
  | succ remH' ih =>
    intro s tr headSrc headDst copyBytes persistPlaneBytes prefillCachePlaneBytes hRemLt hMod8 hLe hMulLt hDisj
      hrun hpc hcode hx10 hx11 hx12 hx13 hx14 hx15 hcr hcw hcont
    have h8q : 8 * (copyBytes / 8) = copyBytes := by omega
    have hCopyLt : copyBytes < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.le_trans hLe (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))) hMulLt
    refine ls_cbz_false 1040 .x10 0x24#64 hrun hpc hcode (hx10 ▸ bv64_ofNat_succ_ne_zero hRemLt) ?_
    refine ls_block_ro 1041 3 hrun rfl hcode trivial ?_
    intro s0 hrun0 hpc0 hmem0 _ hos0 hdev0 hreg0 hpres0
    refine ls_bl 1044 533 0xfffffffffffff804#64 hrun0 hpc0 (hmem0 ▸ hcode) ?_
    refine fn_memcpy8_spec (copyBytes / 8) (dst := headDst) (src := headSrc) (retPc := pcAt 1045)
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
    refine ls_block_ro 1045 3 hrun1 hpc1 hcode1 trivial ?_
    intro s1b hrun1b hpc1b hmem1b _ hos1b hdev1b hreg1b hpres1b
    refine ls_b 1048 1040 0xffffffffffffffe0#64 hrun1b hpc1b (hmem1b ▸ hcode1) ?_
    refine ih (headSrc := headSrc + BitVec.ofNat 64 persistPlaneBytes)
      (headDst := headDst + BitVec.ofNat 64 prefillCachePlaneBytes)
      (copyBytes := copyBytes) (persistPlaneBytes := persistPlaneBytes) (prefillCachePlaneBytes := prefillCachePlaneBytes)
      (Nat.lt_of_succ_lt hRemLt) hMod8 hLe
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ _)) hMulLt)
      (fun h1 hh1 i hi h2 hh2 j hj => by
        rw [bv64_stride_shift, bv64_stride_shift]
        exact hDisj (h1 + 1) (Nat.succ_lt_succ hh1) i hi (h2 + 1) (Nat.succ_lt_succ hh2) j hj)
      hrun1b rfl (hmem1b ▸ hcode1)
      (by have h10 : s1b.cpu.readReg64 .x10 = s1.cpu.readReg64 .x10 - 1#64 := hreg1b 10#5
          rw [setPC_readReg64, h10, h1_reg 10#5 rfl, hx10]; exact bv64_sub_one_ofNat hRemLt)
      (by have h11 : s1b.cpu.readReg64 .x11 = s1.cpu.readReg64 .x11 + s1.cpu.readReg64 .x14 := hreg1b 11#5
          rw [setPC_readReg64, h11, h1_reg 11#5 rfl, h1_reg 14#5 rfl, hx11, hx14])
      (by have h12 : s1b.cpu.readReg64 .x12 = s1.cpu.readReg64 .x12 + s1.cpu.readReg64 .x15 := hreg1b 12#5
          rw [setPC_readReg64, h12, h1_reg 12#5 rfl, h1_reg 15#5 rfl, hx12, hx15])
      (by rw [setPC_readReg64, hpres1b 13#5 rfl, h1_reg 13#5 rfl, hx13])
      (by rw [setPC_readReg64, hpres1b 14#5 rfl, h1_reg 14#5 rfl, hx14])
      (by rw [setPC_readReg64, hpres1b 15#5 rfl, h1_reg 15#5 rfl, hx15])
      (fun h hh => by
        rw [setPC_mem, hmem1b]; have := bv64_stride_shift headSrc persistPlaneBytes h 0; simp only [Nat.add_zero] at this
        rw [this]; exact hf1.canRead (hcr (h + 1) (Nat.succ_lt_succ hh)))
      (fun h hh => by
        rw [setPC_mem, hmem1b]; have := bv64_stride_shift headDst prefillCachePlaneBytes h 0; simp only [Nat.add_zero] at this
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

private theorem copy_kv_pre_surf_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (remS : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {cfgPtr srcSurf dstSurf retPc : BitVec 64}
      {copyBytes persistPlaneBytes prefillCachePlaneBytes kvPersistBytes kvPrefillCacheBytes numKVHeads : Nat},
      remS < 2 ^ 64 →
      numKVHeads < 2 ^ 64 →
      copyBytes % 8 = 0 →
      copyBytes ≤ prefillCachePlaneBytes →
      numKVHeads * prefillCachePlaneBytes ≤ kvPrefillCacheBytes →
      remS * kvPrefillCacheBytes < 2 ^ 64 →
      (∀ s1 < remS, ∀ h1 < numKVHeads, ∀ i < copyBytes, ∀ s2 < remS, ∀ h2 < numKVHeads, ∀ j < copyBytes,
        dstSurf + BitVec.ofNat 64 (s1 * kvPrefillCacheBytes + h1 * prefillCachePlaneBytes + i) ≠
          srcSurf + BitVec.ofNat 64 (s2 * kvPersistBytes + h2 * persistPlaneBytes + j)) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 1036 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x4 = BitVec.ofNat 64 kvPersistBytes →
      s.cpu.readReg64 .x6 = BitVec.ofNat 64 remS →
      s.cpu.readReg64 .x7 = dstSurf →
      s.cpu.readReg64 .x8 = srcSurf →
      s.cpu.readReg64 .x13 = BitVec.ofNat 64 copyBytes →
      s.cpu.readReg64 .x14 = BitVec.ofNat 64 persistPlaneBytes →
      s.cpu.readReg64 .x15 = BitVec.ofNat 64 prefillCachePlaneBytes →
      s.cpu.readReg64 (.gpr 19#5) = cfgPtr →
      s.cpu.readReg64 (.gpr 29#5) = retPc →
      FrozenRead64 s.cpu.mem (cfgPtr + 0xb8#64) (BitVec.ofNat 64 numKVHeads) →
      FrozenRead64 s.cpu.mem (cfgPtr + 0x140#64) (BitVec.ofNat 64 kvPrefillCacheBytes) →
      (∀ si < remS, ∀ h < numKVHeads,
        s.cpu.mem.canRead (srcSurf + BitVec.ofNat 64 (si * kvPersistBytes + h * persistPlaneBytes)) copyBytes = true) →
      (∀ si < remS, ∀ h < numKVHeads,
        s.cpu.mem.canWrite (dstSurf + BitVec.ofNat 64 (si * kvPrefillCacheBytes + h * prefillCachePlaneBytes)) copyBytes = true) →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = retPc →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ si < remS, ∀ h < numKVHeads, ∀ b < copyBytes,
          s'.cpu.mem.read8 (dstSurf + BitVec.ofNat 64 (si * kvPrefillCacheBytes + h * prefillCachePlaneBytes + b)) =
            s.cpu.mem.read8 (srcSurf + BitVec.ofNat 64 (si * kvPersistBytes + h * persistPlaneBytes + b))) →
        (∀ a, (∀ si < remS, ∀ h < numKVHeads, ∀ b < copyBytes,
          a ≠ dstSurf + BitVec.ofNat 64 (si * kvPrefillCacheBytes + h * prefillCachePlaneBytes + b)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction remS with
  | zero =>
    intro s tr _ _ _ retPc _ _ _ _ _ _ _ _ _ _ _ _ _ hrun hpc hcode _ hx6 _ _ _ _ _ _ hx29 _ _ _ _ hcont
    refine ls_cbz_true 1036 1054 .x6 0x48#64 hrun hpc hcode hx6 ?_
    refine ls_movReg 1054 (.gpr 30#5) (.gpr 29#5) retPc hrun rfl hcode hx29 ?_
    refine ls_ret 1055 retPc hrun rfl hcode (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_self_reg]) ?_
    refine hcont _ hrun rfl (MemFramePreserved.refl _) (fun _ h => absurd h (Nat.not_lt_zero _))
      (fun _ _ => rfl) rfl rfl (fun r hr1 hr2 => by
        simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_callee (hlo := hr1) (hhi := hr2)])
  | succ remS' ih =>
    intro s tr cfgPtr srcSurf dstSurf retPc copyBytes persistPlaneBytes prefillCachePlaneBytes kvPersistBytes kvPrefillCacheBytes numKVHeads
      hRemLt hHeadsLt hMod8 hLe hHeadsLe hMulLt hDisj hrun hpc hcode
      hx4 hx6 hx7 hx8 hx13 hx14 hx15 hx19 hx29 hNumH hKvPreCache hcr hcw hcont
    have hCacheLe : kvPrefillCacheBytes ≤ (remS' + 1) * kvPrefillCacheBytes :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    refine ls_cbz_false 1036 .x6 0x48#64 hrun hpc hcode (hx6 ▸ bv64_ofNat_succ_ne_zero hRemLt) ?_
    have hNumH' := hNumH; rw [← hx19] at hNumH'
    refine ls_block_ro 1037 3 hrun rfl hcode ⟨hNumH'.1, trivial⟩ ?_
    intro s0 hrun0 hpc0 hmem0 _ hos0 hdev0 hreg0 hpres0
    refine copy_kv_pre_head_spec numKVHeads (headSrc := srcSurf) (headDst := dstSurf)
      (copyBytes := copyBytes) (persistPlaneBytes := persistPlaneBytes) (prefillCachePlaneBytes := prefillCachePlaneBytes)
      hHeadsLt hMod8 hLe (Nat.lt_of_le_of_lt (Nat.le_trans hHeadsLe hCacheLe) hMulLt)
      (fun h1 hh1 i hi h2 hh2 j hj => by
        simpa [Nat.zero_mul, Nat.zero_add] using hDisj 0 (Nat.zero_lt_succ _) h1 hh1 i hi 0 (Nat.zero_lt_succ _) h2 hh2 j hj)
      hrun0 hpc0 (hmem0 ▸ hcode)
      ((hreg0 10#5).trans hNumH'.2.1)
      ((hreg0 11#5).trans hx8) ((hreg0 12#5).trans hx7)
      ((hpres0 13#5 rfl).trans hx13) ((hpres0 14#5 rfl).trans hx14) ((hpres0 15#5 rfl).trans hx15)
      (fun h hh => by simpa [hmem0, Nat.zero_mul, Nat.zero_add] using hcr 0 (Nat.zero_lt_succ _) h hh)
      (fun h hh => by simpa [hmem0, Nat.zero_mul, Nat.zero_add] using hcw 0 (Nat.zero_lt_succ _) h hh) ?_
    intro s1 hrun1 hpc1 hf1 hvals1 hout1 hos1 hdev1 hreg1
    rw [hmem0] at hf1 hvals1 hout1
    have hcode1 := hf1.codeLoaded hcode
    have hNumH1 := hNumH.of_frame hf1; have hPC1 := hKvPreCache.of_frame hf1
    have h1_reg : ∀ r : BitVec 5, regNotIn r [0#5, 1#5, 2#5, 9#5, 10#5, 11#5, 12#5, 30#5] = true →
        s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr => by
      rw [hreg1 r hr, hpres0 r (blockDoesNotWrite_of_not_contains ((Bool.not_eq_true' _).mp hr) rfl)]
      rfl
    have h1_x19 : s1.cpu.readReg64 (.gpr 19#5) = cfgPtr := (h1_reg 19#5 rfl).trans hx19
    have hPC1' := hPC1; rw [← h1_x19] at hPC1'
    refine ls_block_ro 1049 4 hrun1 hpc1 hcode1 ⟨hPC1'.1, trivial⟩ ?_
    intro s1b hrun1b hpc1b hmem1b _ hos1b hdev1b hreg1b hpres1b
    refine ls_b 1053 1036 0xffffffffffffffbc#64 hrun1b hpc1b (hmem1b ▸ hcode1) ?_
    refine ih (cfgPtr := cfgPtr) (srcSurf := srcSurf + BitVec.ofNat 64 kvPersistBytes)
      (dstSurf := dstSurf + BitVec.ofNat 64 kvPrefillCacheBytes) (retPc := retPc)
      (copyBytes := copyBytes) (persistPlaneBytes := persistPlaneBytes)
      (prefillCachePlaneBytes := prefillCachePlaneBytes) (kvPersistBytes := kvPersistBytes)
      (kvPrefillCacheBytes := kvPrefillCacheBytes) (numKVHeads := numKVHeads)
      (Nat.lt_of_succ_lt hRemLt) hHeadsLt hMod8 hLe hHeadsLe
      (Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_succ _)) hMulLt)
      (fun s1' hs1' h1 hh1 i hi s2' hs2' h2 hh2 j hj => by
        rw [bv64_stride_shift3, bv64_stride_shift3]
        exact hDisj (s1' + 1) (Nat.succ_lt_succ hs1') h1 hh1 i hi (s2' + 1) (Nat.succ_lt_succ hs2') h2 hh2 j hj)
      hrun1b rfl (hmem1b ▸ hcode1)
      (by rw [setPC_readReg64, hpres1b 4#5 rfl, h1_reg 4#5 rfl, hx4])
      (by have h6 : s1b.cpu.readReg64 .x6 = s1.cpu.readReg64 .x6 - 1#64 := hreg1b 6#5
          rw [setPC_readReg64, h6, h1_reg 6#5 rfl, hx6]; exact bv64_sub_one_ofNat hRemLt)
      (by have h7 : s1b.cpu.readReg64 .x7 = s1.cpu.readReg64 .x7 + s1.cpu.mem.read64 (s1.cpu.readReg64 (.gpr 19#5) + 0x140#64) := hreg1b 7#5
          rw [setPC_readReg64, h7, h1_reg 7#5 rfl, hx7, hPC1'.2.1])
      (by have h8 : s1b.cpu.readReg64 .x8 = s1.cpu.readReg64 .x8 + s1.cpu.readReg64 .x4 := hreg1b 8#5
          rw [setPC_readReg64, h8, h1_reg 8#5 rfl, h1_reg 4#5 rfl, hx8, hx4])
      (by rw [setPC_readReg64, hpres1b 13#5 rfl, h1_reg 13#5 rfl, hx13])
      (by rw [setPC_readReg64, hpres1b 14#5 rfl, h1_reg 14#5 rfl, hx14])
      (by rw [setPC_readReg64, hpres1b 15#5 rfl, h1_reg 15#5 rfl, hx15])
      (by rw [setPC_readReg64, hpres1b 19#5 rfl, h1_x19])
      (by rw [setPC_readReg64, hpres1b 29#5 rfl, h1_reg 29#5 rfl, hx29])
      (hmem1b ▸ hNumH1) (hmem1b ▸ hPC1)
      (fun si hsi h hh => by
        rw [setPC_mem, hmem1b, bv64_stride_shift]; exact hf1.canRead (hcr (si + 1) (Nat.succ_lt_succ hsi) h hh))
      (fun si hsi h hh => by
        rw [setPC_mem, hmem1b, bv64_stride_shift]; exact hf1.canWrite (hcw (si + 1) (Nat.succ_lt_succ hsi) h hh)) ?_
    intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
    simp only [setPC_mem, hmem1b] at hf' hvals' hout'
    refine hcont s' hrun' hpc' (hf1.trans hf') ?_ ?_
      (hos'.trans (hos1b.trans (hos1.trans hos0))) (hdev'.trans (hdev1b.trans (hdev1.trans hdev0))) ?_
    · intro si hsi h hh b hb
      cases si with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add]
        have hlt0 : h * prefillCachePlaneBytes + b < kvPrefillCacheBytes :=
          Nat.lt_of_lt_of_le (stride_cell_lt hh (Nat.lt_of_lt_of_le hb hLe)) hHeadsLe
        rw [hout' _ fun si' hsi' h' hh' b' hb' => by
          rw [bv64_stride_shift3]
          have hlt' : h' * prefillCachePlaneBytes + b' < kvPrefillCacheBytes :=
            Nat.lt_of_lt_of_le (stride_cell_lt hh' (Nat.lt_of_lt_of_le hb' hLe)) hHeadsLe
          exact bv64_add_ne_of_lt (Nat.lt_of_lt_of_le hlt0 (Nat.le_trans hCacheLe (Nat.le_of_lt hMulLt)))
            (by rw [Nat.add_assoc]; exact Nat.lt_trans (stride_cell_lt (Nat.succ_lt_succ hsi') hlt') hMulLt)
            (by rw [Nat.add_assoc]; exact stride_cell_ne_zero hlt0)]
        exact hvals1 h hh b hb
      | succ si' =>
        have hsi' := Nat.lt_of_succ_lt_succ hsi
        rw [← bv64_stride_shift3, ← bv64_stride_shift3, hvals' si' hsi' h hh b hb, bv64_stride_shift3]
        exact hout1 _ fun h1 hh1 i hi => by
          simpa [Nat.zero_mul, Nat.zero_add] using (hDisj 0 (Nat.zero_lt_succ _) h1 hh1 i hi (si' + 1) hsi h hh b hb).symm
    · intro a ha
      rw [hout' a fun si hsi h hh b hb => by rw [bv64_stride_shift3]; exact ha (si + 1) (Nat.succ_lt_succ hsi) h hh b hb]
      exact hout1 a fun h hh b hb => by simpa [Nat.zero_mul, Nat.zero_add] using ha 0 (Nat.zero_lt_succ _) h hh b hb
    · intro r hr1 hr2
      rw [hreg' r hr1 hr2, setPC_readReg64, hpres1b r (blockDoesNotWrite_of_callee hr1 hr2 rfl)]
      exact h1_reg r (regNotIn_of_callee hr1 hr2 rfl)

/-- Exact specification of `fn_copy_kv_to_prefill` (`pcAt 1012`):
    - ALWAYS zeroes the entire `2 * layerCount * kvPrefillCacheBytes` region at `prefillKvScratch` first!
    - When `p0 = 0`, returns immediately with all zeros.
    - When `p0 > 0`, copies `min p0 (ctxLen - prefillLen) * kvRowBytes` bytes per head & surface from
      `kvSlotBase + 2 * layerStart * kvPersistBytes` into `prefillKvScratch` (leaving all remaining bytes zeroed!). -/
theorem fn_copy_kv_to_prefill_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    {cfgPtr kvSlotBase prefillKvScratch retPc : BitVec 64}
    {layerStart layerCount p0 ctxLen prefillLen kvRowBytes persistPlaneBytes prefillCachePlaneBytes kvPersistBytes kvPrefillCacheBytes numKVHeads : Nat}
    (hPreCtx : prefillLen ≤ ctxLen)
    (hCtxLt : ctxLen < 2 ^ 64)
    (hP0Lt : p0 < 2 ^ 64)
    (hHeadsLt : numKVHeads < 2 ^ 64)
    (hSurfsLt : 2 * layerCount < 2 ^ 64)
    (hMod8Row : kvRowBytes % 8 = 0)
    (hMod8Cache : kvPrefillCacheBytes % 8 = 0)
    (hCopyFit : min p0 (ctxLen - prefillLen) * kvRowBytes ≤ prefillCachePlaneBytes)
    (hCachePlaneLt : prefillCachePlaneBytes < 2 ^ 64)
    (hHeadsLe : numKVHeads * prefillCachePlaneBytes ≤ kvPrefillCacheBytes)
    (hZeroLt : (2 * layerCount) * kvPrefillCacheBytes < 2 ^ 64)
    (hSrcMul : (2 * layerStart) * kvPersistBytes < 2 ^ 64)
    (hDisj : ∀ j < (2 * layerCount) * kvPrefillCacheBytes,
      ∀ si < 2 * layerCount, ∀ h < numKVHeads, ∀ b < min p0 (ctxLen - prefillLen) * kvRowBytes,
        prefillKvScratch + BitVec.ofNat 64 j ≠
          kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * kvPersistBytes) +
            BitVec.ofNat 64 (si * kvPersistBytes + h * persistPlaneBytes + b))
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 1012)
    (hcode : LlmCodeLoaded s.cpu.mem)
    (hx0 : s.cpu.readReg64 .x0 = BitVec.ofNat 64 layerStart)
    (hx1 : s.cpu.readReg64 .x1 = BitVec.ofNat 64 layerCount)
    (hx2 : s.cpu.readReg64 .x2 = BitVec.ofNat 64 p0)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = cfgPtr)
    (hx26 : s.cpu.readReg64 (.gpr 26#5) = kvSlotBase)
    (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hKvPreCache : FrozenRead64 s.cpu.mem (cfgPtr + 0x140#64) (BitVec.ofNat 64 kvPrefillCacheBytes))
    (hPreScratch : FrozenRead64 s.cpu.mem (cfgPtr + 0x118#64) prefillKvScratch)
    (hCtx : FrozenRead64 s.cpu.mem (cfgPtr + 0x90#64) (BitVec.ofNat 64 ctxLen))
    (hPre : FrozenRead64 s.cpu.mem (cfgPtr + 0x98#64) (BitVec.ofNat 64 prefillLen))
    (hRow : FrozenRead64 s.cpu.mem (cfgPtr + 0x158#64) (BitVec.ofNat 64 kvRowBytes))
    (hKvPers : FrozenRead64 s.cpu.mem (cfgPtr + 0x138#64) (BitVec.ofNat 64 kvPersistBytes))
    (hPersPlane : FrozenRead64 s.cpu.mem (cfgPtr + 0x1e0#64) (BitVec.ofNat 64 persistPlaneBytes))
    (hCachePlane : FrozenRead64 s.cpu.mem (cfgPtr + 0x1e8#64) (BitVec.ofNat 64 prefillCachePlaneBytes))
    (hNumH : FrozenRead64 s.cpu.mem (cfgPtr + 0xb8#64) (BitVec.ofNat 64 numKVHeads))
    (hcwZero : s.cpu.mem.canWrite prefillKvScratch ((2 * layerCount) * kvPrefillCacheBytes) = true)
    (hcrSrc : p0 ≠ 0 →
      ∀ si < 2 * layerCount, ∀ h < numKVHeads,
        s.cpu.mem.canRead (kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * kvPersistBytes) +
          BitVec.ofNat 64 (si * kvPersistBytes + h * persistPlaneBytes))
          (min p0 (ctxLen - prefillLen) * kvRowBytes) = true)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = retPc →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      (let copyBytes := min p0 (ctxLen - prefillLen) * kvRowBytes
       (∀ si < 2 * layerCount, ∀ h < numKVHeads, ∀ b < copyBytes,
         s'.cpu.mem.read8 (prefillKvScratch + BitVec.ofNat 64 (si * kvPrefillCacheBytes + h * prefillCachePlaneBytes + b)) =
           s.cpu.mem.read8 (kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * kvPersistBytes) +
             BitVec.ofNat 64 (si * kvPersistBytes + h * persistPlaneBytes + b))) ∧
       (∀ j < (2 * layerCount) * kvPrefillCacheBytes,
         (∀ si < 2 * layerCount, ∀ h < numKVHeads, ∀ b < copyBytes,
           j ≠ si * kvPrefillCacheBytes + h * prefillCachePlaneBytes + b) →
         s'.cpu.mem.read8 (prefillKvScratch + BitVec.ofNat 64 j) = 0#8) ∧
       (∀ a, (∀ j < (2 * layerCount) * kvPrefillCacheBytes, a ≠ prefillKvScratch + BitVec.ofNat 64 j) →
         s'.cpu.mem.read8 a = s.cpu.mem.read8 a)) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  let totalZero := (2 * layerCount) * kvPrefillCacheBytes
  have hMod8Tot : totalZero % 8 = 0 := by dsimp only [totalZero]; rw [Nat.mul_mod, hMod8Cache, Nat.mul_zero, Nat.zero_mod]
  have h8q : 8 * (totalZero / 8) = totalZero := by omega
  have hKPC' := hKvPreCache; have hPS' := hPreScratch; rw [← hx19] at hKPC' hPS'
  refine ls_block_ro 1012 7 hrun hpc hcode ⟨hKPC'.1, hPS'.1, trivial⟩ ?_
  intro s0 hrun0 hpc0 hmem0 _ hos0 hdev0 hreg0 hpres0
  refine ls_bl 1019 527 0xfffffffffffff850#64 hrun0 hpc0 (hmem0 ▸ hcode) ?_
  refine fn_memzero8_spec (totalZero / 8) (dst := prefillKvScratch) (retPc := pcAt 1020) (by omega)
    hrun0 rfl (hmem0 ▸ hcode)
    (by rw [setPC_readReg64, readReg64_writeReg64_gpr_ne _ (by decide)]; exact (hreg0 0#5).trans hPS'.2.1)
    (by have h1 : s0.cpu.readReg64 .x1 = (s.cpu.readReg64 .x1 + s.cpu.readReg64 .x1) * s.cpu.mem.read64 (s.cpu.readReg64 (.gpr 19#5) + 0x140#64) := hreg0 1#5
        rw [setPC_readReg64, readReg64_writeReg64_gpr_ne _ (by decide), h1, hx1, hKPC'.2.1,
            bv64_add_self_ofNat, bv64_mul_ofNat hZeroLt, h8q])
    (by rw [setPC_readReg64, readReg64_writeReg64_gpr_self _ (by decide)])
    (by rw [setPC_mem, writeReg64_mem, hmem0, h8q]; exact hcwZero) ?_
  intro s1 hrun1 hpc1 hf1 hzero1 hout1 hos1 hdev1 hreg1
  simp only [setPC_mem, writeReg64_mem, hmem0, h8q] at hf1 hzero1 hout1
  have hcode1 := hf1.codeLoaded hcode
  have h1_reg : ∀ r : BitVec 5, regNotIn r [0#5, 1#5, 30#5] = true →
      s1.cpu.readReg64 (.gpr r) = s0.cpu.readReg64 (.gpr r) := fun r hr => by
    rw [hreg1 r (reg_ne_of_notIn hr rfl) (reg_ne_of_notIn hr rfl),
        setPC_readReg64, readReg64_writeReg64_gpr_ne _ (reg_ne_of_notIn hr rfl)]
  have h1_x3 : s1.cpu.readReg64 .x3 = BitVec.ofNat 64 layerStart := (h1_reg 3#5 rfl).trans ((hreg0 3#5).trans hx0)
  have h1_x5 : s1.cpu.readReg64 .x5 = BitVec.ofNat 64 p0 := (h1_reg 5#5 rfl).trans ((hreg0 5#5).trans hx2)
  have h1_x6 : s1.cpu.readReg64 .x6 = BitVec.ofNat 64 (2 * layerCount) := by
    have h6 : s0.cpu.readReg64 .x6 = s.cpu.readReg64 .x1 + s.cpu.readReg64 .x1 := hreg0 6#5
    rw [h1_reg 6#5 rfl, h6, hx1, bv64_add_self_ofNat]
  have h1_x19 : s1.cpu.readReg64 (.gpr 19#5) = cfgPtr := (h1_reg 19#5 rfl).trans ((hpres0 19#5 rfl).trans hx19)
  have h1_x26 : s1.cpu.readReg64 (.gpr 26#5) = kvSlotBase := (h1_reg 26#5 rfl).trans ((hpres0 26#5 rfl).trans hx26)
  have h1_x29 : s1.cpu.readReg64 (.gpr 29#5) = retPc := (h1_reg 29#5 rfl).trans ((hreg0 29#5).trans hlr)
  have hPreReg : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
      s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 =>
    (h1_reg r (regNotIn_of_callee hr1 hr2 rfl)).trans (hpres0 r (blockDoesNotWrite_of_callee hr1 hr2 rfl))
  by_cases hp0z : p0 = 0
  · subst hp0z
    refine ls_cbz_true 1020 1054 .x5 0x88#64 hrun1 hpc1 hcode1 h1_x5 ?_
    refine ls_movReg 1054 (.gpr 30#5) (.gpr 29#5) retPc hrun1 rfl hcode1 h1_x29 ?_
    refine ls_ret 1055 retPc hrun1 rfl hcode1
      (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_self_reg]) ?_
    refine hcont _ hrun1 rfl hf1 ?_ (hos1.trans hos0) (hdev1.trans hdev0) (fun r hr1 hr2 => by
      simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_callee (hlo := hr1) (hhi := hr2)]
      exact hPreReg r hr1 hr2)
    exact ⟨fun _ _ _ _ b hb => absurd hb (by simp only [Nat.zero_min, Nat.zero_mul, Nat.not_lt_zero, not_false_eq_true]),
      fun j hj _ => hzero1 j hj, fun a ha => hout1 a ha⟩
  · have hne0 : BitVec.ofNat 64 p0 ≠ 0#64 := by
      cases p0 with
      | zero => exact absurd rfl hp0z
      | succ p' => exact bv64_ofNat_succ_ne_zero hP0Lt
    have hCtx1 := hCtx.of_frame hf1; have hPre1 := hPre.of_frame hf1
    have hRow1 := hRow.of_frame hf1; have hPers1 := hKvPers.of_frame hf1
    have hPreScr1 := hPreScratch.of_frame hf1; have hPP1 := hPersPlane.of_frame hf1
    have hCP1 := hCachePlane.of_frame hf1; have hNumH1 := hNumH.of_frame hf1
    have hKPC1 := hKvPreCache.of_frame hf1
    refine ls_cbz_false 1020 .x5 0x88#64 hrun1 hpc1 hcode1 (h1_x5 ▸ hne0) ?_
    have hCtx1' := hCtx1; have hPre1' := hPre1; rw [← h1_x19] at hCtx1' hPre1'
    refine ls_block_ro 1021 4 hrun1 rfl hcode1 ⟨hCtx1'.1, hPre1'.1, trivial⟩ ?_
    intro sC hCrun hCpc hCmem hCps hCos hCdev hCreg hCpres
    let rows := min p0 (ctxLen - prefillLen)
    let copyBytes := rows * kvRowBytes
    let srcSurf := kvSlotBase + BitVec.ofNat 64 ((2 * layerStart) * kvPersistBytes)
    have hAfterMin : ∀ sM : VaneState,
        sM.cpu.status = .Running → sM.cpu.pc = pcAt 1027 → sM.cpu.mem = s1.cpu.mem →
        sM.cpu.os = s1.cpu.os → sM.dev = s1.dev →
        sM.cpu.readReg64 .x3 = BitVec.ofNat 64 layerStart →
        sM.cpu.readReg64 .x5 = BitVec.ofNat 64 rows →
        sM.cpu.readReg64 .x6 = BitVec.ofNat 64 (2 * layerCount) →
        sM.cpu.readReg64 (.gpr 19#5) = cfgPtr →
        sM.cpu.readReg64 (.gpr 26#5) = kvSlotBase →
        sM.cpu.readReg64 (.gpr 29#5) = retPc →
        (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
          sM.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done sM tr := by
      intro sM hMrun hMpc hMmem hMos hMdev hMx3 hMx5 hMx6 hMx19 hMx26 hMx29 hMreg
      have hMcode := hMmem ▸ hcode1
      have hCopyLt : copyBytes < 2 ^ 64 := Nat.lt_of_le_of_lt hCopyFit hCachePlaneLt
      have hR := hMmem ▸ hRow1; have hPe := hMmem ▸ hPers1; have hPS := hMmem ▸ hPreScr1
      have hPP := hMmem ▸ hPP1; have hCP := hMmem ▸ hCP1
      rw [← hMx19] at hR hPe hPS hPP hCP
      refine ls_block_ro 1027 9 hMrun hMpc hMcode ⟨hR.1, hPe.1, hPS.1, hPP.1, hCP.1, trivial⟩ ?_
      intro s2 h2run h2pc h2mem _ h2os h2dev h2reg h2pres
      have hltCell : ∀ si < 2 * layerCount, ∀ h < numKVHeads, ∀ b < copyBytes,
          si * kvPrefillCacheBytes + h * prefillCachePlaneBytes + b < totalZero := fun si hsi h hh b hb => by
        rw [Nat.add_assoc]
        exact stride_cell_lt hsi (Nat.lt_of_lt_of_le (stride_cell_lt hh (Nat.lt_of_lt_of_le hb hCopyFit)) hHeadsLe)
      have h2_mem : s2.cpu.mem = s1.cpu.mem := h2mem.trans hMmem
      refine copy_kv_pre_surf_spec (2 * layerCount) (s := s2) (cfgPtr := cfgPtr) (srcSurf := srcSurf)
        (dstSurf := prefillKvScratch) (retPc := retPc) (copyBytes := copyBytes)
        (persistPlaneBytes := persistPlaneBytes) (prefillCachePlaneBytes := prefillCachePlaneBytes)
        (kvPersistBytes := kvPersistBytes) (kvPrefillCacheBytes := kvPrefillCacheBytes) (numKVHeads := numKVHeads)
        hSurfsLt hHeadsLt (by dsimp only [copyBytes]; rw [Nat.mul_mod, hMod8Row, Nat.mul_zero, Nat.zero_mod])
        hCopyFit hHeadsLe hZeroLt
        (fun s1' hs1' h1 hh1 i hi s2' hs2' h2 hh2 j hj => hDisj _ (hltCell s1' hs1' h1 hh1 i hi) s2' hs2' h2 hh2 j hj)
        h2run h2pc (h2_mem ▸ hcode1)
        ((h2reg 4#5).trans hPe.2.1)
        ((h2pres 6#5 rfl).trans hMx6)
        ((h2reg 7#5).trans hPS.2.1)
        (by have h8 : s2.cpu.readReg64 .x8 = (sM.cpu.readReg64 .x3 + sM.cpu.readReg64 .x3) * sM.cpu.mem.read64 (sM.cpu.readReg64 (.gpr 19#5) + 0x138#64) + sM.cpu.readReg64 (.gpr 26#5) := h2reg 8#5
            rw [h8, hMx3, hPe.2.1, hMx26, bv64_add_self_ofNat, bv64_mul_ofNat hSrcMul, BitVec.add_comm])
        (by have h13 : s2.cpu.readReg64 .x13 = sM.cpu.readReg64 .x5 * sM.cpu.mem.read64 (sM.cpu.readReg64 (.gpr 19#5) + 0x158#64) := h2reg 13#5
            rw [h13, hMx5, hR.2.1, bv64_mul_ofNat hCopyLt])
        ((h2reg 14#5).trans hPP.2.1)
        ((h2reg 15#5).trans hCP.2.1)
        ((h2pres 19#5 rfl).trans hMx19) ((h2pres 29#5 rfl).trans hMx29)
        (h2_mem ▸ hNumH1) (h2_mem ▸ hKPC1)
        (fun si hsi h hh => h2_mem ▸ hf1.canRead (hcrSrc hp0z si hsi h hh))
        (fun si hsi h hh => by
          rw [h2_mem]
          exact hf1.canWrite (canWrite_sub_range hcwZero
            (by rw [Nat.add_assoc]; exact stride_cell_le hsi (Nat.le_trans (stride_cell_le hh hCopyFit) hHeadsLe)))) ?_
      intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
      refine hcont s' hrun' hpc' (hf1.trans (h2_mem ▸ hf')) ?_
        (hos'.trans (h2os.trans (hMos.trans (hos1.trans hos0))))
        (hdev'.trans (h2dev.trans (hMdev.trans (hdev1.trans hdev0))))
        (fun r hr1 hr2 => (hreg' r hr1 hr2).trans ((h2pres r (blockDoesNotWrite_of_callee hr1 hr2 rfl)).trans (hMreg r hr1 hr2)))
      refine ⟨fun si hsi h hh b hb => ?_, fun j hj hnot => ?_, fun a ha => ?_⟩
      · rw [hvals' si hsi h hh b hb, h2_mem]
        exact hout1 _ fun j hj => (hDisj j hj si hsi h hh b hb).symm
      · rw [hout' _ fun si hsi h hh b hb =>
          bv64_add_ne_of_lt (Nat.lt_trans hj hZeroLt) (Nat.lt_trans (hltCell si hsi h hh b hb) hZeroLt)
            (hnot si hsi h hh b hb), h2_mem]
        exact hzero1 j hj
      · rw [hout' a fun si hsi h hh b hb => ha _ (hltCell si hsi h hh b hb), h2_mem]
        exact hout1 a ha
    have hDiffLt : ctxLen - prefillLen < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) hCtxLt
    have hC_x8 : sC.cpu.readReg64 .x8 = BitVec.ofNat 64 (ctxLen - prefillLen) := by
      have h8 : sC.cpu.readReg64 .x8 = s1.cpu.mem.read64 (s1.cpu.readReg64 (.gpr 19#5) + 0x90#64) - s1.cpu.mem.read64 (s1.cpu.readReg64 (.gpr 19#5) + 0x98#64) := hCreg 8#5
      rw [h8, hCtx1'.2.1, hPre1'.2.1, bv64_sub_ofNat hPreCtx hCtxLt]
    have hCpsVal : sC.cpu.pstate = (AddWithCarry64 (BitVec.ofNat 64 p0) (~~~(BitVec.ofNat 64 (ctxLen - prefillLen))) true).2 := by
      have hps : sC.cpu.pstate = (AddWithCarry64 (s1.cpu.readReg64 .x5) (~~~(s1.cpu.mem.read64 (s1.cpu.readReg64 (.gpr 19#5) + 0x90#64) - s1.cpu.mem.read64 (s1.cpu.readReg64 (.gpr 19#5) + 0x98#64))) true).2 := hCps
      rw [hps, h1_x5, hCtx1'.2.1, hPre1'.2.1, bv64_sub_ofNat hPreCtx hCtxLt]
    by_cases hLs : p0 ≤ ctxLen - prefillLen
    · refine ls_bCond_true 1025 1027 .LS 0x8#64 hCrun hCpc (hCmem ▸ hcode1)
        (by rw [hCpsVal]; exact condHolds_ls_ofNat_true hP0Lt hDiffLt hLs) ?_
      refine hAfterMin _ hCrun rfl hCmem hCos hCdev
        ((hCpres 3#5 rfl).trans h1_x3)
        (by rw [setPC_readReg64, hCpres 5#5 rfl]; exact h1_x5.trans (by dsimp only [rows]; rw [Nat.min_eq_left hLs]))
        ((hCpres 6#5 rfl).trans h1_x6) ((hCpres 19#5 rfl).trans h1_x19)
        ((hCpres 26#5 rfl).trans h1_x26) ((hCpres 29#5 rfl).trans h1_x29)
        (fun r hr1 hr2 => (hCpres r (blockDoesNotWrite_of_callee hr1 hr2 rfl)).trans (hPreReg r hr1 hr2))
    · refine ls_bCond_false 1025 .LS 0x8#64 hCrun hCpc (hCmem ▸ hcode1)
        (by rw [hCpsVal]; exact condHolds_ls_ofNat_false hP0Lt hDiffLt hLs) ?_
      refine ls_movReg 1026 .x5 .x8 (BitVec.ofNat 64 rows) hCrun rfl (hCmem ▸ hcode1)
        (by rw [setPC_readReg64, hC_x8]; dsimp only [rows]; rw [Nat.min_eq_right (Nat.le_of_not_ge hLs)]) ?_
      refine hAfterMin _ hCrun rfl hCmem hCos hCdev
        (by rw [setPC_readReg64, readReg64_writeReg64_gpr_ne _ (by decide), setPC_readReg64]; exact (hCpres 3#5 rfl).trans h1_x3)
        (by rw [setPC_readReg64, readReg64_writeReg64_gpr_self _ (by decide)])
        (by rw [setPC_readReg64, readReg64_writeReg64_gpr_ne _ (by decide), setPC_readReg64]; exact (hCpres 6#5 rfl).trans h1_x6)
        (by rw [setPC_readReg64, readReg64_writeReg64_gpr_ne _ (by decide), setPC_readReg64]; exact (hCpres 19#5 rfl).trans h1_x19)
        (by rw [setPC_readReg64, readReg64_writeReg64_gpr_ne _ (by decide), setPC_readReg64]; exact (hCpres 26#5 rfl).trans h1_x26)
        (by rw [setPC_readReg64, readReg64_writeReg64_gpr_ne _ (by decide), setPC_readReg64]; exact (hCpres 29#5 rfl).trans h1_x29)
        (fun r hr1 hr2 => by
          rw [setPC_readReg64, readReg64_writeReg64_callee (hlo := hr1) (hhi := hr2) (hrd := rfl), setPC_readReg64]
          exact (hCpres r (blockDoesNotWrite_of_callee hr1 hr2 rfl)).trans (hPreReg r hr1 hr2))

end Vane.Proofs.Elf.LlmHostOps
