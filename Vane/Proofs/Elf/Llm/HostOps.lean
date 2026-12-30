module


import all Vane.Proofs.Elf.Llm.StepRules
import Vane.Proofs.Elf.Server.Inv
public import Vane.Proofs.Elf.Llm.HostPackHelpers
import Vane.Proofs.Elf.Llm.HostOpsMask

public section

/-!
# Level-2 Host KV-Copy Subroutine (`Vane.Proofs.Elf.LlmHostOps`)

Machine-level specification for the remaining Level-2 host subroutine in
`llmServerStartAsmItems`:
1. `fn_copy_kv_to_prefill_spec` (`pcAt 1012..1055`, always zeroing
   `prefillKvScratch` first)

The mask and KV-write specifications live in `LlmHostOpsMask` and
`LlmHostOpsKv`; this module re-exports both.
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
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 30#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction remH with
  | zero =>
    intro s tr _ _ _ _ _ _ _ _ _ _ hrun hpc hcode hx10 _ _ _ _ _ _ _ hcont
    refine ls_cbz_true 1040 1049 .x10 0x24#64 hrun hpc hcode (by simpa using hx10) ?_
    exact hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun _ h => by omega) (fun _ _ => rfl) rfl rfl (fun _ _ _ _ _ _ _ _ _ => rfl)
  | succ remH' ih =>
    intro s tr headSrc headDst copyBytes persistPlaneBytes prefillCachePlaneBytes hRemLt hMod8 hLe hMulLt hDisj
      hrun hpc hcode hx10 hx11 hx12 hx13 hx14 hx15 hcr hcw hcont
    have hne0 : BitVec.ofNat 64 (remH' + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt] at this; omega
    have h8q : 8 * (copyBytes / 8) = copyBytes := by omega
    have hCopyLt : copyBytes < 2 ^ 64 := by
      have : prefillCachePlaneBytes ≤ (remH' + 1) * prefillCachePlaneBytes := Nat.le_mul_of_pos_left _ (by omega)
      omega
    refine ls_cbz_false 1040 .x10 0x24#64 hrun hpc hcode (by rw [hx10]; exact hne0) ?_
    refine ls_movReg 1041 .x0 .x12 headDst (by simp [hrun]) rfl hcode (by simp [hx12]) ?_
    refine ls_movReg 1042 .x1 .x11 headSrc (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx11]) ?_
    refine ls_movReg 1043 .x2 .x13 (BitVec.ofNat 64 copyBytes) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx13]) ?_
    refine ls_bl 1044 533 0xfffffffffffff804#64 (by simp [hrun]) rfl hcode ?_
    refine fn_memcpy8_spec (copyBytes / 8) (dst := headDst) (src := headSrc) (retPc := pcAt 1045)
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
    refine ls_addRegLsl 1045 .x11 .x11 .x14 0 (headSrc + BitVec.ofNat 64 persistPlaneBytes) hrun1 hpc1 hcode1
      (by rw [h1_reg 11#5 (by decide) (by decide) (by decide) (by decide) (by decide),
              h1_reg 14#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx11, hx14]; simp) ?_
    refine ls_addRegLsl 1046 .x12 .x12 .x15 0 (headDst + BitVec.ofNat 64 prefillCachePlaneBytes) (by simp [hrun1]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr,
            h1_reg 12#5 (by decide) (by decide) (by decide) (by decide) (by decide),
            h1_reg 15#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx12, hx15]) ?_
    refine ls_subImm 1047 .x10 .x10 1#12 false (BitVec.ofNat 64 remH') (by simp [hrun1]) rfl hcode1
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            show (10#5 == 31#5) = false by decide, show (10#5 == 12#5) = false by decide,
            show (10#5 == 11#5) = false by decide, Bool.false_eq_true, ↓reduceIte,
            h1_reg 10#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx10,
            show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
          rw [bv64_sub_ofNat (by omega) (by omega)]; congr 1) ?_
    refine ls_b 1048 1040 0xffffffffffffffe0#64 (by simp [hrun1]) rfl hcode1 ?_
    apply srv_with_state; intro s2 hs2
    have h2_mem : s2.cpu.mem = s1.cpu.mem := by rw [hs2]; rfl
    have hShC : ∀ (p : BitVec 64) (h b : Nat),
        p + BitVec.ofNat 64 prefillCachePlaneBytes + BitVec.ofNat 64 (h * prefillCachePlaneBytes + b) =
        p + BitVec.ofNat 64 ((h + 1) * prefillCachePlaneBytes + b) := fun p h b => by
      rw [bv64_add_ofNat_eq]; congr 1
      exact congrArg (BitVec.ofNat 64) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have hShP : ∀ (p : BitVec 64) (h b : Nat),
        p + BitVec.ofNat 64 persistPlaneBytes + BitVec.ofNat 64 (h * persistPlaneBytes + b) =
        p + BitVec.ofNat 64 ((h + 1) * persistPlaneBytes + b) := fun p h b => by
      rw [bv64_add_ofNat_eq]; congr 1
      exact congrArg (BitVec.ofNat 64) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    refine ih (s := s2) (headSrc := headSrc + BitVec.ofNat 64 persistPlaneBytes)
      (headDst := headDst + BitVec.ofNat 64 prefillCachePlaneBytes)
      (copyBytes := copyBytes) (persistPlaneBytes := persistPlaneBytes) (prefillCachePlaneBytes := prefillCachePlaneBytes)
      (by omega) hMod8 hLe (by have : remH' * prefillCachePlaneBytes ≤ (remH' + 1) * prefillCachePlaneBytes := Nat.mul_le_mul_right _ (by omega); omega)
      (fun h1 hh1 i hi h2 hh2 j hj => by
        rw [hShC, hShP]; exact hDisj (h1 + 1) (Nat.succ_lt_succ hh1) i hi (h2 + 1) (Nat.succ_lt_succ hh2) j hj)
      (by rw [hs2]; simp [hrun1]) (by rw [hs2]; rfl) (h2_mem ▸ hcode1)
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 13#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx13])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 14#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx14])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 15#5 (by decide) (by decide) (by decide) (by decide) (by decide), hx15])
      (fun h hh => by rw [h2_mem]; have := hShP headSrc h 0; simp only [Nat.add_zero] at this; rw [this]; exact hf1.canRead (hcr (h + 1) (Nat.succ_lt_succ hh)))
      (fun h hh => by rw [h2_mem]; have := hShC headDst h 0; simp only [Nat.add_zero] at this; rw [this]; exact hf1.canWrite (hcw (h + 1) (Nat.succ_lt_succ hh))) ?_
    intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
    refine hcont s' hrun' hpc' (hf1.trans (h2_mem ▸ hf')) ?_ ?_
      (hos'.trans (by rw [hs2]; exact hos1)) (hdev'.trans (by rw [hs2]; exact hdev1)) ?_
    · intro h hh b hb
      cases h with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add]
        rw [hout' _ fun h' hh' b' hb' => by
          rw [hShC]
          have hlt2 : (h' + 1) * prefillCachePlaneBytes + b' < (remH' + 1) * prefillCachePlaneBytes := by
            have h1 : (h' + 1 + 1) * prefillCachePlaneBytes ≤ (remH' + 1) * prefillCachePlaneBytes := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          have hge : prefillCachePlaneBytes ≤ (h' + 1) * prefillCachePlaneBytes := Nat.le_mul_of_pos_left _ (by omega)
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega), h2_mem]
        exact hcp1 b (by omega)
      | succ h' =>
        have hh' : h' < remH' := by omega
        rw [← hShC, ← hShP, hvals' h' hh' b hb, h2_mem, hShP]
        exact hout1 _ fun j hj => by simpa using (hDisj 0 (Nat.zero_lt_succ _) j (by omega) (h' + 1) hh b hb).symm
    · intro a ha
      rw [hout' a fun h hh b hb => by rw [hShC]; exact ha (h + 1) (Nat.succ_lt_succ hh) b hb, h2_mem]
      exact hout1 a fun b hb => by simpa using ha 0 (Nat.zero_lt_succ _) b (by omega)
    · intro r h0 h1 h2 h9 h10 h11 h12 h30
      rw [hreg' r h0 h1 h2 h9 h10 h11 h12 h30, hs2]
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h10,
          beq_false_of_ne h11, beq_false_of_ne h12, h1_reg r h0 h1 h2 h9 h30]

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
    refine ls_cbz_true 1036 1054 .x6 0x48#64 hrun hpc hcode (by simpa using hx6) ?_
    refine ls_movReg 1054 (.gpr 30#5) (.gpr 29#5) retPc (by simp [hrun]) rfl hcode (by simp [hx29]) ?_
    refine ls_ret 1055 retPc (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr]) ?_
    refine hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun _ h => by omega) (fun _ _ => rfl) rfl rfl ?_
    intro r hr1 hr2
    have hne := reg_ne_of_range hr1 hr2
    simp [readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega))]
  | succ remS' ih =>
    intro s tr cfgPtr srcSurf dstSurf retPc copyBytes persistPlaneBytes prefillCachePlaneBytes kvPersistBytes kvPrefillCacheBytes numKVHeads
      hRemLt hHeadsLt hMod8 hLe hHeadsLe hMulLt hDisj hrun hpc hcode
      hx4 hx6 hx7 hx8 hx13 hx14 hx15 hx19 hx29 hNumH hKvPreCache hcr hcw hcont
    have hne0 : BitVec.ofNat 64 (remS' + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt] at this; omega
    have hCacheLe : kvPrefillCacheBytes ≤ (remS' + 1) * kvPrefillCacheBytes := Nat.le_mul_of_pos_left _ (by omega)
    refine ls_cbz_false 1036 .x6 0x48#64 hrun hpc hcode (by rw [hx6]; exact hne0) ?_
    refine ls_ldr64 1037 .x10 (.gpr 19#5) 0xb8#64 (cfgPtr + 0xb8#64) (BitVec.ofNat 64 numKVHeads)
      (by simp [hrun]) rfl hcode (by simp [hx19]) hNumH.1 hNumH.2.1 ?_
    refine ls_movReg 1038 .x11 .x8 srcSurf (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx8]) ?_
    refine ls_movReg 1039 .x12 .x7 dstSurf (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx7]) ?_
    refine copy_kv_pre_head_spec numKVHeads (headSrc := srcSurf) (headDst := dstSurf)
      (copyBytes := copyBytes) (persistPlaneBytes := persistPlaneBytes) (prefillCachePlaneBytes := prefillCachePlaneBytes)
      hHeadsLt hMod8 hLe (by omega)
      (fun h1 hh1 i hi h2 hh2 j hj => by
        simpa [Nat.zero_mul, Nat.zero_add] using hDisj 0 (Nat.zero_lt_succ _) h1 hh1 i hi 0 (Nat.zero_lt_succ _) h2 hh2 j hj)
      (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr])
      (by simp [readReg64_writeReg64_gpr, hx13]) (by simp [readReg64_writeReg64_gpr, hx14]) (by simp [readReg64_writeReg64_gpr, hx15])
      (fun h hh => by simpa [Nat.zero_mul, Nat.zero_add] using hcr 0 (Nat.zero_lt_succ _) h hh)
      (fun h hh => by simpa [Nat.zero_mul, Nat.zero_add] using hcw 0 (Nat.zero_lt_succ _) h hh) ?_
    intro s1 hrun1 hpc1 hf1 hvals1 hout1 hos1 hdev1 hreg1
    have hcode1 := hf1.codeLoaded hcode
    have hNumH1 := hNumH.of_frame hf1; have hPC1 := hKvPreCache.of_frame hf1
    have h1_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 30#5 →
        s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h9 h10 h11 h12 h30 => by
      rw [hreg1 r h0 h1 h2 h9 h10 h11 h12 h30]
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h10, beq_false_of_ne h11, beq_false_of_ne h12]
    refine ls_ldr64 1049 .x9 (.gpr 19#5) 0x140#64 (cfgPtr + 0x140#64) (BitVec.ofNat 64 kvPrefillCacheBytes)
      hrun1 hpc1 hcode1 (by rw [h1_reg 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx19])
      hPC1.1 hPC1.2.1 ?_
    refine ls_addRegLsl 1050 .x7 .x7 .x9 0 (dstSurf + BitVec.ofNat 64 kvPrefillCacheBytes) (by simp [hrun1]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr,
            h1_reg 7#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx7]) ?_
    refine ls_addRegLsl 1051 .x8 .x8 .x4 0 (srcSurf + BitVec.ofNat 64 kvPersistBytes) (by simp [hrun1]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr,
            h1_reg 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            h1_reg 4#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx8, hx4]) ?_
    refine ls_subImm 1052 .x6 .x6 1#12 false (BitVec.ofNat 64 remS') (by simp [hrun1]) rfl hcode1
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            show (6#5 == 31#5) = false by decide, show (6#5 == 8#5) = false by decide,
            show (6#5 == 7#5) = false by decide, show (6#5 == 9#5) = false by decide,
            Bool.false_eq_true, ↓reduceIte,
            h1_reg 6#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx6,
            show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
          rw [bv64_sub_ofNat (by omega) (by omega)]; congr 1) ?_
    refine ls_b 1053 1036 0xffffffffffffffbc#64 (by simp [hrun1]) rfl hcode1 ?_
    apply srv_with_state; intro s2 hs2
    have h2_mem : s2.cpu.mem = s1.cpu.mem := by rw [hs2]; rfl
    have hShD : ∀ (si h b : Nat),
        dstSurf + BitVec.ofNat 64 kvPrefillCacheBytes + BitVec.ofNat 64 (si * kvPrefillCacheBytes + h * prefillCachePlaneBytes + b) =
        dstSurf + BitVec.ofNat 64 ((si + 1) * kvPrefillCacheBytes + h * prefillCachePlaneBytes + b) := fun si h b => by
      rw [bv64_add_ofNat_eq]; congr 1
      exact congrArg (BitVec.ofNat 64) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have hShS : ∀ (si h b : Nat),
        srcSurf + BitVec.ofNat 64 kvPersistBytes + BitVec.ofNat 64 (si * kvPersistBytes + h * persistPlaneBytes + b) =
        srcSurf + BitVec.ofNat 64 ((si + 1) * kvPersistBytes + h * persistPlaneBytes + b) := fun si h b => by
      rw [bv64_add_ofNat_eq]; congr 1
      exact congrArg (BitVec.ofNat 64) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    refine ih (s := s2) (cfgPtr := cfgPtr) (srcSurf := srcSurf + BitVec.ofNat 64 kvPersistBytes)
      (dstSurf := dstSurf + BitVec.ofNat 64 kvPrefillCacheBytes) (retPc := retPc)
      (copyBytes := copyBytes) (persistPlaneBytes := persistPlaneBytes)
      (prefillCachePlaneBytes := prefillCachePlaneBytes) (kvPersistBytes := kvPersistBytes)
      (kvPrefillCacheBytes := kvPrefillCacheBytes) (numKVHeads := numKVHeads)
      (by omega) hHeadsLt hMod8 hLe hHeadsLe (by have : remS' * kvPrefillCacheBytes ≤ (remS' + 1) * kvPrefillCacheBytes := Nat.mul_le_mul_right _ (by omega); omega)
      (fun s1' hs1' h1 hh1 i hi s2' hs2' h2 hh2 j hj => by
        rw [hShD, hShS]; exact hDisj (s1' + 1) (Nat.succ_lt_succ hs1') h1 hh1 i hi (s2' + 1) (Nat.succ_lt_succ hs2') h2 hh2 j hj)
      (by rw [hs2]; simp [hrun1]) (by rw [hs2]; rfl) (h2_mem ▸ hcode1)
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 4#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx4])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 13#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx13])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 14#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx14])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 15#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx15])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx19])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 29#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx29])
      (h2_mem ▸ hNumH1) (h2_mem ▸ hPC1)
      (fun si hsi h hh => by rw [h2_mem]; have := hShS si h 0; simp only [Nat.add_zero] at this; rw [this]; exact hf1.canRead (hcr (si + 1) (Nat.succ_lt_succ hsi) h hh))
      (fun si hsi h hh => by rw [h2_mem]; have := hShD si h 0; simp only [Nat.add_zero] at this; rw [this]; exact hf1.canWrite (hcw (si + 1) (Nat.succ_lt_succ hsi) h hh)) ?_
    intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
    refine hcont s' hrun' hpc' (hf1.trans (h2_mem ▸ hf')) ?_ ?_
      (hos'.trans (by rw [hs2]; exact hos1)) (hdev'.trans (by rw [hs2]; exact hdev1)) ?_
    · intro si hsi h hh b hb
      cases si with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add]
        have hlt0 : h * prefillCachePlaneBytes + b < kvPrefillCacheBytes := by
          have h1 : (h + 1) * prefillCachePlaneBytes ≤ numKVHeads * prefillCachePlaneBytes := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        rw [hout' _ fun si' hsi' h' hh' b' hb' => by
          rw [hShD]
          have hlt2 : (si' + 1) * kvPrefillCacheBytes + h' * prefillCachePlaneBytes + b' < (remS' + 1) * kvPrefillCacheBytes := by
            have h1 : (h' + 1) * prefillCachePlaneBytes ≤ numKVHeads * prefillCachePlaneBytes := Nat.mul_le_mul_right _ (by omega)
            have h2 : (si' + 1 + 1) * kvPrefillCacheBytes ≤ (remS' + 1) * kvPrefillCacheBytes := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; rw [Nat.add_mul, Nat.one_mul] at h2; omega
          have hge : kvPrefillCacheBytes ≤ (si' + 1) * kvPrefillCacheBytes := Nat.le_mul_of_pos_left _ (by omega)
          exact bv64_add_ne_of_lt (by omega) (by omega) (by omega), h2_mem]
        exact hvals1 h hh b hb
      | succ si' =>
        have hsi' : si' < remS' := by omega
        rw [← hShD, ← hShS, hvals' si' hsi' h hh b hb, h2_mem, hShS]
        exact hout1 _ fun h1 hh1 i hi => by
          simpa using (hDisj 0 (Nat.zero_lt_succ _) h1 hh1 i hi (si' + 1) hsi h hh b hb).symm
    · intro a ha
      rw [hout' a fun si hsi h hh b hb => by rw [hShD]; exact ha (si + 1) (Nat.succ_lt_succ hsi) h hh b hb, h2_mem]
      exact hout1 a fun h hh b hb => by simpa [Nat.zero_mul, Nat.zero_add] using ha 0 (Nat.zero_lt_succ _) h hh b hb
    · intro r hr1 hr2
      rw [hreg' r hr1 hr2, hs2]
      have hne := reg_ne_of_range hr1 hr2
      simp only [setPC_readReg64, readReg64_writeReg64_gpr,
        beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 6 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 8 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 7 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 9 (Or.inl (by omega)) (by omega)), Bool.false_eq_true, ↓reduceIte]
      exact h1_reg r (hne 0 (Or.inl (by omega)) (by omega)) (hne 1 (Or.inl (by omega)) (by omega))
        (hne 2 (Or.inl (by omega)) (by omega)) (hne 9 (Or.inl (by omega)) (by omega))
        (hne 10 (Or.inl (by omega)) (by omega)) (hne 11 (Or.inl (by omega)) (by omega))
        (hne 12 (Or.inl (by omega)) (by omega)) (hne 30 (Or.inr (by omega)) (by omega))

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
  have hMod8Tot : totalZero % 8 = 0 := by dsimp only [totalZero]; rw [Nat.mul_mod, hMod8Cache]; simp
  have h8q : 8 * (totalZero / 8) = totalZero := by omega
  refine ls_movReg 1012 (.gpr 29#5) (.gpr 30#5) retPc hrun hpc hcode hlr ?_
  refine ls_movReg 1013 .x3 .x0 (BitVec.ofNat 64 layerStart) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hx0]) ?_
  refine ls_addRegLsl 1014 .x6 .x1 .x1 0 (BitVec.ofNat 64 (2 * layerCount)) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hx1, bv64_add_self_ofNat]) ?_
  refine ls_movReg 1015 .x5 .x2 (BitVec.ofNat 64 p0) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hx2]) ?_
  refine ls_ldr64 1016 .x7 (.gpr 19#5) 0x140#64 (cfgPtr + 0x140#64) (BitVec.ofNat 64 kvPrefillCacheBytes)
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hKvPreCache.1 hKvPreCache.2.1 ?_
  refine ls_mul 1017 .x1 .x6 .x7 (BitVec.ofNat 64 totalZero) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, totalZero]; exact bv64_mul_ofNat hZeroLt) ?_
  refine ls_ldr64 1018 .x0 (.gpr 19#5) 0x118#64 (cfgPtr + 0x118#64) prefillKvScratch
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hPreScratch.1 hPreScratch.2.1 ?_
  refine ls_bl 1019 527 0xfffffffffffff850#64 (by simp [hrun]) rfl hcode ?_
  refine fn_memzero8_spec (totalZero / 8) (dst := prefillKvScratch) (retPc := pcAt 1020) (by omega)
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, h8q]) (by simp [readReg64_writeReg64_gpr])
    (by rw [h8q]; exact hcwZero) ?_
  intro s1 hrun1 hpc1 hf1 hzero1 hout1 hos1 hdev1 hreg1
  simp only [setPC_mem, writeReg64_mem] at hf1 hout1
  have hcode1 := hf1.codeLoaded hcode
  have h1_x3 : s1.cpu.readReg64 .x3 = BitVec.ofNat 64 layerStart := by
    rw [hreg1 3#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr]
  have h1_x5 : s1.cpu.readReg64 .x5 = BitVec.ofNat 64 p0 := by
    rw [hreg1 5#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr]
  have h1_x6 : s1.cpu.readReg64 .x6 = BitVec.ofNat 64 (2 * layerCount) := by
    rw [hreg1 6#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr]
  have h1_x19 : s1.cpu.readReg64 (.gpr 19#5) = cfgPtr := by
    rw [hreg1 19#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hx19]
  have h1_x26 : s1.cpu.readReg64 (.gpr 26#5) = kvSlotBase := by
    rw [hreg1 26#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hx26]
  have h1_x29 : s1.cpu.readReg64 (.gpr 29#5) = retPc := by
    rw [hreg1 29#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr]
  by_cases hp0z : p0 = 0
  · subst hp0z
    refine ls_cbz_true 1020 1054 .x5 0x88#64 hrun1 hpc1 hcode1 (by simpa using h1_x5) ?_
    refine ls_movReg 1054 (.gpr 30#5) (.gpr 29#5) retPc (by simp [hrun1]) rfl hcode1 (by simp [h1_x29]) ?_
    refine ls_ret 1055 retPc (by simp [hrun1]) rfl hcode1 (by simp [readReg64_writeReg64_gpr]) ?_
    refine hcont _ (by simp [hrun1]) rfl hf1 ?_ hos1 hdev1 ?_
    · refine ⟨fun _ _ _ _ b hb => by simp at hb, fun j hj _ => hzero1 j (by omega),
        fun a ha => hout1 a fun j hj => ha j (by omega)⟩
    · intro r hr1 hr2
      have hne := reg_ne_of_range hr1 hr2
      simp only [setPC_readReg64, readReg64_writeReg64_gpr,
        beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega)), Bool.false_eq_true, ↓reduceIte]
      rw [hreg1 r (hne 0 (Or.inl (by omega)) (by omega)) (hne 1 (Or.inl (by omega)) (by omega))]
      simp [readReg64_writeReg64_gpr,
        beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 29 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 7 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 6 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 5 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 3 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 1 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 0 (Or.inl (by omega)) (by omega))]
  · have hne0 : BitVec.ofNat 64 p0 ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hP0Lt] at this; exact hp0z this
    have hCtx1 := hCtx.of_frame hf1; have hPre1 := hPre.of_frame hf1
    have hRow1 := hRow.of_frame hf1; have hPers1 := hKvPers.of_frame hf1
    have hPreScr1 := hPreScratch.of_frame hf1; have hPP1 := hPersPlane.of_frame hf1
    have hCP1 := hCachePlane.of_frame hf1; have hNumH1 := hNumH.of_frame hf1
    have hKPC1 := hKvPreCache.of_frame hf1
    refine ls_cbz_false 1020 .x5 0x88#64 hrun1 hpc1 hcode1 (by rw [h1_x5]; exact hne0) ?_
    refine ls_ldr64 1021 .x8 (.gpr 19#5) 0x90#64 (cfgPtr + 0x90#64) (BitVec.ofNat 64 ctxLen)
      (by simp [hrun1]) rfl hcode1 (by simp [h1_x19]) hCtx1.1 hCtx1.2.1 ?_
    refine ls_ldr64 1022 .x9 (.gpr 19#5) 0x98#64 (cfgPtr + 0x98#64) (BitVec.ofNat 64 prefillLen)
      (by simp [hrun1]) rfl hcode1 (by simp [readReg64_writeReg64_gpr, h1_x19]) hPre1.1 hPre1.2.1 ?_
    refine ls_subReg 1023 .x8 .x8 .x9 (BitVec.ofNat 64 (ctxLen - prefillLen)) (by simp [hrun1]) rfl hcode1
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            show (8#5 == 31#5) = false by decide, show (8#5 == 9#5) = false by decide,
            show (9#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
          rw [bv64_sub_ofNat hPreCtx hCtxLt]) ?_
    refine ls_cmpReg 1024 .x5 .x8 (by simp [hrun1]) rfl hcode1 ?_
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
      have hCopyLt : copyBytes < 2 ^ 64 := by dsimp only [copyBytes, rows]; omega
      refine ls_ldr64 1027 .x8 (.gpr 19#5) 0x158#64 (cfgPtr + 0x158#64) (BitVec.ofNat 64 kvRowBytes)
        hMrun hMpc hMcode (by simp [hMx19]) (hMmem ▸ hRow1.1) (by rw [hMmem]; exact hRow1.2.1) ?_
      refine ls_mul 1028 .x13 .x5 .x8 (BitVec.ofNat 64 copyBytes) (by simp [hMrun]) rfl hMcode
        (by simp [readReg64_writeReg64_gpr, hMx5, copyBytes]; exact bv64_mul_ofNat hCopyLt) ?_
      refine ls_addRegLsl 1029 .x3 .x3 .x3 0 (BitVec.ofNat 64 (2 * layerStart)) (by simp [hMrun]) rfl hMcode
        (by simp [readReg64_writeReg64_gpr, hMx3, bv64_add_self_ofNat]) ?_
      refine ls_ldr64 1030 .x4 (.gpr 19#5) 0x138#64 (cfgPtr + 0x138#64) (BitVec.ofNat 64 kvPersistBytes)
        (by simp [hMrun]) rfl hMcode (by simp [readReg64_writeReg64_gpr, hMx19])
        (hMmem ▸ hPers1.1) (by simp only [setPC_mem, writeReg64_mem, hMmem]; exact hPers1.2.1) ?_
      refine ls_mul 1031 .x8 .x3 .x4 (BitVec.ofNat 64 ((2 * layerStart) * kvPersistBytes)) (by simp [hMrun]) rfl hMcode
        (by simp [readReg64_writeReg64_gpr]; exact bv64_mul_ofNat hSrcMul) ?_
      refine ls_addRegLsl 1032 .x8 .x8 (.gpr 26#5) 0 srcSurf (by simp [hMrun]) rfl hMcode
        (by simp [readReg64_writeReg64_gpr, hMx26, srcSurf, BitVec.add_comm]) ?_
      refine ls_ldr64 1033 .x7 (.gpr 19#5) 0x118#64 (cfgPtr + 0x118#64) prefillKvScratch
        (by simp [hMrun]) rfl hMcode (by simp [readReg64_writeReg64_gpr, hMx19])
        (hMmem ▸ hPreScr1.1) (by simp only [setPC_mem, writeReg64_mem, hMmem]; exact hPreScr1.2.1) ?_
      refine ls_ldr64 1034 .x14 (.gpr 19#5) 0x1e0#64 (cfgPtr + 0x1e0#64) (BitVec.ofNat 64 persistPlaneBytes)
        (by simp [hMrun]) rfl hMcode (by simp [readReg64_writeReg64_gpr, hMx19])
        (hMmem ▸ hPP1.1) (by simp only [setPC_mem, writeReg64_mem, hMmem]; exact hPP1.2.1) ?_
      refine ls_ldr64 1035 .x15 (.gpr 19#5) 0x1e8#64 (cfgPtr + 0x1e8#64) (BitVec.ofNat 64 prefillCachePlaneBytes)
        (by simp [hMrun]) rfl hMcode (by simp [readReg64_writeReg64_gpr, hMx19])
        (hMmem ▸ hCP1.1) (by simp only [setPC_mem, writeReg64_mem, hMmem]; exact hCP1.2.1) ?_
      have hltCell : ∀ si < 2 * layerCount, ∀ h < numKVHeads, ∀ b < copyBytes,
          si * kvPrefillCacheBytes + h * prefillCachePlaneBytes + b < totalZero := fun si hsi h hh b hb => by
        have h1 : (h + 1) * prefillCachePlaneBytes ≤ numKVHeads * prefillCachePlaneBytes := Nat.mul_le_mul_right _ (by omega)
        have h2 : (si + 1) * kvPrefillCacheBytes ≤ (2 * layerCount) * kvPrefillCacheBytes := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1 h2; dsimp only [totalZero, copyBytes, rows] at *; omega
      apply srv_with_state; intro s2 hs2
      have h2_mem : s2.cpu.mem = s1.cpu.mem := by rw [hs2]; exact hMmem
      refine copy_kv_pre_surf_spec (2 * layerCount) (s := s2) (cfgPtr := cfgPtr) (srcSurf := srcSurf)
        (dstSurf := prefillKvScratch) (retPc := retPc) (copyBytes := copyBytes)
        (persistPlaneBytes := persistPlaneBytes) (prefillCachePlaneBytes := prefillCachePlaneBytes)
        (kvPersistBytes := kvPersistBytes) (kvPrefillCacheBytes := kvPrefillCacheBytes) (numKVHeads := numKVHeads)
        hSurfsLt hHeadsLt (by dsimp only [copyBytes]; rw [Nat.mul_mod, hMod8Row]; simp) hCopyFit hHeadsLe hZeroLt
        (fun s1' hs1' h1 hh1 i hi s2' hs2' h2 hh2 j hj =>
          hDisj _ (hltCell s1' hs1' h1 hh1 i hi) s2' hs2' h2 hh2 j hj)
        (by rw [hs2]; simp [hMrun]) (by rw [hs2]; rfl) (h2_mem ▸ hcode1)
        (by rw [hs2]; simp [readReg64_writeReg64_gpr]) (by rw [hs2]; simp [readReg64_writeReg64_gpr, hMx6])
        (by rw [hs2]; simp [readReg64_writeReg64_gpr]) (by rw [hs2]; simp [readReg64_writeReg64_gpr])
        (by rw [hs2]; simp [readReg64_writeReg64_gpr]) (by rw [hs2]; simp [readReg64_writeReg64_gpr])
        (by rw [hs2]; simp [readReg64_writeReg64_gpr]) (by rw [hs2]; simp [readReg64_writeReg64_gpr, hMx19])
        (by rw [hs2]; simp [readReg64_writeReg64_gpr, hMx29]) (h2_mem ▸ hNumH1) (h2_mem ▸ hKPC1)
        (fun si hsi h hh => by rw [h2_mem]; exact hf1.canRead (hcrSrc hp0z si hsi h hh))
        (fun si hsi h hh => by
          rw [h2_mem]
          have h1 : (h + 1) * prefillCachePlaneBytes ≤ numKVHeads * prefillCachePlaneBytes := Nat.mul_le_mul_right _ (by omega)
          have h2 : (si + 1) * kvPrefillCacheBytes ≤ (2 * layerCount) * kvPrefillCacheBytes := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1 h2
          exact hf1.canWrite (canWrite_sub hcwZero (by dsimp only [copyBytes, rows]; omega))) ?_
      intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
      refine hcont s' hrun' hpc' (hf1.trans (h2_mem ▸ hf')) ?_
        (hos'.trans (by rw [hs2]; exact hMos.trans hos1)) (hdev'.trans (by rw [hs2]; exact hMdev.trans hdev1)) ?_
      · refine ⟨fun si hsi h hh b hb => ?_, fun j hj hnot => ?_, fun a ha => ?_⟩
        · rw [hvals' si hsi h hh b hb, h2_mem]
          exact hout1 _ fun j hj => (hDisj j (by omega) si hsi h hh b hb).symm
        · rw [hout' _ fun si hsi h hh b hb => bv64_add_ne_of_lt (by omega) (by have := hltCell si hsi h hh b hb; omega) (hnot si hsi h hh b hb), h2_mem]
          exact hzero1 j (by omega)
        · rw [hout' a fun si hsi h hh b hb => ha _ (hltCell si hsi h hh b hb), h2_mem]
          exact hout1 a fun j hj => ha j (by omega)
      · intro r hr1 hr2
        rw [hreg' r hr1 hr2, hs2]
        have hne := reg_ne_of_range hr1 hr2
        simp [readReg64_writeReg64_gpr,
          beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
          beq_false_of_ne (hne 15 (Or.inl (by omega)) (by omega)),
          beq_false_of_ne (hne 14 (Or.inl (by omega)) (by omega)),
          beq_false_of_ne (hne 7 (Or.inl (by omega)) (by omega)),
          beq_false_of_ne (hne 8 (Or.inl (by omega)) (by omega)),
          beq_false_of_ne (hne 4 (Or.inl (by omega)) (by omega)),
          beq_false_of_ne (hne 3 (Or.inl (by omega)) (by omega)),
          beq_false_of_ne (hne 13 (Or.inl (by omega)) (by omega)), hMreg r hr1 hr2]
    have hPreReg : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
        s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => by
      have hne := reg_ne_of_range hr1 hr2
      rw [hreg1 r (hne 0 (Or.inl (by omega)) (by omega)) (hne 1 (Or.inl (by omega)) (by omega))]
      simp [readReg64_writeReg64_gpr,
        beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 29 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 7 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 6 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 5 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 3 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 1 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 0 (Or.inl (by omega)) (by omega))]
    by_cases hLs : p0 ≤ ctxLen - prefillLen
    · have hRowsEq : rows = p0 := Nat.min_eq_left hLs
      have hCondT : ConditionHolds .LS (AddWithCarry64 (BitVec.ofNat 64 p0)
          (~~~(BitVec.ofNat 64 (ctxLen - prefillLen))) true).2 = true := by
        rw [condHolds_ls_after_cmp64, decide_eq_true_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hP0Lt, Nat.mod_eq_of_lt (by omega)]; exact hLs
      refine ls_bCond_true 1025 1027 .LS 0x8#64 (by simp [hrun1]) rfl hcode1
        (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
              show (5#5 == 31#5) = false by decide, show (5#5 == 8#5) = false by decide,
              show (5#5 == 9#5) = false by decide, show (8#5 == 31#5) = false by decide,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, h1_x5]; exact hCondT) ?_
      refine hAfterMin _ (by simp [hrun1]) rfl rfl rfl rfl
        (by simp [readReg64_writeReg64_gpr, h1_x3]) (by simp [readReg64_writeReg64_gpr, h1_x5, hRowsEq])
        (by simp [readReg64_writeReg64_gpr, h1_x6]) (by simp [readReg64_writeReg64_gpr, h1_x19])
        (by simp [readReg64_writeReg64_gpr, h1_x26]) (by simp [readReg64_writeReg64_gpr, h1_x29]) ?_
      intro r hr1 hr2; have hne := reg_ne_of_range hr1 hr2
      simp [readReg64_writeReg64_gpr,
        beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 8 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 9 (Or.inl (by omega)) (by omega)), hPreReg r hr1 hr2]
    · have hRowsEq : rows = ctxLen - prefillLen := Nat.min_eq_right (by omega)
      have hCondF : ConditionHolds .LS (AddWithCarry64 (BitVec.ofNat 64 p0)
          (~~~(BitVec.ofNat 64 (ctxLen - prefillLen))) true).2 = false := by
        rw [condHolds_ls_after_cmp64, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hP0Lt, Nat.mod_eq_of_lt (by omega)]; exact hLs
      refine ls_bCond_false 1025 .LS 0x8#64 (by simp [hrun1]) rfl hcode1
        (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
              show (5#5 == 31#5) = false by decide, show (5#5 == 8#5) = false by decide,
              show (5#5 == 9#5) = false by decide, show (8#5 == 31#5) = false by decide,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, h1_x5]; exact hCondF) ?_
      refine ls_movReg 1026 .x5 .x8 (BitVec.ofNat 64 rows) (by simp [hrun1]) rfl hcode1
        (by simp [readReg64_writeReg64_gpr, hRowsEq]) ?_
      refine hAfterMin _ (by simp [hrun1]) rfl rfl rfl rfl
        (by simp [readReg64_writeReg64_gpr, h1_x3]) (by simp [readReg64_writeReg64_gpr])
        (by simp [readReg64_writeReg64_gpr, h1_x6]) (by simp [readReg64_writeReg64_gpr, h1_x19])
        (by simp [readReg64_writeReg64_gpr, h1_x26]) (by simp [readReg64_writeReg64_gpr, h1_x29]) ?_
      intro r hr1 hr2; have hne := reg_ne_of_range hr1 hr2
      simp [readReg64_writeReg64_gpr,
        beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 5 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 8 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 9 (Or.inl (by omega)) (by omega)), hPreReg r hr1 hr2]


end Vane.Proofs.Elf.LlmHostOps
