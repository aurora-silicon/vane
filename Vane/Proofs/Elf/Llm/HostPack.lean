module

public import Vane.Proofs.Elf.Llm.HostPackHelpers
import all Vane.Proofs.Elf.Llm.StepRules
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.Server.Inv

public section

/-!
# Host RoPE Packing (`Vane.Proofs.Elf.LlmHostPack`)

`fn_pack_rope_decode_spec` and `fn_pack_rope_prefill_spec`, plus temporary
cross-branch compatibility re-exports of `LlmHostPackHelpers` and
`LlmHostPackEmbed` for untouched downstream files.
-/

namespace Vane.Proofs.Elf.LlmHostPack

open Arm64
open Vane.Elf
open Vane.Spec
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.StepRules

-- ============================================================================
-- 4. `fn_pack_rope_decode` (`pcAt 809..840`)
-- ============================================================================

private theorem pack_rope_dec_loop_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (rem : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {cosSrc sinSrc cosDst sinDst retPc : BitVec 64},
      64 * rem < 2 ^ 64 →
      (∀ i < rem, ∀ k < 2, ∀ j < rem, ∀ b < 2,
        cosDst + BitVec.ofNat 64 (64 * i + k) ≠ sinDst + BitVec.ofNat 64 (64 * j + b)) →
      (∀ i < rem, ∀ k < 2, ∀ j < rem, ∀ b < 2,
        cosSrc + BitVec.ofNat 64 (2 * i + k) ≠ cosDst + BitVec.ofNat 64 (64 * j + b) ∧
        cosSrc + BitVec.ofNat 64 (2 * i + k) ≠ sinDst + BitVec.ofNat 64 (64 * j + b) ∧
        sinSrc + BitVec.ofNat 64 (2 * i + k) ≠ cosDst + BitVec.ofNat 64 (64 * j + b) ∧
        sinSrc + BitVec.ofNat 64 (2 * i + k) ≠ sinDst + BitVec.ofNat 64 (64 * j + b)) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 828 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x4 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 .x6 = cosSrc →
      s.cpu.readReg64 .x7 = sinSrc →
      s.cpu.readReg64 .x10 = cosDst →
      s.cpu.readReg64 .x11 = sinDst →
      s.cpu.readReg64 (.gpr 29#5) = retPc →
      s.cpu.mem.canRead cosSrc (2 * rem) = true →
      s.cpu.mem.canRead sinSrc (2 * rem) = true →
      s.cpu.mem.canWrite cosDst (64 * rem) = true →
      s.cpu.mem.canWrite sinDst (64 * rem) = true →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = retPc →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ j < rem,
          s'.cpu.mem.read16 (cosDst + BitVec.ofNat 64 (64 * j)) = s.cpu.mem.read16 (cosSrc + BitVec.ofNat 64 (2 * j)) ∧
          s'.cpu.mem.read16 (sinDst + BitVec.ofNat 64 (64 * j)) = s.cpu.mem.read16 (sinSrc + BitVec.ofNat 64 (2 * j))) →
        (∀ a,
          (∀ j < rem, ∀ k < 2, a ≠ cosDst + BitVec.ofNat 64 (64 * j + k)) →
          (∀ j < rem, ∀ k < 2, a ≠ sinDst + BitVec.ofNat 64 (64 * j + k)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction rem with
  | zero =>
    intro s tr cosSrc sinSrc cosDst sinDst retPc _ _ _ hrun hpc hcode hx4 _ _ _ _ hx29 _ _ _ _ hcont
    refine ls_cbz_true 828 839 .x4 0x2c#64 hrun hpc hcode (by simpa using hx4) ?_
    refine ls_movReg 839 (.gpr 30#5) (.gpr 29#5) retPc (by simp [hrun]) rfl hcode (by simp [hx29]) ?_
    refine ls_ret 840 retPc (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr]) ?_
    refine hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun _ h => by omega) (fun _ _ _ => rfl) rfl rfl ?_
    intro r hr1 hr2
    have hne := reg_ne_of_range hr1 hr2
    simp [readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega))]
  | succ rem' ih =>
    intro s tr cosSrc sinSrc cosDst sinDst retPc h64Lt hDisjCS hDisjSrc hrun hpc hcode
      hx4 hx6 hx7 hx10 hx11 hx29 hcrC hcrS hcwC hcwS hcont
    have hne0 : BitVec.ofNat 64 (rem' + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64)] at this; omega
    have hcrCSp : s.cpu.mem.canRead cosSrc 2 = true ∧ s.cpu.mem.canRead (cosSrc + 2#64) (2 * rem') = true := by
      have h := canRead_split_add (a := 2) (b := 2 * rem') (by simpa [Nat.mul_add, Nat.add_comm] using hcrC)
      exact ⟨h.1, by simpa using h.2⟩
    have hcrSSp : s.cpu.mem.canRead sinSrc 2 = true ∧ s.cpu.mem.canRead (sinSrc + 2#64) (2 * rem') = true := by
      have h := canRead_split_add (a := 2) (b := 2 * rem') (by simpa [Nat.mul_add, Nat.add_comm] using hcrS)
      exact ⟨h.1, by simpa using h.2⟩
    have hcwCSp : s.cpu.mem.canWrite cosDst 2 = true ∧ s.cpu.mem.canWrite (cosDst + 64#64) (64 * rem') = true := by
      have h1 := canWrite_split_add (a := 64) (b := 64 * rem') (by simpa [Nat.mul_add, Nat.add_comm] using hcwC)
      exact ⟨(canWrite_split_add (a := 2) (b := 62) (by simpa using h1.1)).1, by simpa using h1.2⟩
    have hcwSSp : s.cpu.mem.canWrite sinDst 2 = true ∧ s.cpu.mem.canWrite (sinDst + 64#64) (64 * rem') = true := by
      have h1 := canWrite_split_add (a := 64) (b := 64 * rem') (by simpa [Nat.mul_add, Nat.add_comm] using hcwS)
      exact ⟨(canWrite_split_add (a := 2) (b := 62) (by simpa using h1.1)).1, by simpa using h1.2⟩
    let uc := s.cpu.mem.read16 cosSrc
    let us := s.cpu.mem.read16 sinSrc
    refine ls_cbz_false 828 .x4 0x2c#64 hrun hpc hcode (by rw [hx4]; exact hne0) ?_
    refine ls_ldrh 829 .x12 .x6 0#64 cosSrc uc (by simp [hrun]) rfl hcode (by simp [hx6]) hcrCSp.1 rfl ?_
    refine ls_strh 830 .x12 .x10 0#64 cosDst uc (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx10]) (by simp [readReg64_writeReg64_gpr]) hcwCSp.1 ?_
    have hf1 := memFramePreserved_write16 (m := s.cpu.mem) (addr := cosDst) uc hcwCSp.1
    have hcode1 := hf1.codeLoaded hcode
    have hSinRead : (s.cpu.mem.write16 cosDst uc).read16 sinSrc = us :=
      read16_write16_ne_range s.cpu.mem uc fun k hk b hb => by
        simpa using (hDisjSrc 0 (Nat.zero_lt_succ _) k hk 0 (Nat.zero_lt_succ _) b hb).2.2.1
    refine ls_ldrh 831 .x12 .x7 0#64 sinSrc us (by simp [hrun]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr, hx7]) (hf1.canRead hcrSSp.1) hSinRead ?_
    refine ls_strh 832 .x12 .x11 0#64 sinDst us (by simp [hrun]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr, hx11]) (by simp [readReg64_writeReg64_gpr]) (hf1.canWrite hcwSSp.1) ?_
    have hf2 := memFramePreserved_write16 (m := s.cpu.mem.write16 cosDst uc) (addr := sinDst) us (hf1.canWrite hcwSSp.1)
    have hf12 := hf1.trans hf2
    have hcode2 := hf2.codeLoaded hcode1
    refine ls_addImm 833 .x6 .x6 2#12 false (cosSrc + 2#64) (by simp [hrun]) rfl hcode2
      (by simp [readReg64_writeReg64_gpr, hx6]) ?_
    refine ls_addImm 834 .x7 .x7 2#12 false (sinSrc + 2#64) (by simp [hrun]) rfl hcode2
      (by simp [readReg64_writeReg64_gpr, hx7]) ?_
    refine ls_addImm 835 .x10 .x10 64#12 false (cosDst + 64#64) (by simp [hrun]) rfl hcode2
      (by simp [readReg64_writeReg64_gpr, hx10]) ?_
    refine ls_addImm 836 .x11 .x11 64#12 false (sinDst + 64#64) (by simp [hrun]) rfl hcode2
      (by simp [readReg64_writeReg64_gpr, hx11]) ?_
    refine ls_subImm 837 .x4 .x4 1#12 false (BitVec.ofNat 64 rem') (by simp [hrun]) rfl hcode2
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr, setMem_readReg64,
            show (4#5 == 31#5) = false by decide, show (4#5 == 11#5) = false by decide,
            show (4#5 == 10#5) = false by decide, show (4#5 == 7#5) = false by decide,
            show (4#5 == 6#5) = false by decide, show (4#5 == 12#5) = false by decide,
            Bool.false_eq_true, ↓reduceIte, hx4,
            show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
          rw [bv64_sub_ofNat (by omega) (by omega)]; congr 1) ?_
    refine ls_b 838 828 0xffffffffffffffd8#64 (by simp [hrun]) rfl hcode2 ?_
    apply srv_with_state; intro s1 hs1
    have h1_mem : s1.cpu.mem = (s.cpu.mem.write16 cosDst uc).write16 sinDst us := by rw [hs1]; rfl
    have hShift64 : ∀ (p : BitVec 64) (j b : Nat),
        p + 64#64 + BitVec.ofNat 64 (64 * j + b) = p + BitVec.ofNat 64 (64 * (j + 1) + b) := fun p j b => by
      rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, bv64_add_ofNat_eq]
      congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
    have hShift2 : ∀ (p : BitVec 64) (i k : Nat),
        p + 2#64 + BitVec.ofNat 64 (2 * i + k) = p + BitVec.ofNat 64 (2 * (i + 1) + k) := fun p i k => by
      rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_add_ofNat_eq]
      congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
    refine ih (s := s1) (cosSrc := cosSrc + 2#64) (sinSrc := sinSrc + 2#64)
      (cosDst := cosDst + 64#64) (sinDst := sinDst + 64#64) (retPc := retPc) (by omega)
      (fun i hi k hk j hj b hb => by
        rw [hShift64, hShift64]; exact hDisjCS (i + 1) (Nat.succ_lt_succ hi) k hk (j + 1) (Nat.succ_lt_succ hj) b hb)
      (fun i hi k hk j hj b hb => by
        rw [hShift2, hShift2, hShift64, hShift64]
        exact hDisjSrc (i + 1) (Nat.succ_lt_succ hi) k hk (j + 1) (Nat.succ_lt_succ hj) b hb)
      (by rw [hs1]; simp [hrun]) (by rw [hs1]; rfl) (h1_mem ▸ hcode2)
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx29])
      (by rw [h1_mem]; exact hf12.canRead hcrCSp.2)
      (by rw [h1_mem]; exact hf12.canRead hcrSSp.2)
      (by rw [h1_mem]; exact hf12.canWrite hcwCSp.2)
      (by rw [h1_mem]; exact hf12.canWrite hcwSSp.2) ?_
    intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
    refine hcont s' hrun' hpc' (hf12.trans (h1_mem ▸ hf')) ?_ ?_
      (hos'.trans (by rw [hs1]; rfl)) (hdev'.trans (by rw [hs1])) ?_
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.mul_zero, BitVec.add_zero]
        constructor
        · have heq := read16_eq_of_read8 (m1 := s'.cpu.mem) (m2 := s1.cpu.mem) (addr := cosDst) fun k hk =>
            hout' _ (fun i hi b hb => by rw [hShift64]; exact bv64_add_ne_of_lt (by omega) (by omega) (by omega))
              (fun i hi b hb => by rw [hShift64]; simpa using hDisjCS 0 (Nat.zero_lt_succ _) k hk (i + 1) (Nat.succ_lt_succ hi) b hb)
          rw [heq, h1_mem, read16_write16_ne_range _ _ (fun k hk b hb => by simpa using hDisjCS 0 (Nat.zero_lt_succ _) k hk 0 (Nat.zero_lt_succ _) b hb),
              read16_write16_self]
        · have heq := read16_eq_of_read8 (m1 := s'.cpu.mem) (m2 := s1.cpu.mem) (addr := sinDst) fun k hk =>
            hout' _ (fun i hi b hb => by rw [hShift64]; simpa using (hDisjCS (i + 1) (Nat.succ_lt_succ hi) b hb 0 (Nat.zero_lt_succ _) k hk).symm)
              (fun i hi b hb => by rw [hShift64]; exact bv64_add_ne_of_lt (by omega) (by omega) (by omega))
          rw [heq, h1_mem, read16_write16_self]
      | succ j' =>
        have hj' : j' < rem' := by omega
        rcases hvals' j' hj' with ⟨hvC, hvS⟩
        have hcD : cosDst + BitVec.ofNat 64 (64 * (j' + 1)) = cosDst + 64#64 + BitVec.ofNat 64 (64 * j') := by
          simpa [Nat.add_zero] using (hShift64 cosDst j' 0).symm
        have hsD : sinDst + BitVec.ofNat 64 (64 * (j' + 1)) = sinDst + 64#64 + BitVec.ofNat 64 (64 * j') := by
          simpa [Nat.add_zero] using (hShift64 sinDst j' 0).symm
        have hcS : cosSrc + BitVec.ofNat 64 (2 * (j' + 1)) = cosSrc + 2#64 + BitVec.ofNat 64 (2 * j') := by
          simpa [Nat.add_zero] using (hShift2 cosSrc j' 0).symm
        have hsS : sinSrc + BitVec.ofNat 64 (2 * (j' + 1)) = sinSrc + 2#64 + BitVec.ofNat 64 (2 * j') := by
          simpa [Nat.add_zero] using (hShift2 sinSrc j' 0).symm
        constructor
        · rw [hcD, hvC, ← hcS, h1_mem]
          rw [read16_write16_ne_range _ _ (fun k hk b hb => by rw [bv64_add_ofNat_eq]; simpa using (hDisjSrc (j' + 1) hj k hk 0 (Nat.zero_lt_succ _) b hb).2.1),
              read16_write16_ne_range _ _ (fun k hk b hb => by rw [bv64_add_ofNat_eq]; simpa using (hDisjSrc (j' + 1) hj k hk 0 (Nat.zero_lt_succ _) b hb).1)]
        · rw [hsD, hvS, ← hsS, h1_mem]
          rw [read16_write16_ne_range _ _ (fun k hk b hb => by rw [bv64_add_ofNat_eq]; simpa using (hDisjSrc (j' + 1) hj k hk 0 (Nat.zero_lt_succ _) b hb).2.2.2),
              read16_write16_ne_range _ _ (fun k hk b hb => by rw [bv64_add_ofNat_eq]; simpa using (hDisjSrc (j' + 1) hj k hk 0 (Nat.zero_lt_succ _) b hb).2.2.1)]
    · intro a haC haS
      rw [hout' a (fun j hj k hk => by rw [hShift64]; exact haC (j + 1) (Nat.succ_lt_succ hj) k hk)
            (fun j hj k hk => by rw [hShift64]; exact haS (j + 1) (Nat.succ_lt_succ hj) k hk), h1_mem,
          read8_write16_ne _ _ (fun b hb => by simpa using haS 0 (Nat.zero_lt_succ _) b hb),
          read8_write16_ne _ _ (fun b hb => by simpa using haC 0 (Nat.zero_lt_succ _) b hb)]
    · intro r hr1 hr2
      rw [hreg' r hr1 hr2, hs1]
      have hne := reg_ne_of_range hr1 hr2
      simp [readReg64_writeReg64_gpr,
        beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 4 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 11 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 10 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 7 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 6 (Or.inl (by omega)) (by omega)),
        beq_false_of_ne (hne 12 (Or.inl (by omega)) (by omega))]

/-- Exact specification of `fn_pack_rope_decode` (`pcAt 809`): zeroes `64 * halfHeadDim` bytes
    in both `cosScratch` and `sinScratch`, then scatters `halfHeadDim` halfwords for `pos` at 64 B stride. -/
theorem fn_pack_rope_decode_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    {cfgPtr weightsBase cosScratch sinScratch retPc : BitVec 64}
    {pos halfHeadDim cosRelOff sinRelOff : Nat}
    (h64Lt : 64 * halfHeadDim < 2 ^ 64)
    (hPosMul : 2 * (pos * halfHeadDim) < 2 ^ 64)
    (hDisjCS : ∀ i < 64 * halfHeadDim, ∀ j < 64 * halfHeadDim,
      cosScratch + BitVec.ofNat 64 i ≠ sinScratch + BitVec.ofNat 64 j)
    (hDisjSrc : ∀ i < halfHeadDim, ∀ k < 2, ∀ j < 64 * halfHeadDim,
      weightsBase + BitVec.ofNat 64 cosRelOff + BitVec.ofNat 64 (2 * (pos * halfHeadDim) + (2 * i + k)) ≠
        cosScratch + BitVec.ofNat 64 j ∧
      weightsBase + BitVec.ofNat 64 cosRelOff + BitVec.ofNat 64 (2 * (pos * halfHeadDim) + (2 * i + k)) ≠
        sinScratch + BitVec.ofNat 64 j ∧
      weightsBase + BitVec.ofNat 64 sinRelOff + BitVec.ofNat 64 (2 * (pos * halfHeadDim) + (2 * i + k)) ≠
        cosScratch + BitVec.ofNat 64 j ∧
      weightsBase + BitVec.ofNat 64 sinRelOff + BitVec.ofNat 64 (2 * (pos * halfHeadDim) + (2 * i + k)) ≠
        sinScratch + BitVec.ofNat 64 j)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 809)
    (hcode : LlmCodeLoaded s.cpu.mem)
    (hx0 : s.cpu.readReg64 .x0 = BitVec.ofNat 64 pos)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = cfgPtr)
    (hx22 : s.cpu.readReg64 (.gpr 22#5) = weightsBase)
    (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hCosDst : FrozenRead64 s.cpu.mem (cfgPtr + 0xf8#64) cosScratch)
    (hSinDst : FrozenRead64 s.cpu.mem (cfgPtr + 0x100#64) sinScratch)
    (hRopeBytes : FrozenRead64 s.cpu.mem (cfgPtr + 0x1b0#64) (BitVec.ofNat 64 (64 * halfHeadDim)))
    (hHhd : FrozenRead64 s.cpu.mem (cfgPtr + 0xc0#64) (BitVec.ofNat 64 halfHeadDim))
    (hCosOff : FrozenRead64 s.cpu.mem (cfgPtr + 0xd8#64) (BitVec.ofNat 64 cosRelOff))
    (hSinOff : FrozenRead64 s.cpu.mem (cfgPtr + 0xe0#64) (BitVec.ofNat 64 sinRelOff))
    (hcrCos : s.cpu.mem.canRead (weightsBase + BitVec.ofNat 64 cosRelOff + BitVec.ofNat 64 (2 * (pos * halfHeadDim))) (2 * halfHeadDim) = true)
    (hcrSin : s.cpu.mem.canRead (weightsBase + BitVec.ofNat 64 sinRelOff + BitVec.ofNat 64 (2 * (pos * halfHeadDim))) (2 * halfHeadDim) = true)
    (hcwCos : s.cpu.mem.canWrite cosScratch (64 * halfHeadDim) = true)
    (hcwSin : s.cpu.mem.canWrite sinScratch (64 * halfHeadDim) = true)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = retPc →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      (∀ j < halfHeadDim,
        s'.cpu.mem.read16 (cosScratch + BitVec.ofNat 64 (64 * j)) =
          s.cpu.mem.read16 (weightsBase + BitVec.ofNat 64 cosRelOff + BitVec.ofNat 64 (2 * (pos * halfHeadDim) + 2 * j)) ∧
        s'.cpu.mem.read16 (sinScratch + BitVec.ofNat 64 (64 * j)) =
          s.cpu.mem.read16 (weightsBase + BitVec.ofNat 64 sinRelOff + BitVec.ofNat 64 (2 * (pos * halfHeadDim) + 2 * j))) →
      (∀ j < halfHeadDim, ∀ b, 2 ≤ b → b < 64 →
        s'.cpu.mem.read8 (cosScratch + BitVec.ofNat 64 (64 * j + b)) = 0#8 ∧
        s'.cpu.mem.read8 (sinScratch + BitVec.ofNat 64 (64 * j + b)) = 0#8) →
      (∀ a,
        (∀ j < 64 * halfHeadDim, a ≠ cosScratch + BitVec.ofNat 64 j) →
        (∀ j < 64 * halfHeadDim, a ≠ sinScratch + BitVec.ofNat 64 j) →
        s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  let byteOff := 2 * (pos * halfHeadDim)
  let cosSrc := weightsBase + BitVec.ofNat 64 cosRelOff + BitVec.ofNat 64 byteOff
  let sinSrc := weightsBase + BitVec.ofNat 64 sinRelOff + BitVec.ofNat 64 byteOff
  have h8q : 8 * (8 * halfHeadDim) = 64 * halfHeadDim := by omega
  refine ls_movReg 809 (.gpr 29#5) (.gpr 30#5) retPc hrun hpc hcode hlr ?_
  refine ls_movReg 810 .x3 .x0 (BitVec.ofNat 64 pos) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hx0]) ?_
  refine ls_ldr64 811 .x0 (.gpr 19#5) 0xf8#64 (cfgPtr + 0xf8#64) cosScratch
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hCosDst.1 hCosDst.2.1 ?_
  refine ls_ldr64 812 .x1 (.gpr 19#5) 0x1b0#64 (cfgPtr + 0x1b0#64) (BitVec.ofNat 64 (64 * halfHeadDim))
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hRopeBytes.1 hRopeBytes.2.1 ?_
  refine ls_bl 813 527 0xfffffffffffffb88#64 (by simp [hrun]) rfl hcode ?_
  refine fn_memzero8_spec (8 * halfHeadDim) (dst := cosScratch) (retPc := pcAt 814) (by omega)
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, h8q]) (by simp [readReg64_writeReg64_gpr])
    (by rw [h8q]; exact hcwCos) ?_
  intro s1 hrun1 hpc1 hf1 hzeroC houtC hos1 hdev1 hreg1
  simp only [setPC_mem, writeReg64_mem] at hf1 houtC
  have hcode1 := hf1.codeLoaded hcode
  have hSinDst1 := hSinDst.of_frame hf1; have hRB1 := hRopeBytes.of_frame hf1
  have h1_x19 : s1.cpu.readReg64 (.gpr 19#5) = cfgPtr := by
    rw [hreg1 19#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hx19]
  refine ls_ldr64 814 .x0 (.gpr 19#5) 0x100#64 (cfgPtr + 0x100#64) sinScratch
    hrun1 hpc1 hcode1 (by simp [h1_x19]) hSinDst1.1 hSinDst1.2.1 ?_
  refine ls_ldr64 815 .x1 (.gpr 19#5) 0x1b0#64 (cfgPtr + 0x1b0#64) (BitVec.ofNat 64 (64 * halfHeadDim))
    (by simp [hrun1]) rfl hcode1 (by simp [readReg64_writeReg64_gpr, h1_x19]) hRB1.1 hRB1.2.1 ?_
  refine ls_bl 816 527 0xfffffffffffffb7c#64 (by simp [hrun1]) rfl hcode1 ?_
  refine fn_memzero8_spec (8 * halfHeadDim) (dst := sinScratch) (retPc := pcAt 817) (by omega)
    (by simp [hrun1]) rfl hcode1 (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, h8q]) (by simp [readReg64_writeReg64_gpr])
    (by rw [h8q]; exact hf1.canWrite hcwSin) ?_
  intro s2 hrun2 hpc2 hf2 hzeroS houtS hos2 hdev2 hreg2
  simp only [setPC_mem, writeReg64_mem] at hf2 houtS
  have hf12 := hf1.trans hf2; have hcode2 := hf2.codeLoaded hcode1
  have hHhd2 := hHhd.of_frame hf12; have hCosOff2 := hCosOff.of_frame hf12; have hSinOff2 := hSinOff.of_frame hf12
  have hCosDst2 := hCosDst.of_frame hf12; have hSinDst2 := hSinDst.of_frame hf12
  have h2_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 30#5 →
      s2.cpu.readReg64 (.gpr r) = s1.cpu.readReg64 (.gpr r) := fun r h0 h1 h30 => by
    rw [hreg2 r h0 h1]
    by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h30]
  have h2_x3 : s2.cpu.readReg64 .x3 = BitVec.ofNat 64 pos := by
    rw [h2_reg 3#5 (by decide) (by decide) (by decide), hreg1 3#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr]
  have h2_x19 : s2.cpu.readReg64 (.gpr 19#5) = cfgPtr := by
    rw [h2_reg 19#5 (by decide) (by decide) (by decide), h1_x19]
  have h2_x22 : s2.cpu.readReg64 (.gpr 22#5) = weightsBase := by
    rw [h2_reg 22#5 (by decide) (by decide) (by decide), hreg1 22#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hx22]
  have h2_x29 : s2.cpu.readReg64 (.gpr 29#5) = retPc := by
    rw [h2_reg 29#5 (by decide) (by decide) (by decide), hreg1 29#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr]
  refine ls_ldr64 817 .x4 (.gpr 19#5) 0xc0#64 (cfgPtr + 0xc0#64) (BitVec.ofNat 64 halfHeadDim)
    hrun2 hpc2 hcode2 (by simp [h2_x19]) hHhd2.1 hHhd2.2.1 ?_
  refine ls_mul 818 .x5 .x3 .x4 (BitVec.ofNat 64 (pos * halfHeadDim)) (by simp [hrun2]) rfl hcode2
    (by simp [readReg64_writeReg64_gpr, h2_x3]; exact bv64_mul_ofNat (by omega)) ?_
  refine ls_addRegLsl 819 .x5 .x5 .x5 0 (BitVec.ofNat 64 byteOff) (by simp [hrun2]) rfl hcode2
    (by simp [readReg64_writeReg64_gpr, byteOff, bv64_add_self_ofNat]) ?_
  refine ls_ldr64 820 .x6 (.gpr 19#5) 0xd8#64 (cfgPtr + 0xd8#64) (BitVec.ofNat 64 cosRelOff)
    (by simp [hrun2]) rfl hcode2 (by simp [readReg64_writeReg64_gpr, h2_x19]) hCosOff2.1 hCosOff2.2.1 ?_
  refine ls_addRegLsl 821 .x6 .x6 (.gpr 22#5) 0 (weightsBase + BitVec.ofNat 64 cosRelOff) (by simp [hrun2]) rfl hcode2
    (by simp [readReg64_writeReg64_gpr, h2_x22, BitVec.add_comm]) ?_
  refine ls_addRegLsl 822 .x6 .x6 .x5 0 cosSrc (by simp [hrun2]) rfl hcode2
    (by simp [readReg64_writeReg64_gpr, cosSrc]) ?_
  refine ls_ldr64 823 .x7 (.gpr 19#5) 0xe0#64 (cfgPtr + 0xe0#64) (BitVec.ofNat 64 sinRelOff)
    (by simp [hrun2]) rfl hcode2 (by simp [readReg64_writeReg64_gpr, h2_x19]) hSinOff2.1 hSinOff2.2.1 ?_
  refine ls_addRegLsl 824 .x7 .x7 (.gpr 22#5) 0 (weightsBase + BitVec.ofNat 64 sinRelOff) (by simp [hrun2]) rfl hcode2
    (by simp [readReg64_writeReg64_gpr, h2_x22, BitVec.add_comm]) ?_
  refine ls_addRegLsl 825 .x7 .x7 .x5 0 sinSrc (by simp [hrun2]) rfl hcode2
    (by simp [readReg64_writeReg64_gpr, sinSrc]) ?_
  refine ls_ldr64 826 .x10 (.gpr 19#5) 0xf8#64 (cfgPtr + 0xf8#64) cosScratch
    (by simp [hrun2]) rfl hcode2 (by simp [readReg64_writeReg64_gpr, h2_x19]) hCosDst2.1 hCosDst2.2.1 ?_
  refine ls_ldr64 827 .x11 (.gpr 19#5) 0x100#64 (cfgPtr + 0x100#64) sinScratch
    (by simp [hrun2]) rfl hcode2 (by simp [readReg64_writeReg64_gpr, h2_x19]) hSinDst2.1 hSinDst2.2.1 ?_
  apply srv_with_state; intro s3 hs3
  have h3_mem : s3.cpu.mem = s2.cpu.mem := by rw [hs3]; rfl
  refine pack_rope_dec_loop_spec halfHeadDim (s := s3) (cosSrc := cosSrc) (sinSrc := sinSrc)
    (cosDst := cosScratch) (sinDst := sinScratch) (retPc := retPc) h64Lt
    (fun i hi k hk j hj b hb => hDisjCS (64 * i + k) (by omega) (64 * j + b) (by omega))
    (fun i hi k hk j hj b hb => by
      dsimp only [cosSrc, sinSrc, byteOff]
      have hC : weightsBase + BitVec.ofNat 64 cosRelOff + BitVec.ofNat 64 (2 * (pos * halfHeadDim)) + BitVec.ofNat 64 (2 * i + k) =
          weightsBase + BitVec.ofNat 64 cosRelOff + BitVec.ofNat 64 (2 * (pos * halfHeadDim) + (2 * i + k)) := by
        rw [bv64_add_ofNat_eq]
      have hS : weightsBase + BitVec.ofNat 64 sinRelOff + BitVec.ofNat 64 (2 * (pos * halfHeadDim)) + BitVec.ofNat 64 (2 * i + k) =
          weightsBase + BitVec.ofNat 64 sinRelOff + BitVec.ofNat 64 (2 * (pos * halfHeadDim) + (2 * i + k)) := by
        rw [bv64_add_ofNat_eq]
      rw [hC, hS]; exact hDisjSrc i hi k hk (64 * j + b) (by omega))
    (by rw [hs3]; simp [hrun2]) (by rw [hs3]; rfl) (h3_mem ▸ hcode2)
    (by rw [hs3]; simp [readReg64_writeReg64_gpr])
    (by rw [hs3]; simp [readReg64_writeReg64_gpr])
    (by rw [hs3]; simp [readReg64_writeReg64_gpr])
    (by rw [hs3]; simp [readReg64_writeReg64_gpr])
    (by rw [hs3]; simp [readReg64_writeReg64_gpr])
    (by rw [hs3]; simp [readReg64_writeReg64_gpr, h2_x29])
    (by rw [h3_mem]; exact hf12.canRead hcrCos) (by rw [h3_mem]; exact hf12.canRead hcrSin)
    (by rw [h3_mem]; exact hf12.canWrite hcwCos) (by rw [h3_mem]; exact hf12.canWrite hcwSin) ?_
  intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
  refine hcont s' hrun' hpc' (hf12.trans (h3_mem ▸ hf')) ?_ ?_ ?_
    (hos'.trans (by rw [hs3]; exact hos2.trans hos1)) (hdev'.trans (by rw [hs3]; exact hdev2.trans hdev1)) ?_
  · intro j hj
    rcases hvals' j hj with ⟨hvC, hvS⟩
    constructor
    · rw [hvC, h3_mem]; dsimp only [cosSrc, byteOff]; rw [bv64_add_ofNat_eq]
      refine read16_eq_of_read8 fun k hk => ?_
      have hC : weightsBase + BitVec.ofNat 64 cosRelOff + BitVec.ofNat 64 (2 * (pos * halfHeadDim) + 2 * j) + BitVec.ofNat 64 k =
          weightsBase + BitVec.ofNat 64 cosRelOff + BitVec.ofNat 64 (2 * (pos * halfHeadDim) + (2 * j + k)) := by
        rw [bv64_add_ofNat_eq]; congr 2; omega
      rw [hC, houtS _ fun i hi => (hDisjSrc j hj k hk i (by omega)).2.1,
          houtC _ fun i hi => (hDisjSrc j hj k hk i (by omega)).1]
    · rw [hvS, h3_mem]; dsimp only [sinSrc, byteOff]; rw [bv64_add_ofNat_eq]
      refine read16_eq_of_read8 fun k hk => ?_
      have hS : weightsBase + BitVec.ofNat 64 sinRelOff + BitVec.ofNat 64 (2 * (pos * halfHeadDim) + 2 * j) + BitVec.ofNat 64 k =
          weightsBase + BitVec.ofNat 64 sinRelOff + BitVec.ofNat 64 (2 * (pos * halfHeadDim) + (2 * j + k)) := by
        rw [bv64_add_ofNat_eq]; congr 2; omega
      rw [hS, houtS _ fun i hi => (hDisjSrc j hj k hk i (by omega)).2.2.2,
          houtC _ fun i hi => (hDisjSrc j hj k hk i (by omega)).2.2.1]
  · intro j hj b hb2 hb64
    constructor
    · rw [hout' _ (fun i hi k hk => bv64_add_ne_of_lt (by omega) (by omega) (by omega))
            (fun i hi k hk => hDisjCS (64 * j + b) (by omega) (64 * i + k) (by omega)), h3_mem,
          houtS _ fun i hi => hDisjCS (64 * j + b) (by omega) i (by omega)]
      exact hzeroC (64 * j + b) (by omega)
    · rw [hout' _ (fun i hi k hk => (hDisjCS (64 * i + k) (by omega) (64 * j + b) (by omega)).symm)
            (fun i hi k hk => bv64_add_ne_of_lt (by omega) (by omega) (by omega)), h3_mem]
      exact hzeroS (64 * j + b) (by omega)
  · intro a haC haS
    rw [hout' a (fun j hj k hk => haC (64 * j + k) (by omega)) (fun j hj k hk => haS (64 * j + k) (by omega)), h3_mem,
        houtS a (fun j hj => haS j (by omega)), houtC a (fun j hj => haC j (by omega))]
  · intro r hr1 hr2
    rw [hreg' r hr1 hr2, hs3]
    have hne := reg_ne_of_range hr1 hr2
    simp only [setPC_readReg64, readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 11 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 10 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 7 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 6 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 5 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 4 (Or.inl (by omega)) (by omega)), Bool.false_eq_true, ↓reduceIte]
    rw [h2_reg r (hne 0 (Or.inl (by omega)) (by omega)) (hne 1 (Or.inl (by omega)) (by omega))
          (hne 30 (Or.inr (by omega)) (by omega)),
        hreg1 r (hne 0 (Or.inl (by omega)) (by omega)) (hne 1 (Or.inl (by omega)) (by omega))]
    simp [readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 29 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 3 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 1 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 0 (Or.inl (by omega)) (by omega))]

-- ============================================================================
-- 5. `fn_pack_rope_prefill` (`pcAt 841..883`)
-- ============================================================================

private theorem pack_rope_pre_inner_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (rem : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {cosSrc sinSrc cosDst sinDst : BitVec 64} {rowBytes : Nat},
      2 ≤ rowBytes →
      rem * rowBytes < 2 ^ 64 →
      (∀ i < rem, ∀ k < 2, ∀ j < rem, ∀ b < 2,
        cosDst + BitVec.ofNat 64 (i * rowBytes + k) ≠ sinDst + BitVec.ofNat 64 (j * rowBytes + b)) →
      (∀ i < rem, ∀ k < 2, ∀ j < rem, ∀ b < 2,
        cosSrc + BitVec.ofNat 64 (2 * i + k) ≠ cosDst + BitVec.ofNat 64 (j * rowBytes + b) ∧
        cosSrc + BitVec.ofNat 64 (2 * i + k) ≠ sinDst + BitVec.ofNat 64 (j * rowBytes + b) ∧
        sinSrc + BitVec.ofNat 64 (2 * i + k) ≠ cosDst + BitVec.ofNat 64 (j * rowBytes + b) ∧
        sinSrc + BitVec.ofNat 64 (2 * i + k) ≠ sinDst + BitVec.ofNat 64 (j * rowBytes + b)) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 869 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x0 = cosDst →
      s.cpu.readReg64 .x1 = sinDst →
      s.cpu.readReg64 .x2 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 .x6 = BitVec.ofNat 64 rowBytes →
      s.cpu.readReg64 .x12 = cosSrc →
      s.cpu.readReg64 .x13 = sinSrc →
      s.cpu.mem.canRead cosSrc (2 * rem) = true →
      s.cpu.mem.canRead sinSrc (2 * rem) = true →
      (∀ j < rem, s.cpu.mem.canWrite (cosDst + BitVec.ofNat 64 (j * rowBytes)) 2 = true) →
      (∀ j < rem, s.cpu.mem.canWrite (sinDst + BitVec.ofNat 64 (j * rowBytes)) 2 = true) →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = pcAt 880 →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ j < rem,
          s'.cpu.mem.read16 (cosDst + BitVec.ofNat 64 (j * rowBytes)) = s.cpu.mem.read16 (cosSrc + BitVec.ofNat 64 (2 * j)) ∧
          s'.cpu.mem.read16 (sinDst + BitVec.ofNat 64 (j * rowBytes)) = s.cpu.mem.read16 (sinSrc + BitVec.ofNat 64 (2 * j))) →
        (∀ a,
          (∀ j < rem, ∀ k < 2, a ≠ cosDst + BitVec.ofNat 64 (j * rowBytes + k)) →
          (∀ j < rem, ∀ k < 2, a ≠ sinDst + BitVec.ofNat 64 (j * rowBytes + k)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction rem with
  | zero =>
    intro s tr _ _ _ _ _ _ _ _ _ hrun hpc hcode _ _ hx2 _ _ _ _ _ _ _ hcont
    refine ls_cbz_true 869 880 .x2 0x2c#64 hrun hpc hcode (by simpa using hx2) ?_
    exact hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun _ h => by omega) (fun _ _ _ => rfl) rfl rfl (fun _ _ _ _ _ _ _ => rfl)
  | succ rem' ih =>
    intro s tr cosSrc sinSrc cosDst sinDst rowBytes hrb2 hMulLt hDisjCS hDisjSrc hrun hpc hcode
      hx0 hx1 hx2 hx6 hx12 hx13 hcrC hcrS hcwC hcwS hcont
    have hRemLt : rem' + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) hMulLt
    have hne0 : BitVec.ofNat 64 (rem' + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt] at this; omega
    have hcrCSp : s.cpu.mem.canRead cosSrc 2 = true ∧ s.cpu.mem.canRead (cosSrc + 2#64) (2 * rem') = true := by
      have h := canRead_split_add (a := 2) (b := 2 * rem') (by simpa [Nat.mul_add, Nat.add_comm] using hcrC)
      exact ⟨h.1, by simpa using h.2⟩
    have hcrSSp : s.cpu.mem.canRead sinSrc 2 = true ∧ s.cpu.mem.canRead (sinSrc + 2#64) (2 * rem') = true := by
      have h := canRead_split_add (a := 2) (b := 2 * rem') (by simpa [Nat.mul_add, Nat.add_comm] using hcrS)
      exact ⟨h.1, by simpa using h.2⟩
    have hcwC0 : s.cpu.mem.canWrite cosDst 2 = true := by simpa using hcwC 0 (Nat.zero_lt_succ _)
    have hcwS0 : s.cpu.mem.canWrite sinDst 2 = true := by simpa using hcwS 0 (Nat.zero_lt_succ _)
    let uc := s.cpu.mem.read16 cosSrc
    let us := s.cpu.mem.read16 sinSrc
    refine ls_cbz_false 869 .x2 0x2c#64 hrun hpc hcode (by rw [hx2]; exact hne0) ?_
    refine ls_ldrh 870 .x14 .x12 0#64 cosSrc uc (by simp [hrun]) rfl hcode (by simp [hx12]) hcrCSp.1 rfl ?_
    refine ls_strh 871 .x14 .x0 0#64 cosDst uc (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx0]) (by simp [readReg64_writeReg64_gpr]) hcwC0 ?_
    have hf1 := memFramePreserved_write16 (m := s.cpu.mem) (addr := cosDst) uc hcwC0
    have hcode1 := hf1.codeLoaded hcode
    have hSinRead : (s.cpu.mem.write16 cosDst uc).read16 sinSrc = us :=
      read16_write16_ne_range s.cpu.mem uc fun k hk b hb => by
        simpa using (hDisjSrc 0 (Nat.zero_lt_succ _) k hk 0 (Nat.zero_lt_succ _) b hb).2.2.1
    refine ls_ldrh 872 .x14 .x13 0#64 sinSrc us (by simp [hrun]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr, hx13]) (hf1.canRead hcrSSp.1) hSinRead ?_
    refine ls_strh 873 .x14 .x1 0#64 sinDst us (by simp [hrun]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr, hx1]) (by simp [readReg64_writeReg64_gpr]) (hf1.canWrite hcwS0) ?_
    have hf2 := memFramePreserved_write16 (m := s.cpu.mem.write16 cosDst uc) (addr := sinDst) us (hf1.canWrite hcwS0)
    have hf12 := hf1.trans hf2; have hcode2 := hf2.codeLoaded hcode1
    refine ls_addImm 874 .x12 .x12 2#12 false (cosSrc + 2#64) (by simp [hrun]) rfl hcode2
      (by simp [readReg64_writeReg64_gpr, hx12]) ?_
    refine ls_addImm 875 .x13 .x13 2#12 false (sinSrc + 2#64) (by simp [hrun]) rfl hcode2
      (by simp [readReg64_writeReg64_gpr, hx13]) ?_
    refine ls_addRegLsl 876 .x0 .x0 .x6 0 (cosDst + BitVec.ofNat 64 rowBytes) (by simp [hrun]) rfl hcode2
      (by simp [readReg64_writeReg64_gpr, hx0, hx6]) ?_
    refine ls_addRegLsl 877 .x1 .x1 .x6 0 (sinDst + BitVec.ofNat 64 rowBytes) (by simp [hrun]) rfl hcode2
      (by simp [readReg64_writeReg64_gpr, hx1, hx6]) ?_
    refine ls_subImm 878 .x2 .x2 1#12 false (BitVec.ofNat 64 rem') (by simp [hrun]) rfl hcode2
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr, setMem_readReg64,
            show (2#5 == 31#5) = false by decide, show (2#5 == 1#5) = false by decide,
            show (2#5 == 0#5) = false by decide, show (2#5 == 13#5) = false by decide,
            show (2#5 == 12#5) = false by decide, show (2#5 == 14#5) = false by decide,
            Bool.false_eq_true, ↓reduceIte, hx2,
            show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
          rw [bv64_sub_ofNat (by omega) (by omega)]; congr 1) ?_
    refine ls_b 879 869 0xffffffffffffffd8#64 (by simp [hrun]) rfl hcode2 ?_
    apply srv_with_state; intro s1 hs1
    have h1_mem : s1.cpu.mem = (s.cpu.mem.write16 cosDst uc).write16 sinDst us := by rw [hs1]; rfl
    have hShiftR : ∀ (p : BitVec 64) (j b : Nat),
        p + BitVec.ofNat 64 rowBytes + BitVec.ofNat 64 (j * rowBytes + b) =
        p + BitVec.ofNat 64 ((j + 1) * rowBytes + b) := fun p j b => by
      rw [bv64_add_ofNat_eq]; congr 1
      exact congrArg (BitVec.ofNat 64) (by rw [Nat.add_mul, Nat.one_mul]; omega)
    have hShift2 : ∀ (p : BitVec 64) (i k : Nat),
        p + 2#64 + BitVec.ofNat 64 (2 * i + k) = p + BitVec.ofNat 64 (2 * (i + 1) + k) := fun p i k => by
      rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_add_ofNat_eq]
      congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
    refine ih (s := s1) (cosSrc := cosSrc + 2#64) (sinSrc := sinSrc + 2#64)
      (cosDst := cosDst + BitVec.ofNat 64 rowBytes) (sinDst := sinDst + BitVec.ofNat 64 rowBytes)
      (rowBytes := rowBytes) hrb2
      (by have : rem' * rowBytes ≤ (rem' + 1) * rowBytes := Nat.mul_le_mul_right _ (by omega); omega)
      (fun i hi k hk j hj b hb => by
        rw [hShiftR, hShiftR]; exact hDisjCS (i + 1) (Nat.succ_lt_succ hi) k hk (j + 1) (Nat.succ_lt_succ hj) b hb)
      (fun i hi k hk j hj b hb => by
        rw [hShift2, hShift2, hShiftR, hShiftR]
        exact hDisjSrc (i + 1) (Nat.succ_lt_succ hi) k hk (j + 1) (Nat.succ_lt_succ hj) b hb)
      (by rw [hs1]; simp [hrun]) (by rw [hs1]; rfl) (h1_mem ▸ hcode2)
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx6])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [h1_mem]; exact hf12.canRead hcrCSp.2)
      (by rw [h1_mem]; exact hf12.canRead hcrSSp.2)
      (fun j hj => by
        rw [h1_mem]; have := hShiftR cosDst j 0; simp only [Nat.add_zero] at this
        rw [this]; exact hf12.canWrite (hcwC (j + 1) (Nat.succ_lt_succ hj)))
      (fun j hj => by
        rw [h1_mem]; have := hShiftR sinDst j 0; simp only [Nat.add_zero] at this
        rw [this]; exact hf12.canWrite (hcwS (j + 1) (Nat.succ_lt_succ hj))) ?_
    intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
    refine hcont s' hrun' hpc' (hf12.trans (h1_mem ▸ hf')) ?_ ?_
      (hos'.trans (by rw [hs1]; rfl)) (hdev'.trans (by rw [hs1])) ?_
    · intro j hj
      cases j with
      | zero =>
        simp only [Nat.zero_mul, Nat.mul_zero, BitVec.add_zero]
        have hltR : ∀ i < rem', ∀ b < 2, (i + 1) * rowBytes + b < (rem' + 1) * rowBytes := fun i hi b hb => by
          have h1 : (i + 1 + 1) * rowBytes ≤ (rem' + 1) * rowBytes := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        constructor
        · have heq := read16_eq_of_read8 (m1 := s'.cpu.mem) (m2 := s1.cpu.mem) (addr := cosDst) fun k hk =>
            hout' _ (fun i hi b hb => by
              rw [hShiftR]; have := hltR i hi b hb
              have hge : rowBytes ≤ (i + 1) * rowBytes := Nat.le_mul_of_pos_left _ (by omega)
              exact bv64_add_ne_of_lt (by omega) (by omega) (by omega))
              (fun i hi b hb => by rw [hShiftR]; simpa using hDisjCS 0 (Nat.zero_lt_succ _) k hk (i + 1) (Nat.succ_lt_succ hi) b hb)
          rw [heq, h1_mem, read16_write16_ne_range _ _ (fun k hk b hb => by simpa using hDisjCS 0 (Nat.zero_lt_succ _) k hk 0 (Nat.zero_lt_succ _) b hb),
              read16_write16_self]
        · have heq := read16_eq_of_read8 (m1 := s'.cpu.mem) (m2 := s1.cpu.mem) (addr := sinDst) fun k hk =>
            hout' _ (fun i hi b hb => by rw [hShiftR]; simpa using (hDisjCS (i + 1) (Nat.succ_lt_succ hi) b hb 0 (Nat.zero_lt_succ _) k hk).symm)
              (fun i hi b hb => by
                rw [hShiftR]; have := hltR i hi b hb
                have hge : rowBytes ≤ (i + 1) * rowBytes := Nat.le_mul_of_pos_left _ (by omega)
                exact bv64_add_ne_of_lt (by omega) (by omega) (by omega))
          rw [heq, h1_mem, read16_write16_self]
      | succ j' =>
        have hj' : j' < rem' := by omega
        rcases hvals' j' hj' with ⟨hvC, hvS⟩
        have hcD : cosDst + BitVec.ofNat 64 ((j' + 1) * rowBytes) = cosDst + BitVec.ofNat 64 rowBytes + BitVec.ofNat 64 (j' * rowBytes) := by
          simpa [Nat.add_zero] using (hShiftR cosDst j' 0).symm
        have hsD : sinDst + BitVec.ofNat 64 ((j' + 1) * rowBytes) = sinDst + BitVec.ofNat 64 rowBytes + BitVec.ofNat 64 (j' * rowBytes) := by
          simpa [Nat.add_zero] using (hShiftR sinDst j' 0).symm
        have hcS : cosSrc + BitVec.ofNat 64 (2 * (j' + 1)) = cosSrc + 2#64 + BitVec.ofNat 64 (2 * j') := by
          simpa [Nat.add_zero] using (hShift2 cosSrc j' 0).symm
        have hsS : sinSrc + BitVec.ofNat 64 (2 * (j' + 1)) = sinSrc + 2#64 + BitVec.ofNat 64 (2 * j') := by
          simpa [Nat.add_zero] using (hShift2 sinSrc j' 0).symm
        constructor
        · rw [hcD, hvC, ← hcS, h1_mem]
          rw [read16_write16_ne_range _ _ (fun k hk b hb => by rw [bv64_add_ofNat_eq]; simpa using (hDisjSrc (j' + 1) hj k hk 0 (Nat.zero_lt_succ _) b hb).2.1),
              read16_write16_ne_range _ _ (fun k hk b hb => by rw [bv64_add_ofNat_eq]; simpa using (hDisjSrc (j' + 1) hj k hk 0 (Nat.zero_lt_succ _) b hb).1)]
        · rw [hsD, hvS, ← hsS, h1_mem]
          rw [read16_write16_ne_range _ _ (fun k hk b hb => by rw [bv64_add_ofNat_eq]; simpa using (hDisjSrc (j' + 1) hj k hk 0 (Nat.zero_lt_succ _) b hb).2.2.2),
              read16_write16_ne_range _ _ (fun k hk b hb => by rw [bv64_add_ofNat_eq]; simpa using (hDisjSrc (j' + 1) hj k hk 0 (Nat.zero_lt_succ _) b hb).2.2.1)]
    · intro a haC haS
      rw [hout' a (fun j hj k hk => by rw [hShiftR]; exact haC (j + 1) (Nat.succ_lt_succ hj) k hk)
            (fun j hj k hk => by rw [hShiftR]; exact haS (j + 1) (Nat.succ_lt_succ hj) k hk), h1_mem,
          read8_write16_ne _ _ (fun b hb => by simpa using haS 0 (Nat.zero_lt_succ _) b hb),
          read8_write16_ne _ _ (fun b hb => by simpa using haC 0 (Nat.zero_lt_succ _) b hb)]
    · intro r h0 h1 h2 h12 h13 h14
      rw [hreg' r h0 h1 h2 h12 h13 h14, hs1]
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0, beq_false_of_ne h1,
          beq_false_of_ne h2, beq_false_of_ne h12, beq_false_of_ne h13, beq_false_of_ne h14]

private theorem pack_rope_pre_outer_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (remT : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {cfgPtr cosBase sinBase cosScratch sinScratch retPc : BitVec 64}
      {t startPos prefillLen halfHeadDim rowBytes : Nat},
      t + remT = prefillLen →
      2 * prefillLen ≤ rowBytes →
      rowBytes < 2 ^ 64 →
      2 * ((startPos + prefillLen) * halfHeadDim) < 2 ^ 64 →
      halfHeadDim * rowBytes < 2 ^ 64 →
      (∀ i < halfHeadDim * rowBytes, ∀ j < halfHeadDim * rowBytes,
        cosScratch + BitVec.ofNat 64 i ≠ sinScratch + BitVec.ofNat 64 j) →
      (∀ t', t ≤ t' → t' < prefillLen → ∀ d < halfHeadDim, ∀ k < 2, ∀ j < halfHeadDim * rowBytes,
        cosBase + BitVec.ofNat 64 (2 * ((startPos + t') * halfHeadDim) + (2 * d + k)) ≠ cosScratch + BitVec.ofNat 64 j ∧
        cosBase + BitVec.ofNat 64 (2 * ((startPos + t') * halfHeadDim) + (2 * d + k)) ≠ sinScratch + BitVec.ofNat 64 j ∧
        sinBase + BitVec.ofNat 64 (2 * ((startPos + t') * halfHeadDim) + (2 * d + k)) ≠ cosScratch + BitVec.ofNat 64 j ∧
        sinBase + BitVec.ofNat 64 (2 * ((startPos + t') * halfHeadDim) + (2 * d + k)) ≠ sinScratch + BitVec.ofNat 64 j) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 857 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x3 = BitVec.ofNat 64 startPos →
      s.cpu.readReg64 .x4 = BitVec.ofNat 64 prefillLen →
      s.cpu.readReg64 .x5 = BitVec.ofNat 64 halfHeadDim →
      s.cpu.readReg64 .x6 = BitVec.ofNat 64 rowBytes →
      s.cpu.readReg64 .x7 = cosBase →
      s.cpu.readReg64 .x8 = sinBase →
      s.cpu.readReg64 .x10 = BitVec.ofNat 64 t →
      s.cpu.readReg64 (.gpr 19#5) = cfgPtr →
      s.cpu.readReg64 (.gpr 29#5) = retPc →
      FrozenRead64 s.cpu.mem (cfgPtr + 0xf8#64) cosScratch →
      FrozenRead64 s.cpu.mem (cfgPtr + 0x100#64) sinScratch →
      (∀ t', t ≤ t' → t' < prefillLen →
        s.cpu.mem.canRead (cosBase + BitVec.ofNat 64 (2 * ((startPos + t') * halfHeadDim))) (2 * halfHeadDim) = true ∧
        s.cpu.mem.canRead (sinBase + BitVec.ofNat 64 (2 * ((startPos + t') * halfHeadDim))) (2 * halfHeadDim) = true) →
      s.cpu.mem.canWrite cosScratch (halfHeadDim * rowBytes) = true →
      s.cpu.mem.canWrite sinScratch (halfHeadDim * rowBytes) = true →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = retPc →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ t', t ≤ t' → t' < prefillLen → ∀ d < halfHeadDim,
          s'.cpu.mem.read16 (cosScratch + BitVec.ofNat 64 (d * rowBytes + 2 * t')) =
            s.cpu.mem.read16 (cosBase + BitVec.ofNat 64 (2 * ((startPos + t') * halfHeadDim) + 2 * d)) ∧
          s'.cpu.mem.read16 (sinScratch + BitVec.ofNat 64 (d * rowBytes + 2 * t')) =
            s.cpu.mem.read16 (sinBase + BitVec.ofNat 64 (2 * ((startPos + t') * halfHeadDim) + 2 * d))) →
        (∀ a,
          (∀ t', t ≤ t' → t' < prefillLen → ∀ d < halfHeadDim, ∀ k < 2,
            a ≠ cosScratch + BitVec.ofNat 64 (d * rowBytes + 2 * t' + k)) →
          (∀ t', t ≤ t' → t' < prefillLen → ∀ d < halfHeadDim, ∀ k < 2,
            a ≠ sinScratch + BitVec.ofNat 64 (d * rowBytes + 2 * t' + k)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction remT with
  | zero =>
    intro s tr _ _ _ _ _ retPc t _ prefillLen _ _ htSum _ _ _ _ _ _ hrun hpc hcode _ hx4 _ _ _ _ hx10 _ hx29 _ _ _ _ _ hcont
    have htEq : t = prefillLen := by omega
    refine ls_cmpReg 857 .x10 .x4 hrun hpc hcode ?_
    refine ls_bCond_true 858 882 .CS 0x60#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, hx10, hx4, htEq, condHolds_hs_after_cmp64,
            decide_eq_true_eq]; exact Nat.le_refl _) ?_
    refine ls_movReg 882 (.gpr 30#5) (.gpr 29#5) retPc (by simp [hrun]) rfl hcode (by simp [hx29]) ?_
    refine ls_ret 883 retPc (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr]) ?_
    refine hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun _ h1 h2 => by omega) (fun _ _ _ => rfl) rfl rfl ?_
    intro r hr1 hr2
    have hne := reg_ne_of_range hr1 hr2
    simp [readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega))]
  | succ remT' ih =>
    intro s tr cfgPtr cosBase sinBase cosScratch sinScratch retPc t startPos prefillLen halfHeadDim rowBytes
      htSum h2p hRowLt hPosMul hMulLt hDisjCS hDisjSrc hrun hpc hcode
      hx3 hx4 hx5 hx6 hx7 hx8 hx10 hx19 hx29 hCosDst hSinDst hcrCS hcwC hcwS hcont
    have htl : t < prefillLen := by omega
    let byteOff := 2 * ((startPos + t) * halfHeadDim)
    let cosSrc := cosBase + BitVec.ofNat 64 byteOff
    let sinSrc := sinBase + BitVec.ofNat 64 byteOff
    let cosDst := cosScratch + BitVec.ofNat 64 (2 * t)
    let sinDst := sinScratch + BitVec.ofNat 64 (2 * t)
    have hOffLe : (startPos + t) * halfHeadDim ≤ (startPos + prefillLen) * halfHeadDim :=
      Nat.mul_le_mul_right _ (by omega)
    have hCondF : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 t) (~~~(BitVec.ofNat 64 prefillLen)) true).2 = false := by
      rw [condHolds_hs_after_cmp64, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    refine ls_cmpReg 857 .x10 .x4 hrun hpc hcode ?_
    refine ls_bCond_false 858 .CS 0x60#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, hx10, hx4]; exact hCondF) ?_
    refine ls_addRegLsl 859 .x11 .x3 .x10 0 (BitVec.ofNat 64 (startPos + t)) (by simp [hrun]) rfl hcode
      (by simp [hx3, hx10, bv64_add_ofNat_pack]) ?_
    refine ls_mul 860 .x11 .x11 .x5 (BitVec.ofNat 64 ((startPos + t) * halfHeadDim)) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx5]; exact bv64_mul_ofNat (by omega)) ?_
    refine ls_addRegLsl 861 .x11 .x11 .x11 0 (BitVec.ofNat 64 byteOff) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, byteOff, bv64_add_self_ofNat]) ?_
    refine ls_addRegLsl 862 .x12 .x7 .x11 0 cosSrc (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx7, cosSrc]) ?_
    refine ls_addRegLsl 863 .x13 .x8 .x11 0 sinSrc (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx8, sinSrc]) ?_
    refine ls_ldr64 864 .x0 (.gpr 19#5) 0xf8#64 (cfgPtr + 0xf8#64) cosScratch (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx19]) hCosDst.1 hCosDst.2.1 ?_
    refine ls_addRegLsl 865 .x0 .x0 .x10 1 cosDst (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx10, cosDst]; rw [bv64_shl1_ofNat (by omega)]) ?_
    refine ls_ldr64 866 .x1 (.gpr 19#5) 0x100#64 (cfgPtr + 0x100#64) sinScratch (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx19]) hSinDst.1 hSinDst.2.1 ?_
    refine ls_addRegLsl 867 .x1 .x1 .x10 1 sinDst (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx10, sinDst]; rw [bv64_shl1_ofNat (by omega)]) ?_
    refine ls_movReg 868 .x2 .x5 (BitVec.ofNat 64 halfHeadDim) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx5]) ?_
    have hltCell : ∀ d < halfHeadDim, ∀ k < 2, 2 * t + (d * rowBytes + k) < halfHeadDim * rowBytes := fun d hd k hk => by
      have h1 : (d + 1) * rowBytes ≤ halfHeadDim * rowBytes := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    refine pack_rope_pre_inner_spec halfHeadDim (cosSrc := cosSrc) (sinSrc := sinSrc)
      (cosDst := cosDst) (sinDst := sinDst) (rowBytes := rowBytes) (by omega) hMulLt
      (fun i hi k hk j hj b hb => by
        dsimp only [cosDst, sinDst]; rw [bv64_add_ofNat_eq, bv64_add_ofNat_eq]
        exact hDisjCS _ (hltCell i hi k hk) _ (hltCell j hj b hb))
      (fun i hi k hk j hj b hb => by
        dsimp only [cosSrc, sinSrc, cosDst, sinDst, byteOff]
        rw [bv64_add_ofNat_eq, bv64_add_ofNat_eq, bv64_add_ofNat_eq, bv64_add_ofNat_eq]
        exact hDisjSrc t (Nat.le_refl _) htl i hi k hk _ (hltCell j hj b hb))
      (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr])
      (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr, hx6])
      (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr])
      (hcrCS t (Nat.le_refl _) htl).1 (hcrCS t (Nat.le_refl _) htl).2
      (fun d hd => by
        dsimp only [cosDst]; rw [bv64_add_ofNat_eq]
        have h1 : (d + 1) * rowBytes ≤ halfHeadDim * rowBytes := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; exact canWrite_sub2 hcwC (by omega))
      (fun d hd => by
        dsimp only [sinDst]; rw [bv64_add_ofNat_eq]
        have h1 : (d + 1) * rowBytes ≤ halfHeadDim * rowBytes := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; exact canWrite_sub2 hcwS (by omega)) ?_
    intro s1 hrun1 hpc1 hf1 hvals1 hout1 hos1 hdev1 hreg1
    have hcode1 := hf1.codeLoaded hcode
    have h1_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h11 h12 h13 h14 => by
      rw [hreg1 r h0 h1 h2 h12 h13 h14]
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0, beq_false_of_ne h1,
          beq_false_of_ne h2, beq_false_of_ne h11, beq_false_of_ne h12, beq_false_of_ne h13]
    refine ls_addImm 880 .x10 .x10 1#12 false (BitVec.ofNat 64 (t + 1)) hrun1 hpc1 hcode1
      (by rw [h1_reg 10#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx10]
          simp [show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_pack]) ?_
    refine ls_b 881 857 0xffffffffffffffa0#64 (by simp [hrun1]) rfl hcode1 ?_
    apply srv_with_state; intro s2 hs2
    have h2_mem : s2.cpu.mem = s1.cpu.mem := by rw [hs2]; rfl
    refine ih (s := s2) (cfgPtr := cfgPtr) (cosBase := cosBase) (sinBase := sinBase)
      (cosScratch := cosScratch) (sinScratch := sinScratch) (retPc := retPc)
      (t := t + 1) (startPos := startPos) (prefillLen := prefillLen)
      (halfHeadDim := halfHeadDim) (rowBytes := rowBytes)
      (by omega) h2p hRowLt hPosMul hMulLt hDisjCS
      (fun t' ht1 ht2 => hDisjSrc t' (by omega) ht2)
      (by rw [hs2]; simp [hrun1]) (by rw [hs2]; rfl) (h2_mem ▸ hcode1)
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 3#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx3])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 4#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx4])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 5#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx5])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 6#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx6])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 7#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx7])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx8])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 19#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx19])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 29#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx29])
      (h2_mem ▸ hCosDst.of_frame hf1) (h2_mem ▸ hSinDst.of_frame hf1)
      (fun t' ht1 ht2 => ⟨by rw [h2_mem]; exact hf1.canRead (hcrCS t' (by omega) ht2).1,
                          by rw [h2_mem]; exact hf1.canRead (hcrCS t' (by omega) ht2).2⟩)
      (by rw [h2_mem]; exact hf1.canWrite hcwC) (by rw [h2_mem]; exact hf1.canWrite hcwS) ?_
    intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
    refine hcont s' hrun' hpc' (hf1.trans (h2_mem ▸ hf')) ?_ ?_
      (hos'.trans (by rw [hs2]; exact hos1)) (hdev'.trans (by rw [hs2]; exact hdev1)) ?_
    · intro t' ht1 ht2 d hd
      by_cases heq : t = t'
      · rcases heq with rfl
        have hCellNe : ∀ t'' (_ : t + 1 ≤ t'') (_ : t'' < prefillLen) d'' (_ : d'' < halfHeadDim)
            k (_ : k < 2) b (_ : b < 2),
            d * rowBytes + 2 * t + k ≠ d'' * rowBytes + 2 * t'' + b := fun t'' ht''1 _ d'' _ k hk b hb => by
          by_cases hdeq : d = d''
          · subst hdeq; omega
          · rcases Nat.lt_or_gt_of_ne hdeq with hlt' | hgt'
            · have : (d + 1) * rowBytes ≤ d'' * rowBytes := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at this; omega
            · have : (d'' + 1) * rowBytes ≤ d * rowBytes := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hltD : ∀ t'' < prefillLen, ∀ d'' < halfHeadDim, ∀ k < 2, d'' * rowBytes + 2 * t'' + k < halfHeadDim * rowBytes :=
          fun t'' ht'' d'' hd'' k hk => by
            have : (d'' + 1) * rowBytes ≤ halfHeadDim * rowBytes := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hdaC : cosScratch + BitVec.ofNat 64 (d * rowBytes + 2 * t) = cosDst + BitVec.ofNat 64 (d * rowBytes) := by
          dsimp only [cosDst]; rw [bv64_add_ofNat_eq]; congr 2; omega
        have hdaS : sinScratch + BitVec.ofNat 64 (d * rowBytes + 2 * t) = sinDst + BitVec.ofNat 64 (d * rowBytes) := by
          dsimp only [sinDst]; rw [bv64_add_ofNat_eq]; congr 2; omega
        have hsaC : cosBase + BitVec.ofNat 64 (2 * ((startPos + t) * halfHeadDim) + 2 * d) = cosSrc + BitVec.ofNat 64 (2 * d) := by
          dsimp only [cosSrc, byteOff]; rw [bv64_add_ofNat_eq]
        have hsaS : sinBase + BitVec.ofNat 64 (2 * ((startPos + t) * halfHeadDim) + 2 * d) = sinSrc + BitVec.ofNat 64 (2 * d) := by
          dsimp only [sinSrc, byteOff]; rw [bv64_add_ofNat_eq]
        constructor
        · have heqC := read16_eq_of_read8 (m1 := s'.cpu.mem) (m2 := s1.cpu.mem)
            (addr := cosScratch + BitVec.ofNat 64 (d * rowBytes + 2 * t)) fun k hk => by
              rw [bv64_add_ofNat_eq, hout' _
                (fun t'' ht''1 ht''2 d'' hd'' b hb => bv64_add_ne_of_lt (by have := hltD t htl d hd k hk; omega)
                  (by have := hltD t'' ht''2 d'' hd'' b hb; omega) (hCellNe t'' ht''1 ht''2 d'' hd'' k hk b hb))
                (fun t'' _ ht''2 d'' hd'' b hb => hDisjCS _ (hltD t htl d hd k hk) _ (hltD t'' ht''2 d'' hd'' b hb)), h2_mem]
          rw [heqC, hdaC, hsaC]; exact (hvals1 d hd).1
        · have heqS := read16_eq_of_read8 (m1 := s'.cpu.mem) (m2 := s1.cpu.mem)
            (addr := sinScratch + BitVec.ofNat 64 (d * rowBytes + 2 * t)) fun k hk => by
              rw [bv64_add_ofNat_eq, hout' _
                (fun t'' _ ht''2 d'' hd'' b hb => (hDisjCS _ (hltD t'' ht''2 d'' hd'' b hb) _ (hltD t htl d hd k hk)).symm)
                (fun t'' ht''1 ht''2 d'' hd'' b hb => bv64_add_ne_of_lt (by have := hltD t htl d hd k hk; omega)
                  (by have := hltD t'' ht''2 d'' hd'' b hb; omega) (hCellNe t'' ht''1 ht''2 d'' hd'' k hk b hb)), h2_mem]
          rw [heqS, hdaS, hsaS]; exact (hvals1 d hd).2
      · rcases hvals' t' (by omega) ht2 d hd with ⟨hvC, hvS⟩
        have hAssoc : 2 * ((startPos + t') * halfHeadDim) + 2 * d + 0 = 2 * ((startPos + t') * halfHeadDim) + (2 * d + 0) := by omega
        constructor
        · rw [hvC, h2_mem]; refine read16_eq_of_read8 fun k hk => ?_
          rw [bv64_add_ofNat_eq, show 2 * ((startPos + t') * halfHeadDim) + 2 * d + k =
              2 * ((startPos + t') * halfHeadDim) + (2 * d + k) by omega]
          exact hout1 _ (fun d' hd' b hb => by
              dsimp only [cosDst]; rw [bv64_add_ofNat_eq]
              exact (hDisjSrc t' (by omega) ht2 d hd k hk _ (hltCell d' hd' b hb)).1)
            (fun d' hd' b hb => by
              dsimp only [sinDst]; rw [bv64_add_ofNat_eq]
              exact (hDisjSrc t' (by omega) ht2 d hd k hk _ (hltCell d' hd' b hb)).2.1)
        · rw [hvS, h2_mem]; refine read16_eq_of_read8 fun k hk => ?_
          rw [bv64_add_ofNat_eq, show 2 * ((startPos + t') * halfHeadDim) + 2 * d + k =
              2 * ((startPos + t') * halfHeadDim) + (2 * d + k) by omega]
          exact hout1 _ (fun d' hd' b hb => by
              dsimp only [cosDst]; rw [bv64_add_ofNat_eq]
              exact (hDisjSrc t' (by omega) ht2 d hd k hk _ (hltCell d' hd' b hb)).2.2.1)
            (fun d' hd' b hb => by
              dsimp only [sinDst]; rw [bv64_add_ofNat_eq]
              exact (hDisjSrc t' (by omega) ht2 d hd k hk _ (hltCell d' hd' b hb)).2.2.2)
    · intro a haC haS
      rw [hout' a (fun t' ht1 ht2 d hd k hk => haC t' (by omega) ht2 d hd k hk)
            (fun t' ht1 ht2 d hd k hk => haS t' (by omega) ht2 d hd k hk), h2_mem]
      exact hout1 a (fun d hd k hk => by
          dsimp only [cosDst]; rw [bv64_add_ofNat_eq, show 2 * t + (d * rowBytes + k) = d * rowBytes + 2 * t + k by omega]
          exact haC t (Nat.le_refl _) htl d hd k hk)
        (fun d hd k hk => by
          dsimp only [sinDst]; rw [bv64_add_ofNat_eq, show 2 * t + (d * rowBytes + k) = d * rowBytes + 2 * t + k by omega]
          exact haS t (Nat.le_refl _) htl d hd k hk)
    · intro r hr1 hr2
      rw [hreg' r hr1 hr2, hs2]
      have hne := reg_ne_of_range hr1 hr2
      simp only [setPC_readReg64, readReg64_writeReg64_gpr,
        beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 10 (Or.inl (by omega)) (by omega)), Bool.false_eq_true, ↓reduceIte]
      exact h1_reg r (hne 0 (Or.inl (by omega)) (by omega)) (hne 1 (Or.inl (by omega)) (by omega))
        (hne 2 (Or.inl (by omega)) (by omega)) (hne 11 (Or.inl (by omega)) (by omega))
        (hne 12 (Or.inl (by omega)) (by omega)) (hne 13 (Or.inl (by omega)) (by omega))
        (hne 14 (Or.inl (by omega)) (by omega))

/-- Exact specification of `fn_pack_rope_prefill` (`pcAt 841`): zeroes `halfHeadDim * rowBytes`
    bytes in both `cosScratch` and `sinScratch`, then packs `prefillLen` positions starting at
    `startPos` into both strided `(halfHeadDim, rowBytes)` surfaces. -/
theorem fn_pack_rope_prefill_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    {cfgPtr weightsBase cosScratch sinScratch retPc : BitVec 64}
    {startPos prefillLen halfHeadDim cosRelOff sinRelOff rowBytes : Nat}
    (hMod8 : (halfHeadDim * rowBytes) % 8 = 0)
    (h2p : 2 * prefillLen ≤ rowBytes)
    (hRowLt : rowBytes < 2 ^ 64)
    (hPosMul : 2 * ((startPos + prefillLen) * halfHeadDim) < 2 ^ 64)
    (hMulLt : halfHeadDim * rowBytes < 2 ^ 64)
    (hDisjCS : ∀ i < halfHeadDim * rowBytes, ∀ j < halfHeadDim * rowBytes,
      cosScratch + BitVec.ofNat 64 i ≠ sinScratch + BitVec.ofNat 64 j)
    (hDisjSrc : ∀ t < prefillLen, ∀ d < halfHeadDim, ∀ k < 2, ∀ j < halfHeadDim * rowBytes,
      weightsBase + BitVec.ofNat 64 cosRelOff + BitVec.ofNat 64 (2 * ((startPos + t) * halfHeadDim) + (2 * d + k)) ≠
        cosScratch + BitVec.ofNat 64 j ∧
      weightsBase + BitVec.ofNat 64 cosRelOff + BitVec.ofNat 64 (2 * ((startPos + t) * halfHeadDim) + (2 * d + k)) ≠
        sinScratch + BitVec.ofNat 64 j ∧
      weightsBase + BitVec.ofNat 64 sinRelOff + BitVec.ofNat 64 (2 * ((startPos + t) * halfHeadDim) + (2 * d + k)) ≠
        cosScratch + BitVec.ofNat 64 j ∧
      weightsBase + BitVec.ofNat 64 sinRelOff + BitVec.ofNat 64 (2 * ((startPos + t) * halfHeadDim) + (2 * d + k)) ≠
        sinScratch + BitVec.ofNat 64 j)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 841)
    (hcode : LlmCodeLoaded s.cpu.mem)
    (hx0 : s.cpu.readReg64 .x0 = BitVec.ofNat 64 startPos)
    (hx1 : s.cpu.readReg64 .x1 = BitVec.ofNat 64 prefillLen)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = cfgPtr)
    (hx22 : s.cpu.readReg64 (.gpr 22#5) = weightsBase)
    (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hCosDst : FrozenRead64 s.cpu.mem (cfgPtr + 0xf8#64) cosScratch)
    (hSinDst : FrozenRead64 s.cpu.mem (cfgPtr + 0x100#64) sinScratch)
    (hRopePre : FrozenRead64 s.cpu.mem (cfgPtr + 0x1b8#64) (BitVec.ofNat 64 (halfHeadDim * rowBytes)))
    (hHhd : FrozenRead64 s.cpu.mem (cfgPtr + 0xc0#64) (BitVec.ofNat 64 halfHeadDim))
    (hRow : FrozenRead64 s.cpu.mem (cfgPtr + 0x1d0#64) (BitVec.ofNat 64 rowBytes))
    (hCosOff : FrozenRead64 s.cpu.mem (cfgPtr + 0xd8#64) (BitVec.ofNat 64 cosRelOff))
    (hSinOff : FrozenRead64 s.cpu.mem (cfgPtr + 0xe0#64) (BitVec.ofNat 64 sinRelOff))
    (hcrCS : ∀ t < prefillLen,
      s.cpu.mem.canRead (weightsBase + BitVec.ofNat 64 cosRelOff + BitVec.ofNat 64 (2 * ((startPos + t) * halfHeadDim))) (2 * halfHeadDim) = true ∧
      s.cpu.mem.canRead (weightsBase + BitVec.ofNat 64 sinRelOff + BitVec.ofNat 64 (2 * ((startPos + t) * halfHeadDim))) (2 * halfHeadDim) = true)
    (hcwCos : s.cpu.mem.canWrite cosScratch (halfHeadDim * rowBytes) = true)
    (hcwSin : s.cpu.mem.canWrite sinScratch (halfHeadDim * rowBytes) = true)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = retPc →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      (∀ t < prefillLen, ∀ d < halfHeadDim,
        s'.cpu.mem.read16 (cosScratch + BitVec.ofNat 64 (d * rowBytes + 2 * t)) =
          s.cpu.mem.read16 (weightsBase + BitVec.ofNat 64 cosRelOff + BitVec.ofNat 64 (2 * ((startPos + t) * halfHeadDim) + 2 * d)) ∧
        s'.cpu.mem.read16 (sinScratch + BitVec.ofNat 64 (d * rowBytes + 2 * t)) =
          s.cpu.mem.read16 (weightsBase + BitVec.ofNat 64 sinRelOff + BitVec.ofNat 64 (2 * ((startPos + t) * halfHeadDim) + 2 * d))) →
      (∀ d < halfHeadDim, ∀ b, 2 * prefillLen ≤ b → b < rowBytes →
        s'.cpu.mem.read8 (cosScratch + BitVec.ofNat 64 (d * rowBytes + b)) = 0#8 ∧
        s'.cpu.mem.read8 (sinScratch + BitVec.ofNat 64 (d * rowBytes + b)) = 0#8) →
      (∀ a,
        (∀ j < halfHeadDim * rowBytes, a ≠ cosScratch + BitVec.ofNat 64 j) →
        (∀ j < halfHeadDim * rowBytes, a ≠ sinScratch + BitVec.ofNat 64 j) →
        s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  let cosBase := weightsBase + BitVec.ofNat 64 cosRelOff
  let sinBase := weightsBase + BitVec.ofNat 64 sinRelOff
  have h8q : 8 * (halfHeadDim * rowBytes / 8) = halfHeadDim * rowBytes := by omega
  refine ls_movReg 841 (.gpr 29#5) (.gpr 30#5) retPc hrun hpc hcode hlr ?_
  refine ls_movReg 842 .x3 .x0 (BitVec.ofNat 64 startPos) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hx0]) ?_
  refine ls_movReg 843 .x4 .x1 (BitVec.ofNat 64 prefillLen) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hx1]) ?_
  refine ls_ldr64 844 .x0 (.gpr 19#5) 0xf8#64 (cfgPtr + 0xf8#64) cosScratch
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hCosDst.1 hCosDst.2.1 ?_
  refine ls_ldr64 845 .x1 (.gpr 19#5) 0x1b8#64 (cfgPtr + 0x1b8#64) (BitVec.ofNat 64 (halfHeadDim * rowBytes))
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hRopePre.1 hRopePre.2.1 ?_
  refine ls_bl 846 527 0xfffffffffffffb04#64 (by simp [hrun]) rfl hcode ?_
  refine fn_memzero8_spec (halfHeadDim * rowBytes / 8) (dst := cosScratch) (retPc := pcAt 847) (by omega)
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, h8q]) (by simp [readReg64_writeReg64_gpr])
    (by rw [h8q]; exact hcwCos) ?_
  intro s1 hrun1 hpc1 hf1 hzeroC houtC hos1 hdev1 hreg1
  simp only [setPC_mem, writeReg64_mem] at hf1 houtC
  have hcode1 := hf1.codeLoaded hcode
  have hSinDst1 := hSinDst.of_frame hf1; have hRP1 := hRopePre.of_frame hf1
  have h1_x19 : s1.cpu.readReg64 (.gpr 19#5) = cfgPtr := by
    rw [hreg1 19#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hx19]
  refine ls_ldr64 847 .x0 (.gpr 19#5) 0x100#64 (cfgPtr + 0x100#64) sinScratch
    hrun1 hpc1 hcode1 (by simp [h1_x19]) hSinDst1.1 hSinDst1.2.1 ?_
  refine ls_ldr64 848 .x1 (.gpr 19#5) 0x1b8#64 (cfgPtr + 0x1b8#64) (BitVec.ofNat 64 (halfHeadDim * rowBytes))
    (by simp [hrun1]) rfl hcode1 (by simp [readReg64_writeReg64_gpr, h1_x19]) hRP1.1 hRP1.2.1 ?_
  refine ls_bl 849 527 0xfffffffffffffaf8#64 (by simp [hrun1]) rfl hcode1 ?_
  refine fn_memzero8_spec (halfHeadDim * rowBytes / 8) (dst := sinScratch) (retPc := pcAt 850) (by omega)
    (by simp [hrun1]) rfl hcode1 (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, h8q]) (by simp [readReg64_writeReg64_gpr])
    (by rw [h8q]; exact hf1.canWrite hcwSin) ?_
  intro s2 hrun2 hpc2 hf2 hzeroS houtS hos2 hdev2 hreg2
  simp only [setPC_mem, writeReg64_mem] at hf2 houtS
  have hf12 := hf1.trans hf2; have hcode2 := hf2.codeLoaded hcode1
  have hHhd2 := hHhd.of_frame hf12; have hRow2 := hRow.of_frame hf12
  have hCosOff2 := hCosOff.of_frame hf12; have hSinOff2 := hSinOff.of_frame hf12
  have h2_reg : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 30#5 →
      s2.cpu.readReg64 (.gpr r) = s1.cpu.readReg64 (.gpr r) := fun r h0 h1 h30 => by
    rw [hreg2 r h0 h1]
    by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0, beq_false_of_ne h1, beq_false_of_ne h30]
  have h2_x3 : s2.cpu.readReg64 .x3 = BitVec.ofNat 64 startPos := by
    rw [h2_reg 3#5 (by decide) (by decide) (by decide), hreg1 3#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr]
  have h2_x4 : s2.cpu.readReg64 .x4 = BitVec.ofNat 64 prefillLen := by
    rw [h2_reg 4#5 (by decide) (by decide) (by decide), hreg1 4#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr]
  have h2_x19 : s2.cpu.readReg64 (.gpr 19#5) = cfgPtr := by
    rw [h2_reg 19#5 (by decide) (by decide) (by decide), h1_x19]
  have h2_x22 : s2.cpu.readReg64 (.gpr 22#5) = weightsBase := by
    rw [h2_reg 22#5 (by decide) (by decide) (by decide), hreg1 22#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hx22]
  have h2_x29 : s2.cpu.readReg64 (.gpr 29#5) = retPc := by
    rw [h2_reg 29#5 (by decide) (by decide) (by decide), hreg1 29#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr]
  refine ls_ldr64 850 .x5 (.gpr 19#5) 0xc0#64 (cfgPtr + 0xc0#64) (BitVec.ofNat 64 halfHeadDim)
    hrun2 hpc2 hcode2 (by simp [h2_x19]) hHhd2.1 hHhd2.2.1 ?_
  refine ls_ldr64 851 .x6 (.gpr 19#5) 0x1d0#64 (cfgPtr + 0x1d0#64) (BitVec.ofNat 64 rowBytes)
    (by simp [hrun2]) rfl hcode2 (by simp [readReg64_writeReg64_gpr, h2_x19]) hRow2.1 hRow2.2.1 ?_
  refine ls_ldr64 852 .x7 (.gpr 19#5) 0xd8#64 (cfgPtr + 0xd8#64) (BitVec.ofNat 64 cosRelOff)
    (by simp [hrun2]) rfl hcode2 (by simp [readReg64_writeReg64_gpr, h2_x19]) hCosOff2.1 hCosOff2.2.1 ?_
  refine ls_addRegLsl 853 .x7 .x7 (.gpr 22#5) 0 cosBase (by simp [hrun2]) rfl hcode2
    (by simp [readReg64_writeReg64_gpr, h2_x22, cosBase, BitVec.add_comm]) ?_
  refine ls_ldr64 854 .x8 (.gpr 19#5) 0xe0#64 (cfgPtr + 0xe0#64) (BitVec.ofNat 64 sinRelOff)
    (by simp [hrun2]) rfl hcode2 (by simp [readReg64_writeReg64_gpr, h2_x19]) hSinOff2.1 hSinOff2.2.1 ?_
  refine ls_addRegLsl 855 .x8 .x8 (.gpr 22#5) 0 sinBase (by simp [hrun2]) rfl hcode2
    (by simp [readReg64_writeReg64_gpr, h2_x22, sinBase, BitVec.add_comm]) ?_
  refine ls_movz 856 .x10 0#16 0 0#64 (by simp [hrun2]) rfl hcode2 ?_
  apply srv_with_state; intro s3 hs3
  have h3_mem : s3.cpu.mem = s2.cpu.mem := by rw [hs3]; rfl
  refine pack_rope_pre_outer_spec prefillLen (s := s3) (cfgPtr := cfgPtr) (cosBase := cosBase) (sinBase := sinBase)
    (cosScratch := cosScratch) (sinScratch := sinScratch) (retPc := retPc)
    (t := 0) (startPos := startPos) (prefillLen := prefillLen) (halfHeadDim := halfHeadDim) (rowBytes := rowBytes)
    (by omega) h2p hRowLt hPosMul hMulLt hDisjCS
    (fun t _ ht => hDisjSrc t ht)
    (by rw [hs3]; simp [hrun2]) (by rw [hs3]; rfl) (h3_mem ▸ hcode2)
    (by rw [hs3]; simp [readReg64_writeReg64_gpr, h2_x3])
    (by rw [hs3]; simp [readReg64_writeReg64_gpr, h2_x4])
    (by rw [hs3]; simp [readReg64_writeReg64_gpr])
    (by rw [hs3]; simp [readReg64_writeReg64_gpr])
    (by rw [hs3]; simp [readReg64_writeReg64_gpr])
    (by rw [hs3]; simp [readReg64_writeReg64_gpr])
    (by rw [hs3]; simp [readReg64_writeReg64_gpr])
    (by rw [hs3]; simp [readReg64_writeReg64_gpr, h2_x19])
    (by rw [hs3]; simp [readReg64_writeReg64_gpr, h2_x29])
    (h3_mem ▸ hCosDst.of_frame hf12) (h3_mem ▸ hSinDst.of_frame hf12)
    (fun t _ ht => ⟨by rw [h3_mem]; exact hf12.canRead (hcrCS t ht).1,
                     by rw [h3_mem]; exact hf12.canRead (hcrCS t ht).2⟩)
    (by rw [h3_mem]; exact hf12.canWrite hcwCos) (by rw [h3_mem]; exact hf12.canWrite hcwSin) ?_
  intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
  refine hcont s' hrun' hpc' (hf12.trans (h3_mem ▸ hf')) ?_ ?_ ?_
    (hos'.trans (by rw [hs3]; exact hos2.trans hos1)) (hdev'.trans (by rw [hs3]; exact hdev2.trans hdev1)) ?_
  · intro t ht d hd
    rcases hvals' t (Nat.zero_le _) ht d hd with ⟨hvC, hvS⟩
    constructor
    · rw [hvC, h3_mem]; refine read16_eq_of_read8 fun k hk => ?_
      rw [bv64_add_ofNat_eq, show 2 * ((startPos + t) * halfHeadDim) + 2 * d + k =
          2 * ((startPos + t) * halfHeadDim) + (2 * d + k) by omega,
          houtS _ fun i hi => (hDisjSrc t ht d hd k hk i (by omega)).2.1,
          houtC _ fun i hi => (hDisjSrc t ht d hd k hk i (by omega)).1]
    · rw [hvS, h3_mem]; refine read16_eq_of_read8 fun k hk => ?_
      rw [bv64_add_ofNat_eq, show 2 * ((startPos + t) * halfHeadDim) + 2 * d + k =
          2 * ((startPos + t) * halfHeadDim) + (2 * d + k) by omega,
          houtS _ fun i hi => (hDisjSrc t ht d hd k hk i (by omega)).2.2.2,
          houtC _ fun i hi => (hDisjSrc t ht d hd k hk i (by omega)).2.2.1]
  · intro d hd b hb1 hb2
    have hltB : d * rowBytes + b < halfHeadDim * rowBytes := by
      have h1 : (d + 1) * rowBytes ≤ halfHeadDim * rowBytes := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hltT : ∀ t < prefillLen, ∀ d' < halfHeadDim, ∀ k < 2, d' * rowBytes + 2 * t + k < halfHeadDim * rowBytes :=
      fun t ht d' hd' k hk => by
        have h1 : (d' + 1) * rowBytes ≤ halfHeadDim * rowBytes := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
    have hneCell : ∀ t < prefillLen, ∀ d' < halfHeadDim, ∀ k < 2, d * rowBytes + b ≠ d' * rowBytes + 2 * t + k :=
      fun t ht d' hd' k hk => by
        by_cases hdeq : d = d'
        · subst hdeq; omega
        · rcases Nat.lt_or_gt_of_ne hdeq with hlt' | hgt'
          · have : (d + 1) * rowBytes ≤ d' * rowBytes := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          · have : (d' + 1) * rowBytes ≤ d * rowBytes := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
    constructor
    · rw [hout' _ (fun t _ ht d' hd' k hk => bv64_add_ne_of_lt (by omega) (by have := hltT t ht d' hd' k hk; omega) (hneCell t ht d' hd' k hk))
            (fun t _ ht d' hd' k hk => hDisjCS _ hltB _ (hltT t ht d' hd' k hk)), h3_mem,
          houtS _ fun i hi => hDisjCS _ hltB i (by omega)]
      exact hzeroC (d * rowBytes + b) (by omega)
    · rw [hout' _ (fun t _ ht d' hd' k hk => (hDisjCS _ (hltT t ht d' hd' k hk) _ hltB).symm)
            (fun t _ ht d' hd' k hk => bv64_add_ne_of_lt (by omega) (by have := hltT t ht d' hd' k hk; omega) (hneCell t ht d' hd' k hk)), h3_mem]
      exact hzeroS (d * rowBytes + b) (by omega)
  · intro a haC haS
    have hltT : ∀ t < prefillLen, ∀ d' < halfHeadDim, ∀ k < 2, d' * rowBytes + 2 * t + k < halfHeadDim * rowBytes :=
      fun t ht d' hd' k hk => by
        have h1 : (d' + 1) * rowBytes ≤ halfHeadDim * rowBytes := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
    rw [hout' a (fun t _ ht d' hd' k hk => haC _ (hltT t ht d' hd' k hk))
          (fun t _ ht d' hd' k hk => haS _ (hltT t ht d' hd' k hk)), h3_mem,
        houtS a (fun j hj => haS j (by omega)), houtC a (fun j hj => haC j (by omega))]
  · intro r hr1 hr2
    rw [hreg' r hr1 hr2, hs3]
    have hne := reg_ne_of_range hr1 hr2
    simp only [setPC_readReg64, readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 10 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 8 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 7 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 6 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 5 (Or.inl (by omega)) (by omega)), Bool.false_eq_true, ↓reduceIte]
    rw [h2_reg r (hne 0 (Or.inl (by omega)) (by omega)) (hne 1 (Or.inl (by omega)) (by omega))
          (hne 30 (Or.inr (by omega)) (by omega)),
        hreg1 r (hne 0 (Or.inl (by omega)) (by omega)) (hne 1 (Or.inl (by omega)) (by omega))]
    simp [readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 29 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 4 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 3 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 1 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 0 (Or.inl (by omega)) (by omega))]



end Vane.Proofs.Elf.LlmHostPack
