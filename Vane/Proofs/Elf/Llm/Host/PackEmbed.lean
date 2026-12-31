module

public import Vane.Proofs.Elf.Llm.Host.PackHelpers
import all Vane.Proofs.Elf.Llm.StepRules
import Vane.Proofs.Elf.Server.Inv
import Vane.Proofs.Elf.ServerStepComb
public section

/-!
# Host Embed Packing (`Vane.Proofs.Elf.LlmHostPackEmbed`)

`fn_pack_embed_decode_spec` and `fn_pack_embed_prefill_spec`.
Submodule of `Vane.Proofs.Elf.LlmHostPack`.
-/
namespace Vane.Proofs.Elf.LlmHostPack

open Arm64
open Vane.Elf
open Vane.Spec
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.LlmLeafLoops
-- ============================================================================
-- 2. `fn_pack_embed_decode` (`pcAt 756..776`)
-- ============================================================================

private theorem pack_emb_dec_loop_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (rem : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {src dst retPc : BitVec 64},
      64 * rem < 2 ^ 64 →
      (∀ i < rem, ∀ k < 2, ∀ j < rem, ∀ b < 2,
        src + BitVec.ofNat 64 (2 * i + k) ≠ dst + BitVec.ofNat 64 (64 * j + b)) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 768 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x4 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 .x6 = src →
      s.cpu.readReg64 .x7 = dst →
      s.cpu.readReg64 (.gpr 29#5) = retPc →
      s.cpu.mem.canRead src (2 * rem) = true →
      s.cpu.mem.canWrite dst (64 * rem) = true →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = retPc →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ d < rem, s'.cpu.mem.read16 (dst + BitVec.ofNat 64 (64 * d)) =
          s.cpu.mem.read16 (src + BitVec.ofNat 64 (2 * d))) →
        (∀ a, (∀ d < rem, ∀ k < 2, a ≠ dst + BitVec.ofNat 64 (64 * d + k)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction rem with
  | zero =>
    intro s tr src dst retPc _ _ hrun hpc hcode hx4 _ _ hx29 _ _ hcont
    refine ls_cbz_true 768 775 .x4 0x1c#64 hrun hpc hcode (by simpa using hx4) ?_
    refine ls_movReg 775 (.gpr 30#5) (.gpr 29#5) retPc (by simp [hrun]) rfl hcode (by simp [hx29]) ?_
    refine ls_ret 776 retPc (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr]) ?_
    refine hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun _ h => by omega) (fun _ _ => rfl) rfl rfl ?_
    intro r hr1 hr2
    have hne30 := reg_ne_of_range hr1 hr2 30 (Or.inr (by omega)) (by omega)
    have hne31 := reg_ne_of_range hr1 hr2 31 (Or.inr (by omega)) (by omega)
    simp [readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hne30]
  | succ rem' ih =>
    intro s tr src dst retPc h64Lt hdisj hrun hpc hcode hx4 hx6 hx7 hx29 hcr hcw hcont
    have hne0 : BitVec.ofNat 64 (rem' + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64)] at this; omega
    have hcrSp : s.cpu.mem.canRead src 2 = true ∧ s.cpu.mem.canRead (src + 2#64) (2 * rem') = true := by
      have h := canRead_split_add (a := 2) (b := 2 * rem') (by simpa [Nat.mul_add, Nat.add_comm] using hcr)
      exact ⟨h.1, by simpa using h.2⟩
    have hcwSp : s.cpu.mem.canWrite dst 2 = true ∧ s.cpu.mem.canWrite (dst + 64#64) (64 * rem') = true := by
      have h1 := canWrite_split_add (a := 64) (b := 64 * rem') (by simpa [Nat.mul_add, Nat.add_comm] using hcw)
      exact ⟨(canWrite_split_add (a := 2) (b := 62) (by simpa using h1.1)).1, by simpa using h1.2⟩
    let u := s.cpu.mem.read16 src
    refine ls_cbz_false 768 .x4 0x1c#64 hrun hpc hcode (by rw [hx4]; exact hne0) ?_
    refine ls_ldrh 769 .x9 .x6 0#64 src u (by simp [hrun]) rfl hcode (by simp [hx6]) hcrSp.1 rfl ?_
    refine ls_strh 770 .x9 .x7 0#64 dst u (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx7]) (by simp [readReg64_writeReg64_gpr]) hcwSp.1 ?_
    have hf1 := memFramePreserved_write16 (m := s.cpu.mem) (addr := dst) u hcwSp.1
    have hcode1 := hf1.codeLoaded hcode
    refine ls_addImm 771 .x6 .x6 2#12 false (src + 2#64) (by simp [hrun]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr, hx6]) ?_
    refine ls_addImm 772 .x7 .x7 64#12 false (dst + 64#64) (by simp [hrun]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr, hx7]) ?_
    refine ls_subImm 773 .x4 .x4 1#12 false (BitVec.ofNat 64 rem') (by simp [hrun]) rfl hcode1
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            show (4#5 == 31#5) = false by decide, show (4#5 == 7#5) = false by decide,
            show (4#5 == 6#5) = false by decide, show (4#5 == 9#5) = false by decide,
            Bool.false_eq_true, ↓reduceIte, setMem_readReg64, hx4,
            show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
          rw [bv64_sub_ofNat (by omega) (by omega)]; congr 1) ?_
    refine ls_b 774 768 0xffffffffffffffe8#64 (by simp [hrun]) rfl hcode1 ?_
    apply srv_with_state; intro s1 hs1
    have h1_mem : s1.cpu.mem = s.cpu.mem.write16 dst u := by rw [hs1]; rfl
    refine ih (s := s1) (src := src + 2#64) (dst := dst + 64#64) (retPc := retPc) (by omega)
      (fun i hi k hk j hj b hb heq => by
        rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
            show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl,
            bv64_add_ofNat_eq, bv64_add_ofNat_eq] at heq
        have h1 : 2 + (2 * i + k) = 2 * (i + 1) + k := by omega
        have h2 : 64 + (64 * j + b) = 64 * (j + 1) + b := by omega
        rw [h1, h2] at heq
        exact hdisj (i + 1) (Nat.succ_lt_succ hi) k hk (j + 1) (Nat.succ_lt_succ hj) b hb heq)
      (by rw [hs1]; simp [hrun]) (by rw [hs1]; rfl) (h1_mem ▸ hcode1)
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx29])
      (by rw [h1_mem]; exact hf1.canRead hcrSp.2)
      (by rw [h1_mem]; exact hf1.canWrite hcwSp.2) ?_
    intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
    refine hcont s' hrun' hpc' (hf1.trans (h1_mem ▸ hf')) ?_ ?_
      (hos'.trans (by rw [hs1]; rfl)) (hdev'.trans (by rw [hs1])) ?_
    · intro d hd
      cases d with
      | zero =>
        simp only [Nat.mul_zero, BitVec.add_zero]
        have heq := read16_eq_of_read8 (m1 := s'.cpu.mem) (m2 := s1.cpu.mem) (addr := dst) fun k hk =>
          hout' (dst + BitVec.ofNat 64 k) fun j hj b hb hEq => by
            rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, bv64_add_ofNat_eq] at hEq
            exact bv64_add_ne_of_lt (by omega) (by omega) (by omega) hEq
        rw [heq, h1_mem, read16_write16_self]
      | succ d' =>
        have hd' : d' < rem' := by omega
        have hda : dst + BitVec.ofNat 64 (64 * (d' + 1)) = dst + 64#64 + BitVec.ofNat 64 (64 * d') := by
          rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, bv64_add_ofNat_eq]; congr 2; omega
        have hsa : src + BitVec.ofNat 64 (2 * (d' + 1)) = src + 2#64 + BitVec.ofNat 64 (2 * d') := by
          rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_add_ofNat_eq]; congr 2; omega
        rw [hda, hsa, hvals' d' hd', h1_mem]
        exact read16_write16_ne_range s.cpu.mem u fun k hk b hb hEq => by
          rw [← hsa, bv64_add_ofNat_eq] at hEq
          exact hdisj (d' + 1) hd k hk 0 (Nat.zero_lt_succ _) b hb (by simpa using hEq)
    · intro a ha
      rw [hout' a fun j hj b hb hEq => by
        rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, bv64_add_ofNat_eq] at hEq
        have h2 : 64 + (64 * j + b) = 64 * (j + 1) + b := by omega
        rw [h2] at hEq; exact ha (j + 1) (Nat.succ_lt_succ hj) b hb hEq, h1_mem]
      exact read8_write16_ne s.cpu.mem u fun b hb => by simpa using ha 0 (Nat.zero_lt_succ _) b hb
    · intro r hr1 hr2
      rw [hreg' r hr1 hr2, hs1]
      have hne4 := reg_ne_of_range hr1 hr2 4 (Or.inl (by omega)) (by omega)
      have hne6 := reg_ne_of_range hr1 hr2 6 (Or.inl (by omega)) (by omega)
      have hne7 := reg_ne_of_range hr1 hr2 7 (Or.inl (by omega)) (by omega)
      have hne9 := reg_ne_of_range hr1 hr2 9 (Or.inl (by omega)) (by omega)
      have hne31 := reg_ne_of_range hr1 hr2 31 (Or.inr (by omega)) (by omega)
      simp [readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hne4,
        beq_false_of_ne hne6, beq_false_of_ne hne7, beq_false_of_ne hne9]

/-- Exact specification of `fn_pack_embed_decode` (`pcAt 756`): zeroes `64 * hiddenSize` bytes
    at `xBufAAddr`, then scatters `hiddenSize` halfwords from `weightsBase + embedRelOff + tokenId * 2 * hiddenSize`
    at 64 B stride into `xBufAAddr` (leaving bytes `2..63` of each row zeroed). -/
theorem fn_pack_embed_decode_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    {cfgPtr weightsBase xBufAAddr retPc : BitVec 64}
    {tokenId hiddenSize embedRelOff : Nat}
    (h64Lt : 64 * hiddenSize < 2 ^ 64)
    (hOffLt : tokenId * (2 * hiddenSize) + embedRelOff < 2 ^ 64)
    (hDisj : ∀ i < hiddenSize, ∀ k < 2, ∀ j < 64 * hiddenSize,
      weightsBase + BitVec.ofNat 64 (embedRelOff + tokenId * (2 * hiddenSize) + (2 * i + k)) ≠
        xBufAAddr + BitVec.ofNat 64 j)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 756)
    (hcode : LlmCodeLoaded s.cpu.mem)
    (hx0 : s.cpu.readReg64 .x0 = BitVec.ofNat 64 tokenId)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = cfgPtr)
    (hx22 : s.cpu.readReg64 (.gpr 22#5) = weightsBase)
    (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hX : FrozenRead64 s.cpu.mem (cfgPtr + 0xe8#64) xBufAAddr)
    (hXBytes : FrozenRead64 s.cpu.mem (cfgPtr + 0x160#64) (BitVec.ofNat 64 (64 * hiddenSize)))
    (hH : FrozenRead64 s.cpu.mem (cfgPtr + 0xa8#64) (BitVec.ofNat 64 hiddenSize))
    (hEmb : FrozenRead64 s.cpu.mem (cfgPtr + 0xd0#64) (BitVec.ofNat 64 embedRelOff))
    (hcrSrc : s.cpu.mem.canRead (weightsBase + BitVec.ofNat 64 (embedRelOff + tokenId * (2 * hiddenSize))) (2 * hiddenSize) = true)
    (hcwDst : s.cpu.mem.canWrite xBufAAddr (64 * hiddenSize) = true)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = retPc →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      (∀ d < hiddenSize,
        s'.cpu.mem.read16 (xBufAAddr + BitVec.ofNat 64 (64 * d)) =
          s.cpu.mem.read16 (weightsBase + BitVec.ofNat 64 (embedRelOff + tokenId * (2 * hiddenSize) + 2 * d))) →
      (∀ d < hiddenSize, ∀ b, 2 ≤ b → b < 64 →
        s'.cpu.mem.read8 (xBufAAddr + BitVec.ofNat 64 (64 * d + b)) = 0#8) →
      (∀ a, (∀ j < 64 * hiddenSize, a ≠ xBufAAddr + BitVec.ofNat 64 j) →
        s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  let srcPtr := weightsBase + BitVec.ofNat 64 (embedRelOff + tokenId * (2 * hiddenSize))
  have h8q : 8 * (8 * hiddenSize) = 64 * hiddenSize := by omega
  refine ls_movReg 756 (.gpr 29#5) (.gpr 30#5) retPc hrun hpc hcode hlr ?_
  refine ls_movReg 757 .x3 .x0 (BitVec.ofNat 64 tokenId) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hx0]) ?_
  refine ls_ldr64 758 .x0 (.gpr 19#5) 0xe8#64 (cfgPtr + 0xe8#64) xBufAAddr
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hX.1 hX.2.1 ?_
  refine ls_ldr64 759 .x1 (.gpr 19#5) 0x160#64 (cfgPtr + 0x160#64) (BitVec.ofNat 64 (64 * hiddenSize))
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hXBytes.1 hXBytes.2.1 ?_
  refine ls_bl 760 527 0xfffffffffffffc5c#64 (by simp [hrun]) rfl hcode ?_
  refine fn_memzero8_spec (8 * hiddenSize) (dst := xBufAAddr) (retPc := pcAt 761) (by omega)
    (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, h8q])
    (by simp [readReg64_writeReg64_gpr])
    (by rw [h8q]; exact hcwDst) ?_
  intro s1 hrun1 hpc1 hf1 hzero1 hout1 hos1 hdev1 hreg1
  simp only [setPC_mem, writeReg64_mem] at hf1 hout1
  have hcode1 := hf1.codeLoaded hcode
  have hH1 := hH.of_frame hf1; have hEmb1 := hEmb.of_frame hf1; have hX1 := hX.of_frame hf1
  have h1_x3 : s1.cpu.readReg64 .x3 = BitVec.ofNat 64 tokenId := by
    rw [hreg1 3#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr]
  have h1_x19 : s1.cpu.readReg64 (.gpr 19#5) = cfgPtr := by
    rw [hreg1 19#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hx19]
  have h1_x22 : s1.cpu.readReg64 (.gpr 22#5) = weightsBase := by
    rw [hreg1 22#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hx22]
  have h1_x29 : s1.cpu.readReg64 (.gpr 29#5) = retPc := by
    rw [hreg1 29#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr]
  refine ls_ldr64 761 .x4 (.gpr 19#5) 0xa8#64 (cfgPtr + 0xa8#64) (BitVec.ofNat 64 hiddenSize)
    hrun1 hpc1 hcode1 (by simp [h1_x19]) hH1.1 hH1.2.1 ?_
  refine ls_addRegLsl 762 .x5 .x4 .x4 0 (BitVec.ofNat 64 (2 * hiddenSize)) (by simp [hrun1]) rfl hcode1
    (by simp [readReg64_writeReg64_gpr, bv64_add_self_ofNat]) ?_
  refine ls_mul 763 .x6 .x3 .x5 (BitVec.ofNat 64 (tokenId * (2 * hiddenSize))) (by simp [hrun1]) rfl hcode1
    (by simp [readReg64_writeReg64_gpr, h1_x3]; exact bv64_mul_ofNat (by omega)) ?_
  refine ls_ldr64 764 .x7 (.gpr 19#5) 0xd0#64 (cfgPtr + 0xd0#64) (BitVec.ofNat 64 embedRelOff)
    (by simp [hrun1]) rfl hcode1 (by simp [readReg64_writeReg64_gpr, h1_x19]) hEmb1.1 hEmb1.2.1 ?_
  refine ls_addRegLsl 765 .x6 .x6 .x7 0 (BitVec.ofNat 64 (embedRelOff + tokenId * (2 * hiddenSize)))
    (by simp [hrun1]) rfl hcode1 (by simp [readReg64_writeReg64_gpr, bv64_add_ofNat_pack, Nat.add_comm]) ?_
  refine ls_addRegLsl 766 .x6 .x6 (.gpr 22#5) 0 srcPtr (by simp [hrun1]) rfl hcode1
    (by simp [readReg64_writeReg64_gpr, h1_x22, srcPtr, BitVec.add_comm]) ?_
  refine ls_ldr64 767 .x7 (.gpr 19#5) 0xe8#64 (cfgPtr + 0xe8#64) xBufAAddr
    (by simp [hrun1]) rfl hcode1 (by simp [readReg64_writeReg64_gpr, h1_x19]) hX1.1 hX1.2.1 ?_
  apply srv_with_state; intro s2 hs2
  have h2_mem : s2.cpu.mem = s1.cpu.mem := by rw [hs2]; rfl
  refine pack_emb_dec_loop_spec hiddenSize (s := s2) (src := srcPtr) (dst := xBufAAddr) (retPc := retPc) h64Lt
    (fun i hi k hk j hj b hb => by
      dsimp only [srcPtr]; rw [bv64_add_ofNat_eq]
      exact hDisj i hi k hk (64 * j + b) (by omega))
    (by rw [hs2]; simp [hrun1]) (by rw [hs2]; rfl) (h2_mem ▸ hcode1)
    (by rw [hs2]; simp [readReg64_writeReg64_gpr])
    (by rw [hs2]; simp [readReg64_writeReg64_gpr])
    (by rw [hs2]; simp [readReg64_writeReg64_gpr])
    (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_x29])
    (by rw [h2_mem]; exact hf1.canRead hcrSrc) (by rw [h2_mem]; exact hf1.canWrite hcwDst) ?_
  intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
  refine hcont s' hrun' hpc' (hf1.trans (h2_mem ▸ hf')) ?_ ?_ ?_
    (hos'.trans (by rw [hs2]; exact hos1)) (hdev'.trans (by rw [hs2]; exact hdev1)) ?_
  · intro d hd
    rw [hvals' d hd, h2_mem]
    dsimp only [srcPtr]; rw [bv64_add_ofNat_eq]
    refine read16_eq_of_read8 fun k hk => ?_
    rw [bv64_add_ofNat_eq]
    have hEq : embedRelOff + tokenId * (2 * hiddenSize) + 2 * d + k =
        embedRelOff + tokenId * (2 * hiddenSize) + (2 * d + k) := by omega
    rw [hEq]
    exact hout1 _ fun j hj => hDisj d hd k hk j (by omega)
  · intro d hd b hb2 hb64
    rw [hout' _ fun d' hd' k hk hEq => bv64_add_ne_of_lt (by omega) (by omega) (by omega) hEq, h2_mem]
    exact hzero1 (64 * d + b) (by omega)
  · intro a ha
    rw [hout' a fun d hd k hk => ha (64 * d + k) (by omega), h2_mem]
    exact hout1 a fun j hj => ha j (by omega)
  · intro r hr1 hr2
    rw [hreg' r hr1 hr2, hs2]
    have hne : ∀ k, (k < 16 ∨ 29 ≤ k) → k < 32 → r ≠ BitVec.ofNat 5 k := reg_ne_of_range hr1 hr2
    simp only [setPC_readReg64, readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 7 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 6 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 5 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 4 (Or.inl (by omega)) (by omega)),
      Bool.false_eq_true, ↓reduceIte]
    rw [hreg1 r (hne 0 (Or.inl (by omega)) (by omega)) (hne 1 (Or.inl (by omega)) (by omega))]
    simp [readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 29 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 3 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 1 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 0 (Or.inl (by omega)) (by omega))]

-- ============================================================================
-- 3. `fn_pack_embed_prefill` (`pcAt 777..808`)
-- ============================================================================

private theorem pack_emb_pre_inner_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (rem : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {src dst : BitVec 64} {rowBytes : Nat},
      2 ≤ rowBytes →
      rem * rowBytes < 2 ^ 64 →
      (∀ i < rem, ∀ k < 2, ∀ j < rem, ∀ b < 2,
        src + BitVec.ofNat 64 (2 * i + k) ≠ dst + BitVec.ofNat 64 (j * rowBytes + b)) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 798 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x8 = BitVec.ofNat 64 rowBytes →
      s.cpu.readReg64 .x11 = src →
      s.cpu.readReg64 .x12 = dst →
      s.cpu.readReg64 .x13 = BitVec.ofNat 64 rem →
      s.cpu.mem.canRead src (2 * rem) = true →
      (∀ d < rem, s.cpu.mem.canWrite (dst + BitVec.ofNat 64 (d * rowBytes)) 2 = true) →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = pcAt 805 →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ d < rem, s'.cpu.mem.read16 (dst + BitVec.ofNat 64 (d * rowBytes)) =
          s.cpu.mem.read16 (src + BitVec.ofNat 64 (2 * d))) →
        (∀ a, (∀ d < rem, ∀ k < 2, a ≠ dst + BitVec.ofNat 64 (d * rowBytes + k)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction rem with
  | zero =>
    intro s tr src dst rowBytes _ _ _ hrun hpc hcode _ _ _ hx13 _ _ hcont
    refine ls_cbz_true 798 805 .x13 0x1c#64 hrun hpc hcode (by simpa using hx13) ?_
    exact hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun _ h => by omega) (fun _ _ => rfl) rfl rfl (fun _ _ _ _ _ => rfl)
  | succ rem' ih =>
    intro s tr src dst rowBytes hrb2 hMulLt hdisj hrun hpc hcode hx8 hx11 hx12 hx13 hcr hcw hcont
    have hRemLt : rem' + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by omega)) hMulLt
    have hne0 : BitVec.ofNat 64 (rem' + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hRemLt] at this; omega
    have hcrSp : s.cpu.mem.canRead src 2 = true ∧ s.cpu.mem.canRead (src + 2#64) (2 * rem') = true := by
      have h := canRead_split_add (a := 2) (b := 2 * rem') (by simpa [Nat.mul_add, Nat.add_comm] using hcr)
      exact ⟨h.1, by simpa using h.2⟩
    have hcw0 : s.cpu.mem.canWrite dst 2 = true := by simpa using hcw 0 (Nat.zero_lt_succ _)
    let u := s.cpu.mem.read16 src
    refine ls_cbz_false 798 .x13 0x1c#64 hrun hpc hcode (by rw [hx13]; exact hne0) ?_
    refine ls_ldrh 799 .x14 .x11 0#64 src u (by simp [hrun]) rfl hcode (by simp [hx11]) hcrSp.1 rfl ?_
    refine ls_strh 800 .x14 .x12 0#64 dst u (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx12]) (by simp [readReg64_writeReg64_gpr]) hcw0 ?_
    have hf1 := memFramePreserved_write16 (m := s.cpu.mem) (addr := dst) u hcw0
    have hcode1 := hf1.codeLoaded hcode
    refine ls_addImm 801 .x11 .x11 2#12 false (src + 2#64) (by simp [hrun]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr, hx11]) ?_
    refine ls_addRegLsl 802 .x12 .x12 .x8 0 (dst + BitVec.ofNat 64 rowBytes) (by simp [hrun]) rfl hcode1
      (by simp [readReg64_writeReg64_gpr, hx12, hx8]) ?_
    refine ls_subImm 803 .x13 .x13 1#12 false (BitVec.ofNat 64 rem') (by simp [hrun]) rfl hcode1
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            show (13#5 == 31#5) = false by decide, show (13#5 == 12#5) = false by decide,
            show (13#5 == 11#5) = false by decide, show (13#5 == 14#5) = false by decide,
            Bool.false_eq_true, ↓reduceIte, setMem_readReg64, hx13,
            show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
          rw [bv64_sub_ofNat (by omega) (by omega)]; congr 1) ?_
    refine ls_b 804 798 0xffffffffffffffe8#64 (by simp [hrun]) rfl hcode1 ?_
    apply srv_with_state; intro s1 hs1
    have h1_mem : s1.cpu.mem = s.cpu.mem.write16 dst u := by rw [hs1]; rfl
    refine ih (s := s1) (src := src + 2#64) (dst := dst + BitVec.ofNat 64 rowBytes) (rowBytes := rowBytes)
      hrb2 (by have : rem' * rowBytes ≤ (rem' + 1) * rowBytes := Nat.mul_le_mul_right _ (by omega); omega)
      (fun i hi k hk j hj b hb heq => by
        rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl,
            bv64_add_ofNat_eq, bv64_add_ofNat_eq] at heq
        have h1 : 2 + (2 * i + k) = 2 * (i + 1) + k := by omega
        have h2 : rowBytes + (j * rowBytes + b) = (j + 1) * rowBytes + b := by rw [Nat.add_mul, Nat.one_mul]; omega
        rw [h1, h2] at heq
        exact hdisj (i + 1) (Nat.succ_lt_succ hi) k hk (j + 1) (Nat.succ_lt_succ hj) b hb heq)
      (by rw [hs1]; simp [hrun]) (by rw [hs1]; rfl) (h1_mem ▸ hcode1)
      (by rw [hs1]; simp [readReg64_writeReg64_gpr, hx8])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [hs1]; simp [readReg64_writeReg64_gpr])
      (by rw [h1_mem]; exact hf1.canRead hcrSp.2)
      (fun d hd => by
        rw [h1_mem, bv64_add_ofNat_eq]
        have h2 : rowBytes + d * rowBytes = (d + 1) * rowBytes := by rw [Nat.add_mul, Nat.one_mul]; omega
        rw [h2]; exact hf1.canWrite (hcw (d + 1) (Nat.succ_lt_succ hd))) ?_
    intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
    refine hcont s' hrun' hpc' (hf1.trans (h1_mem ▸ hf')) ?_ ?_
      (hos'.trans (by rw [hs1]; rfl)) (hdev'.trans (by rw [hs1])) ?_
    · intro d hd
      cases d with
      | zero =>
        simp only [Nat.zero_mul, Nat.mul_zero, BitVec.add_zero]
        have heq := read16_eq_of_read8 (m1 := s'.cpu.mem) (m2 := s1.cpu.mem) (addr := dst) fun k hk =>
          hout' (dst + BitVec.ofNat 64 k) fun j hj b hb hEq => by
            rw [bv64_add_ofNat_eq] at hEq
            have hlt : rowBytes + (j * rowBytes + b) < (rem' + 1) * rowBytes := by
              have h1 : (j + 1) * rowBytes ≤ rem' * rowBytes := Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at h1 ⊢; omega
            exact bv64_add_ne_of_lt (by omega) (by omega) (by omega) hEq
        rw [heq, h1_mem, read16_write16_self]
      | succ d' =>
        have hd' : d' < rem' := by omega
        have hda : dst + BitVec.ofNat 64 ((d' + 1) * rowBytes) =
            dst + BitVec.ofNat 64 rowBytes + BitVec.ofNat 64 (d' * rowBytes) := by
          rw [bv64_add_ofNat_eq]; congr 1; exact congrArg (BitVec.ofNat 64) (by rw [Nat.add_mul, Nat.one_mul]; omega)
        have hsa : src + BitVec.ofNat 64 (2 * (d' + 1)) = src + 2#64 + BitVec.ofNat 64 (2 * d') := by
          rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_add_ofNat_eq]; congr 2; omega
        rw [hda, hsa, hvals' d' hd', h1_mem]
        exact read16_write16_ne_range s.cpu.mem u fun k hk b hb hEq => by
          rw [← hsa, bv64_add_ofNat_eq] at hEq
          exact hdisj (d' + 1) hd k hk 0 (Nat.zero_lt_succ _) b hb (by simpa using hEq)
    · intro a ha
      rw [hout' a fun j hj b hb hEq => by
        rw [bv64_add_ofNat_eq] at hEq
        have h2 : rowBytes + (j * rowBytes + b) = (j + 1) * rowBytes + b := by rw [Nat.add_mul, Nat.one_mul]; omega
        rw [h2] at hEq; exact ha (j + 1) (Nat.succ_lt_succ hj) b hb hEq, h1_mem]
      exact read8_write16_ne s.cpu.mem u fun b hb => by simpa using ha 0 (Nat.zero_lt_succ _) b hb
    · intro r h11 h12 h13 h14
      rw [hreg' r h11 h12 h13 h14, hs1]
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h11,
          beq_false_of_ne h12, beq_false_of_ne h13, beq_false_of_ne h14]

private theorem pack_emb_pre_outer_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (remT : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {tokensPtr embedBase xBufAAddr retPc : BitVec 64}
      {t prefillLen hiddenSize rowBytes : Nat},
      t + remT = prefillLen →
      2 * prefillLen ≤ rowBytes →
      rowBytes < 2 ^ 64 →
      4 * prefillLen < 2 ^ 64 →
      hiddenSize * rowBytes < 2 ^ 64 →
      (∀ t', t ≤ t' → t' < prefillLen →
        (s.cpu.mem.read32 (tokensPtr + BitVec.ofNat 64 (4 * t'))).toNat * (2 * hiddenSize) < 2 ^ 64) →
      (∀ t', t ≤ t' → t' < prefillLen → ∀ b < 4, ∀ j < hiddenSize * rowBytes,
        tokensPtr + BitVec.ofNat 64 (4 * t' + b) ≠ xBufAAddr + BitVec.ofNat 64 j) →
      (∀ t', t ≤ t' → t' < prefillLen → ∀ d < hiddenSize, ∀ k < 2, ∀ j < hiddenSize * rowBytes,
        embedBase + BitVec.ofNat 64 ((s.cpu.mem.read32 (tokensPtr + BitVec.ofNat 64 (4 * t'))).toNat * (2 * hiddenSize) + (2 * d + k)) ≠
          xBufAAddr + BitVec.ofNat 64 j) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 790 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x3 = tokensPtr →
      s.cpu.readReg64 .x4 = BitVec.ofNat 64 prefillLen →
      s.cpu.readReg64 .x5 = BitVec.ofNat 64 hiddenSize →
      s.cpu.readReg64 .x6 = BitVec.ofNat 64 (2 * hiddenSize) →
      s.cpu.readReg64 .x7 = embedBase →
      s.cpu.readReg64 .x8 = BitVec.ofNat 64 rowBytes →
      s.cpu.readReg64 .x10 = BitVec.ofNat 64 t →
      s.cpu.readReg64 .x15 = xBufAAddr →
      s.cpu.readReg64 (.gpr 29#5) = retPc →
      (∀ t', t ≤ t' → t' < prefillLen → s.cpu.mem.canRead (tokensPtr + BitVec.ofNat 64 (4 * t')) 4 = true) →
      (∀ t', t ≤ t' → t' < prefillLen →
        s.cpu.mem.canRead (embedBase + BitVec.ofNat 64 ((s.cpu.mem.read32 (tokensPtr + BitVec.ofNat 64 (4 * t'))).toNat * (2 * hiddenSize))) (2 * hiddenSize) = true) →
      s.cpu.mem.canWrite xBufAAddr (hiddenSize * rowBytes) = true →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = retPc →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ t', t ≤ t' → t' < prefillLen → ∀ d < hiddenSize,
          s'.cpu.mem.read16 (xBufAAddr + BitVec.ofNat 64 (d * rowBytes + 2 * t')) =
            s.cpu.mem.read16 (embedBase + BitVec.ofNat 64 ((s.cpu.mem.read32 (tokensPtr + BitVec.ofNat 64 (4 * t'))).toNat * (2 * hiddenSize) + 2 * d))) →
        (∀ a, (∀ t', t ≤ t' → t' < prefillLen → ∀ d < hiddenSize, ∀ k < 2,
          a ≠ xBufAAddr + BitVec.ofNat 64 (d * rowBytes + 2 * t' + k)) →
          s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction remT with
  | zero =>
    intro s tr tokensPtr embedBase xBufAAddr retPc t prefillLen hiddenSize rowBytes
      htSum _ _ _ _ _ _ _ hrun hpc hcode _ hx4 _ _ _ _ hx10 _ hx29 _ _ _ hcont
    have htEq : t = prefillLen := by omega
    refine ls_cmpReg 790 .x10 .x4 hrun hpc hcode ?_
    refine ls_bCond_true 791 807 .CS 0x40#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, hx10, hx4, htEq, condHolds_hs_after_cmp64,
            decide_eq_true_eq]; exact Nat.le_refl _) ?_
    refine ls_movReg 807 (.gpr 30#5) (.gpr 29#5) retPc (by simp [hrun]) rfl hcode (by simp [hx29]) ?_
    refine ls_ret 808 retPc (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr]) ?_
    refine hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
      (fun _ h1 h2 => by omega) (fun _ _ => rfl) rfl rfl ?_
    intro r hr1 hr2
    have hne30 := reg_ne_of_range hr1 hr2 30 (Or.inr (by omega)) (by omega)
    have hne31 := reg_ne_of_range hr1 hr2 31 (Or.inr (by omega)) (by omega)
    simp [readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hne30]
  | succ remT' ih =>
    intro s tr tokensPtr embedBase xBufAAddr retPc t prefillLen hiddenSize rowBytes
      htSum h2p hRowLt h4p hMulLt hTokMul hDisjTok hDisjEmb hrun hpc hcode
      hx3 hx4 hx5 hx6 hx7 hx8 hx10 hx15 hx29 hcrTok hcrEmb hcwDst hcont
    have htl : t < prefillLen := by omega
    let tok32 : BitVec 32 := s.cpu.mem.read32 (tokensPtr + BitVec.ofNat 64 (4 * t))
    let srcPtr := embedBase + BitVec.ofNat 64 (tok32.toNat * (2 * hiddenSize))
    let dstPtr := xBufAAddr + BitVec.ofNat 64 (2 * t)
    have hTokExt : tok32.zeroExtend 64 = BitVec.ofNat 64 tok32.toNat := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have hCondF : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 t) (~~~(BitVec.ofNat 64 prefillLen)) true).2 = false := by
      rw [condHolds_hs_after_cmp64, decide_eq_false_iff_not, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    refine ls_cmpReg 790 .x10 .x4 hrun hpc hcode ?_
    refine ls_bCond_false 791 .CS 0x40#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, hx10, hx4]; exact hCondF) ?_
    refine ls_addRegLsl 792 .x11 .x3 .x10 2 (tokensPtr + BitVec.ofNat 64 (4 * t)) (by simp [hrun]) rfl hcode
      (by simp [hx3, hx10]; rw [bv64_shl2_ofNat (by omega)]) ?_
    refine ls_ldr32 793 .x11 .x11 0#64 (tokensPtr + BitVec.ofNat 64 (4 * t)) tok32 (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr]) (hcrTok t (Nat.le_refl _) htl) rfl ?_
    refine ls_mul 794 .x11 .x11 .x6 (BitVec.ofNat 64 (tok32.toNat * (2 * hiddenSize))) (by simp [hrun]) rfl hcode
      (by simp only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr,
            show (11#5 == 31#5) = false by decide, show (6#5 == 31#5) = false by decide,
            show (6#5 == 11#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx6]
          rw [hTokExt]; exact bv64_mul_ofNat (hTokMul t (Nat.le_refl _) htl)) ?_
    refine ls_addRegLsl 795 .x11 .x11 .x7 0 srcPtr (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx7, srcPtr, BitVec.add_comm]) ?_
    refine ls_addRegLsl 796 .x12 .x15 .x10 1 dstPtr (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx15, hx10, dstPtr]; rw [bv64_shl1_ofNat (by omega)]) ?_
    refine ls_movReg 797 .x13 .x5 (BitVec.ofNat 64 hiddenSize) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx5]) ?_
    refine pack_emb_pre_inner_spec hiddenSize (src := srcPtr) (dst := dstPtr) (rowBytes := rowBytes)
      (by omega) hMulLt
      (fun i hi k hk j hj b hb => by
        dsimp only [srcPtr, dstPtr]; rw [bv64_add_ofNat_eq, bv64_add_ofNat_eq]
        have hlt : 2 * t + (j * rowBytes + b) < hiddenSize * rowBytes := by
          have h1 : (j + 1) * rowBytes ≤ hiddenSize * rowBytes := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        exact hDisjEmb t (Nat.le_refl _) htl i hi k hk (2 * t + (j * rowBytes + b)) hlt)
      (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx8])
      (by simp [readReg64_writeReg64_gpr])
      (by simp [readReg64_writeReg64_gpr])
      (by simp [readReg64_writeReg64_gpr])
      (hcrEmb t (Nat.le_refl _) htl)
      (fun d hd => by
        dsimp only [dstPtr]; rw [bv64_add_ofNat_eq]
        have hfit : 2 * t + d * rowBytes + 2 ≤ hiddenSize * rowBytes := by
          have h1 : (d + 1) * rowBytes ≤ hiddenSize * rowBytes := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        exact canWrite_sub2 hcwDst hfit) ?_
    intro s1 hrun1 hpc1 hf1 hvals1 hout1 hos1 hdev1 hreg1
    have hcode1 := hf1.codeLoaded hcode
    have h1_reg : ∀ r : BitVec 5, r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h11 h12 h13 h14 => by
      rw [hreg1 r h11 h12 h13 h14]
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h11,
          beq_false_of_ne h12, beq_false_of_ne h13]
    refine ls_addImm 805 .x10 .x10 1#12 false (BitVec.ofNat 64 (t + 1)) hrun1 hpc1 hcode1
      (by rw [h1_reg 10#5 (by decide) (by decide) (by decide) (by decide), hx10]
          simp [show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_pack]) ?_
    refine ls_b 806 790 0xffffffffffffffc0#64 (by simp [hrun1]) rfl hcode1 ?_
    apply srv_with_state; intro s2 hs2
    have h2_mem : s2.cpu.mem = s1.cpu.mem := by rw [hs2]; rfl
    have hTokUnch : ∀ t', t + 1 ≤ t' → t' < prefillLen →
        s2.cpu.mem.read32 (tokensPtr + BitVec.ofNat 64 (4 * t')) =
        s.cpu.mem.read32 (tokensPtr + BitVec.ofNat 64 (4 * t')) := fun t' ht1 ht2 => by
      rw [h2_mem]
      refine read32_eq_of_read8 fun b hb => ?_
      rw [bv64_add_ofNat_eq]
      exact hout1 _ fun d hd k hk => by
        dsimp only [dstPtr]; rw [bv64_add_ofNat_eq]
        have hlt : 2 * t + (d * rowBytes + k) < hiddenSize * rowBytes := by
          have h1 : (d + 1) * rowBytes ≤ hiddenSize * rowBytes := Nat.mul_le_mul_right _ (by omega)
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        exact hDisjTok t' (by omega) ht2 b hb (2 * t + (d * rowBytes + k)) hlt
    refine ih (s := s2) (tokensPtr := tokensPtr) (embedBase := embedBase) (xBufAAddr := xBufAAddr)
      (retPc := retPc) (t := t + 1) (prefillLen := prefillLen) (hiddenSize := hiddenSize) (rowBytes := rowBytes)
      (by omega) h2p hRowLt h4p hMulLt
      (fun t' ht1 ht2 => by rw [hTokUnch t' ht1 ht2]; exact hTokMul t' (by omega) ht2)
      (fun t' ht1 ht2 => hDisjTok t' (by omega) ht2)
      (fun t' ht1 ht2 => by rw [hTokUnch t' ht1 ht2]; exact hDisjEmb t' (by omega) ht2)
      (by rw [hs2]; simp [hrun1]) (by rw [hs2]; rfl) (h2_mem ▸ hcode1)
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 3#5 (by decide) (by decide) (by decide) (by decide), hx3])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 4#5 (by decide) (by decide) (by decide) (by decide), hx4])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 5#5 (by decide) (by decide) (by decide) (by decide), hx5])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 6#5 (by decide) (by decide) (by decide) (by decide), hx6])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 7#5 (by decide) (by decide) (by decide) (by decide), hx7])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 8#5 (by decide) (by decide) (by decide) (by decide), hx8])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 15#5 (by decide) (by decide) (by decide) (by decide), hx15])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_reg 29#5 (by decide) (by decide) (by decide) (by decide), hx29])
      (fun t' ht1 ht2 => by rw [h2_mem]; exact hf1.canRead (hcrTok t' (by omega) ht2))
      (fun t' ht1 ht2 => by rw [hTokUnch t' ht1 ht2, h2_mem]; exact hf1.canRead (hcrEmb t' (by omega) ht2))
      (by rw [h2_mem]; exact hf1.canWrite hcwDst) ?_
    intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
    refine hcont s' hrun' hpc' (hf1.trans (h2_mem ▸ hf')) ?_ ?_
      (hos'.trans (by rw [hs2]; exact hos1)) (hdev'.trans (by rw [hs2]; exact hdev1)) ?_
    · intro t' ht1 ht2 d hd
      by_cases heq : t = t'
      · rcases heq with rfl
        have hEq1 : s'.cpu.mem.read16 (xBufAAddr + BitVec.ofNat 64 (d * rowBytes + 2 * t)) =
            s1.cpu.mem.read16 (xBufAAddr + BitVec.ofNat 64 (d * rowBytes + 2 * t)) :=
          read16_eq_of_read8 fun k hk => by
            rw [bv64_add_ofNat_eq, hout' _ fun t'' ht''1 ht''2 d'' hd'' b hb => by
              have hlt1 : d * rowBytes + 2 * t + k < hiddenSize * rowBytes := by
                have h1 : (d + 1) * rowBytes ≤ hiddenSize * rowBytes := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, Nat.one_mul] at h1; omega
              have hlt2 : d'' * rowBytes + 2 * t'' + b < hiddenSize * rowBytes := by
                have h1 : (d'' + 1) * rowBytes ≤ hiddenSize * rowBytes := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, Nat.one_mul] at h1; omega
              have hne : d * rowBytes + 2 * t + k ≠ d'' * rowBytes + 2 * t'' + b := by
                by_cases hdeq : d = d''
                · subst hdeq; omega
                · rcases Nat.lt_or_gt_of_ne hdeq with hlt' | hgt'
                  · have : (d + 1) * rowBytes ≤ d'' * rowBytes := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, Nat.one_mul] at this; omega
                  · have : (d'' + 1) * rowBytes ≤ d * rowBytes := Nat.mul_le_mul_right _ (by omega)
                    rw [Nat.add_mul, Nat.one_mul] at this; omega
              exact bv64_add_ne_of_lt (by omega) (by omega) hne, h2_mem]
        rw [hEq1]
        have hda : xBufAAddr + BitVec.ofNat 64 (d * rowBytes + 2 * t) = dstPtr + BitVec.ofNat 64 (d * rowBytes) := by
          dsimp only [dstPtr]; rw [bv64_add_ofNat_eq]; congr 2; omega
        have hsa : embedBase + BitVec.ofNat 64 (tok32.toNat * (2 * hiddenSize) + 2 * d) =
            srcPtr + BitVec.ofNat 64 (2 * d) := by
          dsimp only [srcPtr]; rw [bv64_add_ofNat_eq]
        rw [hda, hsa]; exact hvals1 d hd
      · rw [hvals' t' (by omega) ht2 d hd, hTokUnch t' (by omega) ht2, h2_mem]
        refine read16_eq_of_read8 fun k hk => ?_
        rw [bv64_add_ofNat_eq]
        exact hout1 _ fun d' hd' b hb => by
          dsimp only [dstPtr]; rw [bv64_add_ofNat_eq]
          have hlt : 2 * t + (d' * rowBytes + b) < hiddenSize * rowBytes := by
            have h1 : (d' + 1) * rowBytes ≤ hiddenSize * rowBytes := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          have hAssoc : (s.cpu.mem.read32 (tokensPtr + BitVec.ofNat 64 (4 * t'))).toNat * (2 * hiddenSize) + 2 * d + k =
              (s.cpu.mem.read32 (tokensPtr + BitVec.ofNat 64 (4 * t'))).toNat * (2 * hiddenSize) + (2 * d + k) := by omega
          rw [hAssoc]
          exact hDisjEmb t' (by omega) ht2 d hd k hk (2 * t + (d' * rowBytes + b)) hlt
    · intro a ha
      rw [hout' a fun t' ht1 ht2 d hd k hk => ha t' (by omega) ht2 d hd k hk, h2_mem]
      exact hout1 a fun d hd k hk => by
        dsimp only [dstPtr]; rw [bv64_add_ofNat_eq]
        have hEq : 2 * t + (d * rowBytes + k) = d * rowBytes + 2 * t + k := by omega
        rw [hEq]; exact ha t (Nat.le_refl _) htl d hd k hk
    · intro r hr1 hr2
      rw [hreg' r hr1 hr2, hs2]
      have hne := reg_ne_of_range hr1 hr2
      simp only [setPC_readReg64, readReg64_writeReg64_gpr,
        beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
        beq_false_of_ne (hne 10 (Or.inl (by omega)) (by omega)), Bool.false_eq_true, ↓reduceIte]
      exact h1_reg r (hne 11 (Or.inl (by omega)) (by omega)) (hne 12 (Or.inl (by omega)) (by omega))
        (hne 13 (Or.inl (by omega)) (by omega)) (hne 14 (Or.inl (by omega)) (by omega))

/-- Exact specification of `fn_pack_embed_prefill` (`pcAt 777`): zeroes `hiddenSize * rowBytes`
    bytes at `xBufAAddr`, then packs `prefillLen` token embeddings into the strided `(hiddenSize, rowBytes)`
    surface at `xBufAAddr`, leaving row padding `[2 * prefillLen, rowBytes)` zeroed. -/
theorem fn_pack_embed_prefill_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    {cfgPtr weightsBase tokensPtr xBufAAddr retPc : BitVec 64}
    {prefillLen hiddenSize embedRelOff rowBytes : Nat}
    (hMod8 : (hiddenSize * rowBytes) % 8 = 0)
    (h2p : 2 * prefillLen ≤ rowBytes)
    (hRowLt : rowBytes < 2 ^ 64)
    (h4p : 4 * prefillLen < 2 ^ 64)
    (hMulLt : hiddenSize * rowBytes < 2 ^ 64)
    (hTokMul : ∀ t < prefillLen,
      (s.cpu.mem.read32 (tokensPtr + BitVec.ofNat 64 (4 * t))).toNat * (2 * hiddenSize) < 2 ^ 64)
    (hDisjTok : ∀ t < prefillLen, ∀ b < 4, ∀ j < hiddenSize * rowBytes,
      tokensPtr + BitVec.ofNat 64 (4 * t + b) ≠ xBufAAddr + BitVec.ofNat 64 j)
    (hDisjEmb : ∀ t < prefillLen, ∀ d < hiddenSize, ∀ k < 2, ∀ j < hiddenSize * rowBytes,
      weightsBase + BitVec.ofNat 64 embedRelOff +
        BitVec.ofNat 64 ((s.cpu.mem.read32 (tokensPtr + BitVec.ofNat 64 (4 * t))).toNat * (2 * hiddenSize) + (2 * d + k)) ≠
        xBufAAddr + BitVec.ofNat 64 j)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 777)
    (hcode : LlmCodeLoaded s.cpu.mem)
    (hx0 : s.cpu.readReg64 .x0 = tokensPtr)
    (hx1 : s.cpu.readReg64 .x1 = BitVec.ofNat 64 prefillLen)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = cfgPtr)
    (hx22 : s.cpu.readReg64 (.gpr 22#5) = weightsBase)
    (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hX : FrozenRead64 s.cpu.mem (cfgPtr + 0xe8#64) xBufAAddr)
    (hXPre : FrozenRead64 s.cpu.mem (cfgPtr + 0x168#64) (BitVec.ofNat 64 (hiddenSize * rowBytes)))
    (hH : FrozenRead64 s.cpu.mem (cfgPtr + 0xa8#64) (BitVec.ofNat 64 hiddenSize))
    (hEmb : FrozenRead64 s.cpu.mem (cfgPtr + 0xd0#64) (BitVec.ofNat 64 embedRelOff))
    (hRow : FrozenRead64 s.cpu.mem (cfgPtr + 0x1d0#64) (BitVec.ofNat 64 rowBytes))
    (hcrTok : ∀ t < prefillLen, s.cpu.mem.canRead (tokensPtr + BitVec.ofNat 64 (4 * t)) 4 = true)
    (hcrEmb : ∀ t < prefillLen,
      s.cpu.mem.canRead (weightsBase + BitVec.ofNat 64 embedRelOff +
        BitVec.ofNat 64 ((s.cpu.mem.read32 (tokensPtr + BitVec.ofNat 64 (4 * t))).toNat * (2 * hiddenSize))) (2 * hiddenSize) = true)
    (hcwDst : s.cpu.mem.canWrite xBufAAddr (hiddenSize * rowBytes) = true)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = retPc →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      (∀ t < prefillLen, ∀ d < hiddenSize,
        s'.cpu.mem.read16 (xBufAAddr + BitVec.ofNat 64 (d * rowBytes + 2 * t)) =
          s.cpu.mem.read16 (weightsBase + BitVec.ofNat 64 embedRelOff +
            BitVec.ofNat 64 ((s.cpu.mem.read32 (tokensPtr + BitVec.ofNat 64 (4 * t))).toNat * (2 * hiddenSize) + 2 * d))) →
      (∀ d < hiddenSize, ∀ b, 2 * prefillLen ≤ b → b < rowBytes →
        s'.cpu.mem.read8 (xBufAAddr + BitVec.ofNat 64 (d * rowBytes + b)) = 0#8) →
      (∀ a, (∀ j < hiddenSize * rowBytes, a ≠ xBufAAddr + BitVec.ofNat 64 j) →
        s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  let embedBase := weightsBase + BitVec.ofNat 64 embedRelOff
  have h8q : 8 * (hiddenSize * rowBytes / 8) = hiddenSize * rowBytes := by omega
  refine ls_movReg 777 (.gpr 29#5) (.gpr 30#5) retPc hrun hpc hcode hlr ?_
  refine ls_movReg 778 .x3 .x0 tokensPtr (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx0]) ?_
  refine ls_movReg 779 .x4 .x1 (BitVec.ofNat 64 prefillLen) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hx1]) ?_
  refine ls_ldr64 780 .x0 (.gpr 19#5) 0xe8#64 (cfgPtr + 0xe8#64) xBufAAddr
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hX.1 hX.2.1 ?_
  refine ls_ldr64 781 .x1 (.gpr 19#5) 0x168#64 (cfgPtr + 0x168#64) (BitVec.ofNat 64 (hiddenSize * rowBytes))
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hXPre.1 hXPre.2.1 ?_
  refine ls_bl 782 527 0xfffffffffffffc04#64 (by simp [hrun]) rfl hcode ?_
  refine fn_memzero8_spec (hiddenSize * rowBytes / 8) (dst := xBufAAddr) (retPc := pcAt 783) (by omega)
    (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, h8q])
    (by simp [readReg64_writeReg64_gpr])
    (by rw [h8q]; exact hcwDst) ?_
  intro s1 hrun1 hpc1 hf1 hzero1 hout1 hos1 hdev1 hreg1
  simp only [setPC_mem, writeReg64_mem] at hf1 hout1
  have hcode1 := hf1.codeLoaded hcode
  have hH1 := hH.of_frame hf1; have hEmb1 := hEmb.of_frame hf1
  have hRow1 := hRow.of_frame hf1; have hX1 := hX.of_frame hf1
  have h1_x3 : s1.cpu.readReg64 .x3 = tokensPtr := by
    rw [hreg1 3#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr]
  have h1_x4 : s1.cpu.readReg64 .x4 = BitVec.ofNat 64 prefillLen := by
    rw [hreg1 4#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr]
  have h1_x19 : s1.cpu.readReg64 (.gpr 19#5) = cfgPtr := by
    rw [hreg1 19#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hx19]
  have h1_x22 : s1.cpu.readReg64 (.gpr 22#5) = weightsBase := by
    rw [hreg1 22#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr, hx22]
  have h1_x29 : s1.cpu.readReg64 (.gpr 29#5) = retPc := by
    rw [hreg1 29#5 (by decide) (by decide)]; simp [readReg64_writeReg64_gpr]
  have hTok1 : ∀ t < prefillLen,
      s1.cpu.mem.read32 (tokensPtr + BitVec.ofNat 64 (4 * t)) =
      s.cpu.mem.read32 (tokensPtr + BitVec.ofNat 64 (4 * t)) := fun t ht =>
    read32_eq_of_read8 fun b hb => by
      rw [bv64_add_ofNat_eq]; exact hout1 _ fun j hj => hDisjTok t ht b hb j (by omega)
  refine ls_ldr64 783 .x5 (.gpr 19#5) 0xa8#64 (cfgPtr + 0xa8#64) (BitVec.ofNat 64 hiddenSize)
    hrun1 hpc1 hcode1 (by simp [h1_x19]) hH1.1 hH1.2.1 ?_
  refine ls_addRegLsl 784 .x6 .x5 .x5 0 (BitVec.ofNat 64 (2 * hiddenSize)) (by simp [hrun1]) rfl hcode1
    (by simp [readReg64_writeReg64_gpr, bv64_add_self_ofNat]) ?_
  refine ls_ldr64 785 .x7 (.gpr 19#5) 0xd0#64 (cfgPtr + 0xd0#64) (BitVec.ofNat 64 embedRelOff)
    (by simp [hrun1]) rfl hcode1 (by simp [readReg64_writeReg64_gpr, h1_x19]) hEmb1.1 hEmb1.2.1 ?_
  refine ls_addRegLsl 786 .x7 .x7 (.gpr 22#5) 0 embedBase (by simp [hrun1]) rfl hcode1
    (by simp [readReg64_writeReg64_gpr, h1_x22, embedBase, BitVec.add_comm]) ?_
  refine ls_ldr64 787 .x8 (.gpr 19#5) 0x1d0#64 (cfgPtr + 0x1d0#64) (BitVec.ofNat 64 rowBytes)
    (by simp [hrun1]) rfl hcode1 (by simp [readReg64_writeReg64_gpr, h1_x19]) hRow1.1 hRow1.2.1 ?_
  refine ls_ldr64 788 .x15 (.gpr 19#5) 0xe8#64 (cfgPtr + 0xe8#64) xBufAAddr
    (by simp [hrun1]) rfl hcode1 (by simp [readReg64_writeReg64_gpr, h1_x19]) hX1.1 hX1.2.1 ?_
  refine ls_movz 789 .x10 0#16 0 0#64 (by simp [hrun1]) rfl hcode1 ?_
  apply srv_with_state; intro s2 hs2
  have h2_mem : s2.cpu.mem = s1.cpu.mem := by rw [hs2]; rfl
  refine pack_emb_pre_outer_spec prefillLen (s := s2) (tokensPtr := tokensPtr) (embedBase := embedBase)
    (xBufAAddr := xBufAAddr) (retPc := retPc) (t := 0) (prefillLen := prefillLen)
    (hiddenSize := hiddenSize) (rowBytes := rowBytes)
    (by omega) h2p hRowLt h4p hMulLt
    (fun t _ ht => by rw [h2_mem, hTok1 t ht]; exact hTokMul t ht)
    (fun t _ ht => hDisjTok t ht)
    (fun t _ ht => by rw [h2_mem, hTok1 t ht]; exact hDisjEmb t ht)
    (by rw [hs2]; simp [hrun1]) (by rw [hs2]; rfl) (h2_mem ▸ hcode1)
    (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_x3])
    (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_x4])
    (by rw [hs2]; simp [readReg64_writeReg64_gpr])
    (by rw [hs2]; simp [readReg64_writeReg64_gpr])
    (by rw [hs2]; simp [readReg64_writeReg64_gpr])
    (by rw [hs2]; simp [readReg64_writeReg64_gpr])
    (by rw [hs2]; simp [readReg64_writeReg64_gpr])
    (by rw [hs2]; simp [readReg64_writeReg64_gpr])
    (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_x29])
    (fun t _ ht => by rw [h2_mem]; exact hf1.canRead (hcrTok t ht))
    (fun t _ ht => by rw [h2_mem, hTok1 t ht]; exact hf1.canRead (hcrEmb t ht))
    (by rw [h2_mem]; exact hf1.canWrite hcwDst) ?_
  intro s' hrun' hpc' hf' hvals' hout' hos' hdev' hreg'
  refine hcont s' hrun' hpc' (hf1.trans (h2_mem ▸ hf')) ?_ ?_ ?_
    (hos'.trans (by rw [hs2]; exact hos1)) (hdev'.trans (by rw [hs2]; exact hdev1)) ?_
  · intro t ht d hd
    rw [hvals' t (Nat.zero_le _) ht d hd, h2_mem, hTok1 t ht]
    refine read16_eq_of_read8 fun k hk => ?_
    rw [bv64_add_ofNat_eq]
    have hAssoc : (s.cpu.mem.read32 (tokensPtr + BitVec.ofNat 64 (4 * t))).toNat * (2 * hiddenSize) + 2 * d + k =
        (s.cpu.mem.read32 (tokensPtr + BitVec.ofNat 64 (4 * t))).toNat * (2 * hiddenSize) + (2 * d + k) := by omega
    rw [hAssoc]
    exact hout1 _ fun j hj => hDisjEmb t ht d hd k hk j (by omega)
  · intro d hd b hb1 hb2
    rw [hout' _ fun t _ ht d' hd' k hk hEq => by
      have hlt1 : d * rowBytes + b < hiddenSize * rowBytes := by
        have h1 : (d + 1) * rowBytes ≤ hiddenSize * rowBytes := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hlt2 : d' * rowBytes + 2 * t + k < hiddenSize * rowBytes := by
        have h1 : (d' + 1) * rowBytes ≤ hiddenSize * rowBytes := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hne : d * rowBytes + b ≠ d' * rowBytes + 2 * t + k := by
        by_cases hdeq : d = d'
        · subst hdeq; omega
        · rcases Nat.lt_or_gt_of_ne hdeq with hlt' | hgt'
          · have : (d + 1) * rowBytes ≤ d' * rowBytes := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
          · have : (d' + 1) * rowBytes ≤ d * rowBytes := Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at this; omega
      exact bv64_add_ne_of_lt (by omega) (by omega) hne hEq, h2_mem]
    exact hzero1 (d * rowBytes + b) (by
      have h1 : (d + 1) * rowBytes ≤ hiddenSize * rowBytes := Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega)
  · intro a ha
    rw [hout' a fun t _ ht d hd k hk => by
      have hlt : d * rowBytes + 2 * t + k < hiddenSize * rowBytes := by
        have h1 : (d + 1) * rowBytes ≤ hiddenSize * rowBytes := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      exact ha (d * rowBytes + 2 * t + k) hlt, h2_mem]
    exact hout1 a fun j hj => ha j (by omega)
  · intro r hr1 hr2
    rw [hreg' r hr1 hr2, hs2]
    have hne := reg_ne_of_range hr1 hr2
    simp only [setPC_readReg64, readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 10 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 15 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 8 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 7 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 6 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 5 (Or.inl (by omega)) (by omega)), Bool.false_eq_true, ↓reduceIte]
    rw [hreg1 r (hne 0 (Or.inl (by omega)) (by omega)) (hne 1 (Or.inl (by omega)) (by omega))]
    simp [readReg64_writeReg64_gpr,
      beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 30 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 29 (Or.inr (by omega)) (by omega)),
      beq_false_of_ne (hne 4 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 3 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 1 (Or.inl (by omega)) (by omega)),
      beq_false_of_ne (hne 0 (Or.inl (by omega)) (by omega))]


end Vane.Proofs.Elf.LlmHostPack
