module

public import Vane.Proofs.Elf.Llm.LeafLoops.Mem
import all Vane.Proofs.Elf.Llm.StepRules
import Vane.Proofs.Elf.Llm.TopK.Props
import Vane.Proofs.Elf.Server.Inv
import Vane.Proofs.Elf.ServerStepComb

public section

/-!
# Leaf Subroutine Proofs (`Vane.Proofs.Elf.LlmLeafLoops`)

Proves exact Hoare-style demonic reachability specifications (`VaneServerStepReachesTrace`) for
the Level-3 leaf subroutines of `llmServerStartAsmItems`. The shared memory helpers and
`fn_memzero8` / `fn_memcpy8` specifications live in `LlmLeafLoopsMem`, the `fn_read_exact` /
`fn_write_exact` specifications in `LlmLeafLoopsIo`, and `fn_check_nan_canon_spec`
(`pcAt 589`) — bit-exact agreement with `firstNaNInSurface` and `canonicalizeNegZeroSurface`,
preserving `x15..x30` — is proved here.
-/
namespace Vane.Proofs.Elf.LlmLeafLoops

open AsmCore
open AsmCore.Process
open Arm64
open Vane.Elf
open Vane.Elf.AArch64
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.LlmTopKProps
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.LlmStepRules

-- ============================================================================
-- 5. `fn_check_nan_canon` (`pcAt 589`)
-- ============================================================================

private theorem bv16_isNaN_iff_hi (u : BitVec 16) :
    isF16NaN (UInt16.ofBitVec u) = true ↔
      (u.zeroExtend 64 &&& 0x7fff#64).toNat > (0x7c00#64 : BitVec 64).toNat := by
  rw [isF16NaN_iff]
  have hlt : u.toNat < 65536 := u.isLt
  have h1 : (u.zeroExtend 64 &&& 0x7fff#64).toNat = u.toNat % 32768 := by
    rw [BitVec.toNat_and, BitVec.toNat_setWidth]
    simp only [Nat.mod_eq_of_lt (show u.toNat < 2 ^ 64 by omega)]
    have hmask : (0x7fff#64 : BitVec 64).toNat = 2 ^ 15 - 1 := by decide
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
  have h2 : (0x7c00#64 : BitVec 64).toNat = 0x7c00 := by decide
  rw [h1, h2]
  have h3 : (UInt16.ofBitVec u &&& 0x7fff).toNat = u.toNat % 32768 := by
    change (u &&& 0x7fff#16).toNat = u.toNat % 32768
    rw [BitVec.toNat_and]
    have hmask : (0x7fff#16 : BitVec 16).toNat = 2 ^ 15 - 1 := by decide
    rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
  change ((UInt16.ofBitVec u &&& 0x7fff).toNat > 0x7c00) ↔ _
  rw [h3]

private theorem bv16_eq_negZero_iff (u : BitVec 16) :
    UInt16.ofBitVec u = 0x8000 ↔ u.zeroExtend 64 = 0x8000#64 := by
  have hlt : u.toNat < 65536 := u.isLt
  constructor
  · intro h
    have hn : u.toNat = 0x8000 := by
      have := congrArg UInt16.toNat h; simpa using this
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega), hn]; rfl
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)] at hn
    apply UInt16.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; exact hn

private theorem write16_zero_read16 {m : Arm64.Memory} {addr : BitVec 64} :
    (m.write16 addr 0#16).read16 addr = 0#16 := by
  unfold Mem.read16 Mem.write16
  have ha0 : addr + 0#64 = addr := by simp
  have hne : addr ≠ addr + 1#64 := by
    intro h; have := congrArg BitVec.toNat h; simp [BitVec.toNat_add] at this; omega
  rw [ha0, write8_read8_self, write8_read8_ne _ hne, write8_read8_self]
  rfl

private theorem firstNaNInSurface_memRead_succ {m : Arm64.Memory} {ptr : BitVec 64} {rem' : Nat}
    (h0 : isF16NaN (UInt16.ofBitVec (m.read16 ptr)) = false) :
    firstNaNInSurface (memReadU16Surface m ptr (rem' + 1)) =
      (firstNaNInSurface (memReadU16Surface m (ptr + 2#64) rem')).map (· + 1) := by
  have hStep : firstNaNInSurface (memReadU16Surface m ptr (rem' + 1)) =
      firstNaNInSurfaceAux (memReadU16Surface m ptr (rem' + 1)) 1 := by
    unfold firstNaNInSurface
    rw [firstNaNInSurfaceAux]
    simp only [memReadU16Surface_size, Nat.zero_lt_succ, ↓reduceDIte, memReadU16Surface_getElem,
      Nat.mul_zero, BitVec.add_zero, h0, Bool.false_eq_true, ↓reduceIte]
  rw [hStep]
  unfold firstNaNInSurface
  have hShift : ∀ (k i : Nat), rem' - i = k → i ≤ rem' →
      firstNaNInSurfaceAux (memReadU16Surface m ptr (rem' + 1)) (i + 1) =
        (firstNaNInSurfaceAux (memReadU16Surface m (ptr + 2#64) rem') i).map (· + 1) := by
    intro k
    induction k with
    | zero =>
      intro i hk hi
      have heq : i = rem' := by omega
      subst heq
      have h1 : firstNaNInSurfaceAux (memReadU16Surface m ptr (i + 1)) (i + 1) = none := by
        rw [firstNaNInSurfaceAux]; simp [memReadU16Surface_size]
      have h2 : firstNaNInSurfaceAux (memReadU16Surface m (ptr + 2#64) i) i = none := by
        rw [firstNaNInSurfaceAux]; simp [memReadU16Surface_size]
      rw [h1, h2]; rfl
    | succ k' ih =>
      intro i hk hi
      have hilt : i < rem' := by omega
      have hL : firstNaNInSurfaceAux (memReadU16Surface m ptr (rem' + 1)) (i + 1) =
          if isF16NaN (UInt16.ofBitVec (m.read16 (ptr + BitVec.ofNat 64 (2 * (i + 1))))) = true then
            some (i + 1)
          else
            firstNaNInSurfaceAux (memReadU16Surface m ptr (rem' + 1)) (i + 2) := by
        rw [firstNaNInSurfaceAux]
        simp only [memReadU16Surface_size, show i + 1 < rem' + 1 by omega, ↓reduceDIte,
          memReadU16Surface_getElem]
      have hR : firstNaNInSurfaceAux (memReadU16Surface m (ptr + 2#64) rem') i =
          if isF16NaN (UInt16.ofBitVec (m.read16 (ptr + 2#64 + BitVec.ofNat 64 (2 * i)))) = true then
            some i
          else
            firstNaNInSurfaceAux (memReadU16Surface m (ptr + 2#64) rem') (i + 1) := by
        rw [firstNaNInSurfaceAux]
        simp only [memReadU16Surface_size, hilt, ↓reduceDIte, memReadU16Surface_getElem]
      have haddr : ptr + BitVec.ofNat 64 (2 * (i + 1)) = ptr + 2#64 + BitVec.ofNat 64 (2 * i) := by
        rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_add_ofNat_eq]; congr 2; omega
      rw [hL, hR, haddr]
      cases hci : isF16NaN (UInt16.ofBitVec (m.read16 (ptr + 2#64 + BitVec.ofNat 64 (2 * i)))) with
      | true => simp
      | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact ih (i + 1) (by omega) (by omega)
  exact hShift rem' 0 (by omega) (Nat.zero_le _)

private theorem fn_nan_loop_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (rem : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {ptr retPc : BitVec 64} {idx : Nat},
      2 * rem < 2 ^ 64 →
      idx + rem < 2 ^ 64 →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 595 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x9 = ptr →
      s.cpu.readReg64 .x10 = BitVec.ofNat 64 (2 * rem) →
      s.cpu.readReg64 .x11 = BitVec.ofNat 64 idx →
      s.cpu.readReg64 .x12 = 0x7fff#64 →
      s.cpu.readReg64 .x13 = 0x7c00#64 →
      s.cpu.readReg64 .x14 = 0x8000#64 →
      s.cpu.readReg64 (.gpr 30#5) = retPc →
      s.cpu.mem.canRead ptr (2 * rem) = true →
      s.cpu.mem.canWrite ptr (2 * rem) = true →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = retPc →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ a, (∀ j < 2 * rem, a ≠ ptr + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 3#5 → r ≠ 4#5 → r ≠ 9#5 →
          r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        (match firstNaNInSurface (memReadU16Surface s.cpu.mem ptr rem) with
         | none =>
           s'.cpu.readReg64 .x0 = 0#64 ∧
           s'.cpu.readReg64 .x1 = BitVec.ofNat 64 (idx + rem) ∧
           memReadU16Surface s'.cpu.mem ptr rem =
             canonicalizeNegZeroSurface (memReadU16Surface s.cpu.mem ptr rem)
         | some badRel =>
           s'.cpu.readReg64 .x0 = 1#64 ∧
           s'.cpu.readReg64 .x1 = BitVec.ofNat 64 (idx + badRel)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction rem with
  | zero =>
    intro s tr ptr retPc idx _ _ hrun hpc hcode hx9 hx10 hx11 hx12 hx13 hx14 hlr _ _ hcont
    refine ls_cbz_true 595 610 .x10 0x3c#64 hrun hpc hcode (by simpa using hx10) ?_
    refine ls_movz 610 .x0 0#16 0 0#64 (by simp [hrun]) rfl hcode ?_
    refine ls_movReg 611 .x1 .x11 (BitVec.ofNat 64 idx) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx11]) ?_
    refine ls_ret 612 retPc (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hlr]) ?_
    refine hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _) (fun _ _ => rfl) rfl rfl ?_ ?_
    · intro r h0 h1 _ _ _ _ _ _ _ _
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0, beq_false_of_ne h1]
    · have hEmpty : firstNaNInSurface (memReadU16Surface s.cpu.mem ptr 0) = none := by
        unfold firstNaNInSurface; rw [firstNaNInSurfaceAux]; simp [memReadU16Surface_size]
      rw [hEmpty]
      refine ⟨by simp [readReg64_writeReg64_gpr], by simp [readReg64_writeReg64_gpr], ?_⟩
      apply Array.ext (by simp [canonicalizeNegZeroSurface, memReadU16Surface_size])
      intro i hi _; simp [memReadU16Surface_size] at hi
  | succ rem' ih =>
    intro s tr ptr retPc idx h2Lt hidxLt hrun hpc hcode hx9 hx10 hx11 hx12 hx13 hx14 hlr hcr hcw hcont
    have hne0 : BitVec.ofNat 64 (2 * (rem' + 1)) ≠ 0#64 :=
      bss_addr_ne_of_disjoint (a := 2 * (rem' + 1)) (b := 0) (by omega) (by omega) (by decide)
    have hcrSp : s.cpu.mem.canRead ptr 2 = true ∧ s.cpu.mem.canRead (ptr + 2#64) (2 * rem') = true := by
      have h := canRead_split_add (a := 2) (b := 2 * rem') (by simpa [Nat.mul_add, Nat.add_comm] using hcr)
      exact ⟨h.1, by simpa using h.2⟩
    have hcwSp : s.cpu.mem.canWrite ptr 2 = true ∧ s.cpu.mem.canWrite (ptr + 2#64) (2 * rem') = true := by
      have h := canWrite_split_add (a := 2) (b := 2 * rem') (by simpa [Nat.mul_add, Nat.add_comm] using hcw)
      exact ⟨h.1, by simpa using h.2⟩
    let u : BitVec 16 := s.cpu.mem.read16 ptr
    refine ls_cbz_false 595 .x10 0x3c#64 hrun hpc hcode (by rw [hx10]; exact hne0) ?_
    refine ls_ldrh 596 .x3 .x9 0#64 ptr u (by simp [hrun]) rfl hcode (by simp [hx9]) hcrSp.1 rfl ?_
    refine ls_andReg 597 .x4 .x3 .x12 (u.zeroExtend 64 &&& 0x7fff#64) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx12]) ?_
    refine ls_cmpReg 598 .x4 .x13 (by simp [hrun]) rfl hcode ?_
    by_cases hNaN : isF16NaN (UInt16.ofBitVec u) = true
    · have hHi : ConditionHolds .HI (AddWithCarry64 (u.zeroExtend 64 &&& 0x7fff#64) (~~~0x7c00#64) true).2 = true := by
        rw [condHolds_hi_after_cmp64, decide_eq_true_eq]; exact (bv16_isNaN_iff_hi u).mp hNaN
      refine ls_bCond_true 599 607 .HI 0x20#64 (by simp [hrun]) rfl hcode
        (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
              show (4#5 == 31#5) = false by decide, show (13#5 == 31#5) = false by decide,
              show (13#5 == 4#5) = false by decide, show (13#5 == 3#5) = false by decide,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx13]; exact hHi) ?_
      refine ls_movz 607 .x0 1#16 0 1#64 (by simp [hrun]) rfl hcode ?_
      refine ls_movReg 608 .x1 .x11 (BitVec.ofNat 64 idx) (by simp [hrun]) rfl hcode
        (by simp [readReg64_writeReg64_gpr, hx11]) ?_
      refine ls_ret 609 retPc (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hlr]) ?_
      refine hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _) (fun _ _ => rfl) rfl rfl ?_ ?_
      · intro r h0 h1 h3 h4 _ _ _ _ _ _
        by_cases h31 : r = 31#5; · subst h31; rfl
        · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0,
            beq_false_of_ne h1, beq_false_of_ne h3, beq_false_of_ne h4]
      · have hFirst : firstNaNInSurface (memReadU16Surface s.cpu.mem ptr (rem' + 1)) = some 0 := by
          unfold firstNaNInSurface; rw [firstNaNInSurfaceAux]
          simp [memReadU16Surface_size, memReadU16Surface_getElem, u, hNaN]
        rw [hFirst]; simp [readReg64_writeReg64_gpr]
    · have hNaNF : isF16NaN (UInt16.ofBitVec u) = false := Bool.eq_false_iff.mpr hNaN
      have hNotHi : ConditionHolds .HI (AddWithCarry64 (u.zeroExtend 64 &&& 0x7fff#64) (~~~0x7c00#64) true).2 = false := by
        cases hc : ConditionHolds .HI (AddWithCarry64 (u.zeroExtend 64 &&& 0x7fff#64) (~~~0x7c00#64) true).2 with
        | false => rfl
        | true =>
          rw [condHolds_hi_after_cmp64, decide_eq_true_eq] at hc
          exact absurd ((bv16_isNaN_iff_hi u).mpr hc) hNaN
      refine ls_bCond_false 599 .HI 0x20#64 (by simp [hrun]) rfl hcode
        (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
              show (4#5 == 31#5) = false by decide, show (13#5 == 31#5) = false by decide,
              show (13#5 == 4#5) = false by decide, show (13#5 == 3#5) = false by decide,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx13]; exact hNotHi) ?_
      refine ls_cmpReg 600 .x3 .x14 (by simp [hrun]) rfl hcode ?_
      have hContNext : ∀ (sN : VaneState),
          sN.cpu.status = .Running →
          sN.cpu.pc = pcAt 603 →
          MemFramePreserved s.cpu.mem sN.cpu.mem →
          UInt16.ofBitVec (sN.cpu.mem.read16 ptr) = canonicalizeNegZeroU16 (UInt16.ofBitVec u) →
          (∀ a, a ≠ ptr + BitVec.ofNat 64 0 → a ≠ ptr + BitVec.ofNat 64 1 →
            sN.cpu.mem.read8 a = s.cpu.mem.read8 a) →
          sN.cpu.os = s.cpu.os → sN.dev = s.dev →
          sN.cpu.readReg64 .x9 = ptr →
          sN.cpu.readReg64 .x10 = BitVec.ofNat 64 (2 * (rem' + 1)) →
          sN.cpu.readReg64 .x11 = BitVec.ofNat 64 idx →
          sN.cpu.readReg64 .x12 = 0x7fff#64 →
          sN.cpu.readReg64 .x13 = 0x7c00#64 →
          sN.cpu.readReg64 .x14 = 0x8000#64 →
          sN.cpu.readReg64 (.gpr 30#5) = retPc →
          (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 3#5 → r ≠ 4#5 → r ≠ 9#5 →
            r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
            sN.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
          VaneServerStepReachesTrace target done sN tr := by
        intro sN hN_run hN_pc hN_fr hN_u hN_out hN_os hN_dev
          hN_x9 hN_x10 hN_x11 hN_x12 hN_x13 hN_x14 hN_lr hN_reg
        have hN_code := hN_fr.codeLoaded hcode
        refine ls_addImm 603 .x9 .x9 2#12 false (ptr + 2#64) hN_run hN_pc hN_code (by simp [hN_x9]) ?_
        refine ls_addImm 604 .x11 .x11 1#12 false (BitVec.ofNat 64 (idx + 1)) (by simp [hN_run]) rfl hN_code
          (by simp [readReg64_writeReg64_gpr, hN_x11, show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]) ?_
        refine ls_subImm 605 .x10 .x10 2#12 false (BitVec.ofNat 64 (2 * rem')) (by simp [hN_run]) rfl hN_code
          (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
                show (10#5 == 31#5) = false by decide,
                show (10#5 == 11#5) = false by decide, show (10#5 == 9#5) = false by decide,
                Bool.false_eq_true, ↓reduceIte, hN_x10,
                show BitVec.zeroExtend 64 2#12 = BitVec.ofNat 64 2 from rfl]
              rw [bv64_sub_ofNat (by omega) h2Lt]; congr 1) ?_
        refine ls_b 606 595 0xffffffffffffffd4#64 (by simp [hN_run]) rfl hN_code ?_
        apply srv_with_state; intro s1 hs1
        have h1_mem : s1.cpu.mem = sN.cpu.mem := by rw [hs1]; rfl
        have hTailSurf : memReadU16Surface s1.cpu.mem (ptr + 2#64) rem' =
            memReadU16Surface s.cpu.mem (ptr + 2#64) rem' := by
          apply Array.ext (by simp [memReadU16Surface_size])
          intro i hi _
          have hilt : i < rem' := by simpa [memReadU16Surface_size] using hi
          rw [memReadU16Surface_getElem _ _ _ _ hilt, memReadU16Surface_getElem _ _ _ _ hilt, h1_mem]
          congr 2; unfold Mem.read16
          have ha0 : ptr + 2#64 + BitVec.ofNat 64 (2 * i) + 0#64 = ptr + BitVec.ofNat 64 (2 + 2 * i) := by
            rw [BitVec.add_zero, show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_add_ofNat_eq]
          have ha1 : ptr + 2#64 + BitVec.ofNat 64 (2 * i) + 1#64 = ptr + BitVec.ofNat 64 (2 + 2 * i + 1) := by
            rw [show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_eq,
                show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_add_ofNat_eq, Nat.add_assoc]
          rw [ha0, ha1,
              hN_out _ (bv64_add_ne_of_lt (by omega) (by omega) (by omega)) (bv64_add_ne_of_lt (by omega) (by omega) (by omega)),
              hN_out _ (bv64_add_ne_of_lt (by omega) (by omega) (by omega)) (bv64_add_ne_of_lt (by omega) (by omega) (by omega))]
        have hFirstStep := firstNaNInSurface_memRead_succ (m := s.cpu.mem) (ptr := ptr) (rem' := rem') hNaNF
        refine ih (s := s1) (ptr := ptr + 2#64) (retPc := retPc) (idx := idx + 1)
          (by omega) (by omega) (by rw [hs1]; simp [hN_run]) (by rw [hs1]; rfl) (h1_mem ▸ hN_code)
          (by rw [hs1]; simp [readReg64_writeReg64_gpr])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hN_x12])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hN_x13])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hN_x14])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hN_lr])
          (by rw [h1_mem]; exact hN_fr.canRead hcrSp.2)
          (by rw [h1_mem]; exact hN_fr.canWrite hcwSp.2) ?_
        intro s' hrun' hpc' hf' hout' hos' hdev' hreg' hmatch'
        refine hcont s' hrun' hpc' (hN_fr.trans (h1_mem ▸ hf')) ?_ (hos'.trans (by rw [hs1]; exact hN_os))
          (hdev'.trans (by rw [hs1]; exact hN_dev)) ?_ ?_
        · intro a ha
          rw [hout' a (fun j hj heq => by
            rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_add_ofNat_eq] at heq
            exact ha (2 + j) (by omega) heq), h1_mem]
          exact hN_out a (ha 0 (by omega)) (ha 1 (by omega))
        · intro r h0 h1 h3 h4 h9 h10 h11 h12 h13 h14
          rw [hreg' r h0 h1 h3 h4 h9 h10 h11 h12 h13 h14, hs1]
          by_cases h31 : r = 31#5; · subst h31; rfl
          · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9,
              beq_false_of_ne h10, beq_false_of_ne h11, hN_reg r h0 h1 h3 h4 h9 h10 h11 h12 h13 h14]
        · rw [hFirstStep, ← hTailSurf]
          cases hm : firstNaNInSurface (memReadU16Surface s1.cpu.mem (ptr + 2#64) rem') with
          | none =>
            rw [hm] at hmatch'
            rcases hmatch' with ⟨hx0', hx1', hcanon'⟩
            refine ⟨hx0', by rw [hx1']; congr 1; omega, ?_⟩
            rw [hTailSurf] at hcanon'
            apply Array.ext (by simp [canonicalizeNegZeroSurface, memReadU16Surface_size])
            intro i hi _
            have hilt : i < rem' + 1 := by simpa [memReadU16Surface_size] using hi
            rw [memReadU16Surface_getElem _ _ _ _ hilt]
            simp only [canonicalizeNegZeroSurface, Array.getElem_map, memReadU16Surface_getElem _ _ _ _ hilt, Option.map_some]
            cases i with
            | zero =>
              simp only [Nat.mul_zero, BitVec.add_zero]
              have hr16 : s'.cpu.mem.read16 ptr = sN.cpu.mem.read16 ptr := by
                unfold Mem.read16
                have hb0 := hout' (ptr + 0#64) (fun j hj heq => by
                  rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_add_ofNat_eq] at heq
                  exact bv64_add_ne_of_lt (by omega) (by omega) (by omega) heq)
                have hb1 := hout' (ptr + 1#64) (fun j hj heq => by
                  rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_add_ofNat_eq] at heq
                  exact bv64_add_ne_of_lt (by omega) (by omega) (by omega) heq)
                rw [hb0, hb1, h1_mem]
              congr 1; rw [hr16, hN_u]
            | succ i' =>
              have hi' : i' < rem' := by omega
              have haddr : ptr + BitVec.ofNat 64 (2 * (i' + 1)) = ptr + 2#64 + BitVec.ofNat 64 (2 * i') := by
                rw [show (2#64 : BitVec 64) = BitVec.ofNat 64 2 from rfl, bv64_add_ofNat_eq]; congr 2; omega
              have hElem := congrArg (fun a => a[i']?) hcanon'
              rw [Array.getElem?_eq_getElem (by rw [memReadU16Surface_size]; exact hi'),
                  Array.getElem?_eq_getElem (by simp [canonicalizeNegZeroSurface, memReadU16Surface_size]; exact hi'),
                  memReadU16Surface_getElem _ _ _ _ hi'] at hElem
              simp only [canonicalizeNegZeroSurface, Array.getElem_map, memReadU16Surface_getElem _ _ _ _ hi',
                Option.map_some, Option.some.injEq] at hElem
              rw [haddr]; exact congrArg some hElem
          | some badRel =>
            rw [hm] at hmatch'
            rcases hmatch' with ⟨hx0', hx1'⟩
            exact ⟨hx0', by rw [hx1']; congr 1; dsimp only; omega⟩
      by_cases hNeg0 : UInt16.ofBitVec u = 0x8000
      · have hEq64 : u.zeroExtend 64 = 0x8000#64 := (bv16_eq_negZero_iff u).mp hNeg0
        refine ls_bCond_false 601 .NE 0x8#64 (by simp [hrun]) rfl hcode
          (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, setPState_readReg64,
                readReg64_writeReg64_gpr,
                show (3#5 == 31#5) = false by decide, show (3#5 == 4#5) = false by decide,
                show (14#5 == 31#5) = false by decide, show (14#5 == 4#5) = false by decide,
                show (14#5 == 3#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                hx14, hEq64, (condHolds_after_cmp64 _ _).2, bne_self_eq_false]) ?_
        refine ls_strh 602 .xzr .x9 0#64 ptr 0#16 (by simp [hrun]) rfl hcode
          (by simp [readReg64_writeReg64_gpr, hx9]) rfl hcwSp.1 ?_
        have hf1 := memFramePreserved_write16 (m := s.cpu.mem) (addr := ptr) 0#16 hcwSp.1
        refine hContNext _ (by simp [hrun]) rfl hf1
          (by simp only [setPC_mem, setMem_mem, setPState_mem, writeReg64_mem, write16_zero_read16, canonicalizeNegZeroU16, hNeg0, beq_self_eq_true, ↓reduceIte]; rfl)
          (fun a ha0 ha1 => by
            simp only [setPC_mem, setMem_mem, setPState_mem, writeReg64_mem]
            unfold Mem.write16
            rw [write8_read8_ne _ ha1, write8_read8_ne _ ha0])
          rfl rfl (by simp [readReg64_writeReg64_gpr, hx9])
          (by simp [readReg64_writeReg64_gpr, hx10])
          (by simp [readReg64_writeReg64_gpr, hx11])
          (by simp [readReg64_writeReg64_gpr, hx12])
          (by simp [readReg64_writeReg64_gpr, hx13])
          (by simp [readReg64_writeReg64_gpr, hx14])
          (by simp [readReg64_writeReg64_gpr, hlr]) ?_
        intro r _ _ h3 h4 _ _ _ _ _ _
        by_cases h31 : r = 31#5; · subst h31; rfl
        · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h3, beq_false_of_ne h4]
      · have hNe64 : u.zeroExtend 64 ≠ 0x8000#64 := fun h => hNeg0 ((bv16_eq_negZero_iff u).mpr h)
        refine ls_bCond_true 601 603 .NE 0x8#64 (by simp [hrun]) rfl hcode
          (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, setPState_readReg64,
                readReg64_writeReg64_gpr,
                show (3#5 == 31#5) = false by decide, show (3#5 == 4#5) = false by decide,
                show (14#5 == 31#5) = false by decide, show (14#5 == 4#5) = false by decide,
                show (14#5 == 3#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                hx14, (condHolds_after_cmp64 _ _).2, bne_iff_ne]; exact hNe64) ?_
        refine hContNext _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
          (by simp only [setPC_mem, setPState_mem, writeReg64_mem, canonicalizeNegZeroU16, beq_false_of_ne hNeg0, Bool.false_eq_true, ↓reduceIte]; rfl)
          (fun _ _ _ => rfl) rfl rfl
          (by simp [readReg64_writeReg64_gpr, hx9])
          (by simp [readReg64_writeReg64_gpr, hx10])
          (by simp [readReg64_writeReg64_gpr, hx11])
          (by simp [readReg64_writeReg64_gpr, hx12])
          (by simp [readReg64_writeReg64_gpr, hx13])
          (by simp [readReg64_writeReg64_gpr, hx14])
          (by simp [readReg64_writeReg64_gpr, hlr]) ?_
        intro r _ _ h3 h4 _ _ _ _ _ _
        by_cases h31 : r = 31#5; · subst h31; rfl
        · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h3, beq_false_of_ne h4]

/-- Exact specification of `fn_check_nan_canon` (`pcAt 589`):
    - Agrees bit-for-bit with `firstNaNInSurface` and `canonicalizeNegZeroSurface` on
      `surf := memReadU16Surface s.cpu.mem ptr n`:
      - If `firstNaNInSurface surf = none`: returns `(x0 = 0, x1 = n)` and updates the memory region
        in place to `canonicalizeNegZeroSurface surf`.
      - If `firstNaNInSurface surf = some badIdx`: returns `(x0 = 1, x1 = badIdx)`.
    - Preserves `os`, `dev`, `MemFramePreserved`, outside memory, AND all registers outside
      `{x0, x1, x3, x4, x9..x14}` (in particular **`x15..x30`**!). -/
theorem fn_check_nan_canon_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {ptr retPc : BitVec 64} {n : Nat}
    (h2nLt : 2 * n < 2 ^ 64)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt 589) (hcode : LlmCodeLoaded s.cpu.mem)
    (hx0 : s.cpu.readReg64 .x0 = ptr) (hx1 : s.cpu.readReg64 .x1 = BitVec.ofNat 64 (2 * n))
    (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hcr : s.cpu.mem.canRead ptr (2 * n) = true)
    (hcw : s.cpu.mem.canWrite ptr (2 * n) = true)
    (hcont : ∀ s',
      s'.cpu.status = .Running → s'.cpu.pc = retPc →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      (∀ a, (∀ j < 2 * n, a ≠ ptr + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 3#5 → r ≠ 4#5 → r ≠ 9#5 →
        r ≠ 10#5 → r ≠ 11#5 → r ≠ 12#5 → r ≠ 13#5 → r ≠ 14#5 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      (let surf := memReadU16Surface s.cpu.mem ptr n
       match firstNaNInSurface surf with
       | none =>
         s'.cpu.readReg64 .x0 = 0#64 ∧
         s'.cpu.readReg64 .x1 = BitVec.ofNat 64 n ∧
         memReadU16Surface s'.cpu.mem ptr n = canonicalizeNegZeroSurface surf
       | some badIdx =>
         s'.cpu.readReg64 .x0 = 1#64 ∧
         s'.cpu.readReg64 .x1 = BitVec.ofNat 64 badIdx) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  refine ls_movReg 589 .x9 .x0 ptr hrun hpc hcode hx0 ?_
  refine ls_movReg 590 .x10 .x1 (BitVec.ofNat 64 (2 * n)) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hx1]) ?_
  refine ls_movz 591 .x11 0#16 0 0#64 (by simp [hrun]) rfl hcode ?_
  refine ls_movz 592 .x12 0x7fff#16 0 0x7fff#64 (by simp [hrun]) rfl hcode ?_
  refine ls_movz 593 .x13 0x7c00#16 0 0x7c00#64 (by simp [hrun]) rfl hcode ?_
  refine ls_movz 594 .x14 0x8000#16 0 0x8000#64 (by simp [hrun]) rfl hcode ?_
  apply srv_with_state; intro s0 hs0
  have h0_mem : s0.cpu.mem = s.cpu.mem := by rw [hs0]; rfl
  refine fn_nan_loop_spec n (s := s0) (ptr := ptr) (retPc := retPc) (idx := 0)
    h2nLt (by omega) (by rw [hs0]; simp [hrun]) (by rw [hs0]; rfl) (h0_mem ▸ hcode)
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0]; simp [readReg64_writeReg64_gpr, hlr])
    (h0_mem ▸ hcr) (h0_mem ▸ hcw) ?_
  intro s' hrun' hpc' hf' hout' hos' hdev' hreg' hmatch'
  refine hcont s' hrun' hpc' (h0_mem ▸ hf') (fun a ha => (hout' a ha).trans (by rw [h0_mem]))
    (hos'.trans (by rw [hs0]; rfl)) (hdev'.trans (by rw [hs0])) ?_ ?_
  · intro r h0 h1 h3 h4 h9 h10 h11 h12 h13 h14
    rw [hreg' r h0 h1 h3 h4 h9 h10 h11 h12 h13 h14, hs0]
    by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9,
        beq_false_of_ne h10, beq_false_of_ne h11, beq_false_of_ne h12,
        beq_false_of_ne h13, beq_false_of_ne h14]
  · dsimp only
    cases hm : firstNaNInSurface (memReadU16Surface s.cpu.mem ptr n) <;>
      simpa [hm, Nat.zero_add, h0_mem] using hmatch'

end Vane.Proofs.Elf.LlmLeafLoops
