module

public import Vane.Proofs.Elf.Llm.TopKProps
import all Vane.Proofs.Elf.Llm.TopKProps
import Vane.Proofs.Elf.Server.Inv
import all Vane.Proofs.Elf.Llm.StepRules
import all Vane.Proofs.Elf.Llm.LeafLoops
import Vane.Proofs.Elf.ServerStepComb
public import Vane.Proofs.Elf.Llm.TopKLoopHelpers

public section

/-!
# `fn_topk_scan_chunk` Machine-Level Proof (`Vane.Proofs.Elf.LlmTopKLoop`)

Bit-exact machine-level specification of `fn_topk_scan_chunk` (`pcAt 613..672`):
- Scans `remVocab` 64 B-strided `lm_head` chunk output FP16 logits starting at `lmOutPtr`
  (`x0`), assigning token IDs `candTok, candTok + 1, ...` (`x1`).
- Short-circuits on the FIRST FP16 NaN logit, returning `x0 = 1`, `x1 = badTok` (exact
  `faultOffset`), matching `exactTopKStepList acc logits = .error badTok`.
- Canonicalizes `-0.0` (`0x8000`) to `+0.0` (`0x0000`) in registers and computes `fp16OrderKey`.
- Maintains the Top-`topK` buffer (`topKBufAddr`, 8 B per slot: `u32 tokenId`, `u16 logitFp16`,
  `u16 orderKey`) by backward shifting (`insertTopKBackAux`), proven bit-exact equivalent to
  `Vane.Spec.exactTopKStepList` via `LlmTopKProps.insertTopKBack_eq_insertTopKList`.
- Preserves `os`, `dev`, `MemFramePreserved`, all memory outside `[topKBufAddr, topKBufAddr + 8*topK)`,
  and all registers `x16..x30`.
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

private theorem topk_key_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {u' : UInt16}
    (hIdem : canonicalizeNegZeroU16 u' = u')
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 632)
    (hcode : LlmCodeLoaded s.cpu.mem)
    (hx9 : s.cpu.readReg64 .x9 = u'.toBitVec.zeroExtend 64)
    (hx14 : s.cpu.readReg64 .x14 = 0x8000#64)
    (hx15 : s.cpu.readReg64 .x15 = 0xffff#64)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = pcAt 638 →
      s'.cpu.mem = s.cpu.mem →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      s'.cpu.readReg64 .x10 = (fp16OrderKey u').toBitVec.zeroExtend 64 →
      (∀ r : BitVec 5, r ≠ 10#5 → r ≠ 11#5 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  refine ls_andReg 632 .x11 .x9 .x14 (u'.toBitVec.zeroExtend 64 &&& 0x8000#64) hrun hpc hcode
    (by rw [hx9, hx14]) ?_
  by_cases hSign : u'.toBitVec.zeroExtend 64 &&& 0x8000#64 = 0#64
  · refine ls_cbnz_false 633 .x11 0xc#64 (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hSign]) ?_
    refine ls_eorReg 634 .x10 .x9 .x14 ((fp16OrderKey u').toBitVec.zeroExtend 64) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx9, hx14, bv64_fp16OrderKey_pos hIdem hSign]) ?_
    refine ls_b 635 638 0xc#64 (by simp [hrun]) rfl hcode ?_
    refine hcont _ (by simp [hrun]) rfl rfl rfl rfl (by simp [readReg64_writeReg64_gpr]) ?_
    intro r h10 h11
    by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h10, beq_false_of_ne h11]
  · refine ls_cbnz_true 633 636 .x11 0xc#64 (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hSign]) ?_
    refine ls_mvn 636 .x10 .x9 (~~~(u'.toBitVec.zeroExtend 64)) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx9]) ?_
    refine ls_andReg 637 .x10 .x10 .x15 ((fp16OrderKey u').toBitVec.zeroExtend 64) (by simp [hrun]) rfl hcode
      (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
            show (10#5 == 31#5) = false by decide, show (15#5 == 31#5) = false by decide,
            show (15#5 == 10#5) = false by decide, show (15#5 == 11#5) = false by decide,
            beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx15]
          exact bv64_fp16OrderKey_neg hIdem hSign) ?_
    refine hcont _ (by simp [hrun]) rfl rfl rfl rfl (by simp [readReg64_writeReg64_gpr]) ?_
    intro r h10 h11
    by_cases h31 : r = 31#5; · subst h31; rfl
    · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h10, beq_false_of_ne h11]

-- ============================================================================
-- 4. `topk_shift_loop` (`pcAt 647 → pcAt 664`)
-- ============================================================================

private theorem topk_shift_loop_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (rem : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {bufAddr : BitVec 64}
      {candTok topK : Nat} {candLogit candKey : UInt16}
      {initRev suffix : List (UInt16 × TopKEntry)}
      (hlen : initRev.length = rem),
      rem + 1 + suffix.length = topK →
      8 * topK < 2 ^ 64 →
      candTok < 2 ^ 32 →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 647 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x0 = bufAddr + BitVec.ofNat 64 (8 * rem) →
      s.cpu.readReg64 .x1 = BitVec.ofNat 64 rem →
      s.cpu.readReg64 .x4 = BitVec.ofNat 64 candTok →
      s.cpu.readReg64 .x9 = candLogit.toBitVec.zeroExtend 64 →
      s.cpu.readReg64 .x10 = candKey.toBitVec.zeroExtend 64 →
      s.cpu.mem.canRead bufAddr (8 * topK) = true →
      s.cpu.mem.canWrite bufAddr (8 * topK) = true →
      (∀ i (hi : i < rem),
        TopKSlotAt s.cpu.mem (bufAddr + BitVec.ofNat 64 (8 * i)) (initRev.reverse[i]'(by simp [hlen, hi]))) →
      (∀ i (hi : i < suffix.length),
        TopKSlotAt s.cpu.mem (bufAddr + BitVec.ofNat 64 (8 * (rem + 1 + i))) (suffix[i]'hi)) →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = pcAt 664 →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        TopKBufMatches s'.cpu.mem bufAddr
          ((insertTopKBackAux candKey { tokenId := UInt32.ofNat candTok, logitFp16 := candLogit } initRev).reverse ++ suffix) →
        (∀ a, (∀ j < 8 * topK, a ≠ bufAddr + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 11#5 →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction rem with
  | zero =>
    intro s tr bufAddr candTok topK candLogit candKey initRev suffix hlen htot h8k htokLt
      hrun hpc hcode hx0 hx1 hx4 hx9 hx10 hcr hcw hpref hsuf hcont
    cases initRev with
    | cons _ _ => simp at hlen
    | nil =>
      have hcw0 : s.cpu.mem.canWrite bufAddr 8 = true :=
        (canWrite_split_add (a := 8) (b := 8 * (topK - 1)) (by
          have : 8 + 8 * (topK - 1) = 8 * topK := by omega
          rw [this]; exact hcw)).1
      refine ls_cbz_true 647 661 .x1 0x38#64 hrun hpc hcode (by simpa using hx1) ?_
      refine topk_store_spec (candLogit := candLogit) (candKey := candKey) htokLt (by simp [hrun]) rfl hcode
        (by simpa using hx0) (by simp [hx4]) (by simp [hx9]) (by simp [hx10]) hcw0 ?_
      intro s' hrun' hpc' hf' hslot0 hout' hos' hdev' hreg'
      refine hcont s' hrun' hpc' hf' ?_ ?_ hos' hdev' (fun r _ _ _ _ => hreg' r)
      · intro i hi
        simp only [insertTopKBackAux, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append] at hi ⊢
        cases i with
        | zero => simpa using hslot0
        | succ i' =>
          have hi' : i' < suffix.length := by simpa using hi
          have ha' : bufAddr + BitVec.ofNat 64 (8 * (0 + 1 + i')) = bufAddr + BitVec.ofNat 64 (8 * (i' + 1)) := by
            congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
          have hsuf' : TopKSlotAt s.cpu.mem (bufAddr + BitVec.ofNat 64 (8 * (i' + 1))) (suffix[i']'hi') := by
            rw [← ha']; exact hsuf i' hi'
          refine topKSlotAt_of_read8_eq (fun k hk => ?_) hsuf'
          rw [bv64_add_ofNat_eq]
          exact hout' _ fun j hj => bv64_add_ne_of_lt (by omega) (by omega) (by omega)
      · intro a ha
        exact hout' a fun k hk => ha k (by omega)
  | succ r' ih =>
    intro s tr bufAddr candTok topK candLogit candKey initRev suffix hlen htot h8k htokLt
      hrun hpc hcode hx0 hx1 hx4 hx9 hx10 hcr hcw hpref hsuf hcont
    cases initRev with
    | nil => simp at hlen
    | cons prev restRev =>
      have hrestLen : restRev.length = r' := by simpa using hlen
      have hne0 : BitVec.ofNat 64 (r' + 1) ≠ 0#64 := by
        intro h; have := congrArg BitVec.toNat h
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r' + 1 < 2 ^ 64)] at this; omega
      let curPtr := bufAddr + BitVec.ofNat 64 (8 * (r' + 1))
      let prevPtr := bufAddr + BitVec.ofNat 64 (8 * r')
      have hsub8 : curPtr - 8#64 = prevPtr := by
        dsimp only [curPtr, prevPtr]
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg,
            show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
            bv64_sub_ofNat (by omega) (by omega)]
        congr 2
      have hcrPrev : s.cpu.mem.canRead prevPtr 8 = true := by
        have h1 := canRead_split_add (a := 8 * r') (b := 8 * (topK - r'))
          (by have : 8 * r' + 8 * (topK - r') = 8 * topK := by omega
              rw [this]; exact hcr)
        exact (canRead_split_add (a := 8) (b := 8 * (topK - r' - 1))
          (by have : 8 + 8 * (topK - r' - 1) = 8 * (topK - r') := by omega
              rw [this]; exact h1.2)).1
      have hcrPrevKey : s.cpu.mem.canRead (prevPtr + 6#64) 2 = true := by
        have h := canRead_split_add (a := 6) (b := 2) (by simpa using hcrPrev)
        simpa using h.2
      have hcrPrevTok : s.cpu.mem.canRead prevPtr 4 = true :=
        (canRead_split_add (a := 4) (b := 4) (by simpa using hcrPrev)).1
      have hcwCur : s.cpu.mem.canWrite curPtr 8 = true := by
        have h1 := canWrite_split_add (a := 8 * (r' + 1)) (b := 8 * (topK - (r' + 1)))
          (by have : 8 * (r' + 1) + 8 * (topK - (r' + 1)) = 8 * topK := by omega
              rw [this]; exact hcw)
        exact (canWrite_split_add (a := 8) (b := 8 * (topK - (r' + 1) - 1))
          (by have : 8 + 8 * (topK - (r' + 1) - 1) = 8 * (topK - (r' + 1)) := by omega
              rw [this]; exact h1.2)).1
      have hPrevSlot : TopKSlotAt s.cpu.mem prevPtr prev := by
        have hp := hpref r' (by omega)
        have heq : (prev :: restRev).reverse[r']'(by simp [hrestLen]) = prev := by
          simp [List.reverse_cons, hrestLen]
        rw [← heq]; exact hp
      refine ls_cbz_false 647 .x1 0x38#64 hrun hpc hcode (by rw [hx1]; exact hne0) ?_
      refine ls_subImm 648 .x2 .x0 8#12 false prevPtr (by simp [hrun]) rfl hcode
        (by simp [hx0, show BitVec.zeroExtend 64 8#12 = 8#64 from rfl, curPtr, hsub8]) ?_
      refine ls_ldrh 649 .x11 .x2 6#64 (prevPtr + 6#64) prev.1.toBitVec (by simp [hrun]) rfl hcode
        (by simp [readReg64_writeReg64_gpr]) hcrPrevKey hPrevSlot.2.2 ?_
      refine ls_cmpReg 650 .x10 .x11 (by simp [hrun]) rfl hcode ?_
      have hStoreHere : topKBetter candKey (UInt32.ofNat candTok) prev.1 prev.2.tokenId = false →
          ∀ sS : VaneState,
            sS.cpu.status = .Running → sS.cpu.pc = pcAt 661 → sS.cpu.mem = s.cpu.mem →
            sS.cpu.os = s.cpu.os → sS.dev = s.dev →
            sS.cpu.readReg64 .x0 = curPtr → sS.cpu.readReg64 .x4 = BitVec.ofNat 64 candTok →
            sS.cpu.readReg64 .x9 = candLogit.toBitVec.zeroExtend 64 →
            sS.cpu.readReg64 .x10 = candKey.toBitVec.zeroExtend 64 →
            (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 11#5 →
              sS.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
            VaneServerStepReachesTrace target done sS tr := by
        intro hBetterF sS hSrun hSpc hSmem hSos hSdev hSx0 hSx4 hSx9 hSx10 hSreg
        refine topk_store_spec htokLt hSrun hSpc (hSmem ▸ hcode) hSx0 hSx4 hSx9 hSx10 (hSmem ▸ hcwCur) ?_
        intro s' hrun' hpc' hf' hslotCur hout' hos' hdev' hreg'
        refine hcont s' hrun' hpc' (hSmem ▸ hf') ?_ ?_ (hos'.trans hSos) (hdev'.trans hSdev)
          (fun r h0 h1 h2 h11 => (hreg' r).trans (hSreg r h0 h1 h2 h11))
        · intro i hi
          simp only [insertTopKBackAux, hBetterF, Bool.false_eq_true, ↓reduceIte] at hi ⊢
          have hFlat : (((candKey, { tokenId := UInt32.ofNat candTok, logitFp16 := candLogit }) ::
              prev :: restRev).reverse ++ suffix) =
              (prev :: restRev).reverse ++
                ((candKey, { tokenId := UInt32.ofNat candTok, logitFp16 := candLogit }) :: suffix) := by
            simp [List.reverse_cons, List.append_assoc]
          by_cases hilt : i < r' + 1
          · have hElem : ((((candKey, { tokenId := UInt32.ofNat candTok, logitFp16 := candLogit }) ::
                prev :: restRev).reverse ++ suffix)[i]'hi) =
                ((prev :: restRev).reverse[i]'(by simp [hrestLen]; omega)) := by
              simp only [hFlat]
              rw [List.getElem_append_left (by simp [hrestLen]; omega)]
            rw [hElem]
            refine topKSlotAt_of_read8_eq (fun k hk => ?_) (hpref i hilt)
            rw [bv64_add_ofNat_eq, hout' _ fun j hj => by
              dsimp only [curPtr]; rw [bv64_add_ofNat_eq]
              exact bv64_add_ne_of_lt (by omega) (by omega) (by omega), hSmem]
          · by_cases heq : i = r' + 1
            · subst heq
              have hElem : ((((candKey, { tokenId := UInt32.ofNat candTok, logitFp16 := candLogit }) ::
                  prev :: restRev).reverse ++ suffix)[r' + 1]'hi) =
                  (candKey, { tokenId := UInt32.ofNat candTok, logitFp16 := candLogit }) := by
                simp only [hFlat]
                rw [List.getElem_append_right (by simp [hrestLen])]
                simp [hrestLen]
              rw [hElem]; exact hslotCur
            · have hiS : i - (r' + 2) < suffix.length := by
                simp only [List.length_append, List.length_reverse, List.length_cons, hrestLen] at hi; omega
              have hElem : ((((candKey, { tokenId := UInt32.ofNat candTok, logitFp16 := candLogit }) ::
                  prev :: restRev).reverse ++ suffix)[i]'hi) = suffix[i - (r' + 2)]'hiS := by
                have hsub : i - (prev :: restRev).reverse.length = (i - (r' + 2)) + 1 := by
                  simp [hrestLen]; omega
                simp only [hFlat]
                rw [List.getElem_append_right (by simp [hrestLen]; omega)]
                simp only [hsub, List.getElem_cons_succ]
              rw [hElem]
              have haddrEq : bufAddr + BitVec.ofNat 64 (8 * i) =
                  bufAddr + BitVec.ofNat 64 (8 * (r' + 1 + 1 + (i - (r' + 2)))) := by
                congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
              rw [haddrEq]
              refine topKSlotAt_of_read8_eq (fun k hk => ?_) (hsuf (i - (r' + 2)) hiS)
              rw [← haddrEq, bv64_add_ofNat_eq, hout' _ fun j hj => by
                dsimp only [curPtr]; rw [bv64_add_ofNat_eq]
                exact bv64_add_ne_of_lt (by omega) (by omega) (by omega), hSmem]
        · intro a ha
          rw [hout' a fun k hk => by
            dsimp only [curPtr]; rw [bv64_add_ofNat_eq]
            exact ha (8 * (r' + 1) + k) (by omega), hSmem]
      have hDoShift : topKBetter candKey (UInt32.ofNat candTok) prev.1 prev.2.tokenId = true →
          ∀ sD : VaneState,
            sD.cpu.status = .Running → sD.cpu.pc = pcAt 656 → sD.cpu.mem = s.cpu.mem →
            sD.cpu.os = s.cpu.os → sD.dev = s.dev →
            sD.cpu.readReg64 .x0 = curPtr → sD.cpu.readReg64 .x1 = BitVec.ofNat 64 (r' + 1) →
            sD.cpu.readReg64 .x2 = prevPtr → sD.cpu.readReg64 .x4 = BitVec.ofNat 64 candTok →
            sD.cpu.readReg64 .x9 = candLogit.toBitVec.zeroExtend 64 →
            sD.cpu.readReg64 .x10 = candKey.toBitVec.zeroExtend 64 →
            (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 11#5 →
              sD.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
            VaneServerStepReachesTrace target done sD tr := by
        intro hBetterT sD hDrun hDpc hDmem hDos hDdev hDx0 hDx1 hDx2 hDx4 hDx9 hDx10 hDreg
        have hDcode := hDmem ▸ hcode
        refine ls_ldr64 656 .x11 .x2 0#64 prevPtr (s.cpu.mem.read64 prevPtr) hDrun hDpc hDcode
          (by simp [hDx2]) (hDmem ▸ hcrPrev) (by rw [hDmem]) ?_
        refine ls_str64 657 .x11 .x0 0#64 curPtr (s.cpu.mem.read64 prevPtr) (by simp [hDrun]) rfl hDcode
          (by simp [readReg64_writeReg64_gpr, hDx0]) (by simp [readReg64_writeReg64_gpr]) (hDmem ▸ hcwCur) ?_
        have hf1 := memFramePreserved_write64 (m := s.cpu.mem) (addr := curPtr) (s.cpu.mem.read64 prevPtr) hcwCur
        have hcode1 := hf1.codeLoaded hcode
        refine ls_movReg 658 .x0 .x2 prevPtr (by simp [hDrun]) rfl (by simpa [hDmem] using hcode1)
          (by simp [readReg64_writeReg64_gpr, hDx2]) ?_
        refine ls_subImm 659 .x1 .x1 1#12 false (BitVec.ofNat 64 r') (by simp [hDrun]) rfl (by simpa [hDmem] using hcode1)
          (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
                show (1#5 == 31#5) = false by decide, show (1#5 == 0#5) = false by decide,
                show (1#5 == 11#5) = false by decide, Bool.false_eq_true, ↓reduceIte, setMem_readReg64, hDx1,
                show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
              rw [bv64_sub_ofNat (by omega) (by omega)]; congr 1) ?_
        refine ls_b 660 647 0xffffffffffffffcc#64 (by simp [hDrun]) rfl (by simpa [hDmem] using hcode1) ?_
        apply srv_with_state; intro s1 hs1
        have h1_mem : s1.cpu.mem = s.cpu.mem.write64 curPtr (s.cpu.mem.read64 prevPtr) := by
          rw [hs1]; simp [hDmem]
        refine ih (s := s1) (bufAddr := bufAddr) (candTok := candTok) (topK := topK)
          (candLogit := candLogit) (candKey := candKey) (initRev := restRev) (suffix := prev :: suffix)
          hrestLen (by simp; omega) h8k htokLt
          (by rw [hs1]; simp [hDrun]) (by rw [hs1]; rfl) (h1_mem ▸ hcode1)
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, prevPtr])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hDx4])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hDx9])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hDx10])
          (by rw [h1_mem]; exact hf1.canRead hcr)
          (by rw [h1_mem]; exact hf1.canWrite hcw) ?_ ?_ ?_
        · intro i hi
          rw [h1_mem]
          have hpr := hpref i (by omega)
          have hElem : (prev :: restRev).reverse[i]'(by simp [hrestLen]; omega) =
              restRev.reverse[i]'(by simp [hrestLen]; omega) := by
            simp only [List.reverse_cons]
            rw [List.getElem_append_left (by simp [hrestLen]; omega)]
          rw [hElem] at hpr
          refine topKSlotAt_of_read8_eq (fun k hk => ?_) hpr
          rw [bv64_add_ofNat_eq]
          exact write64_read8_disjoint s.cpu.mem curPtr _ _ fun j hj => by
            dsimp only [curPtr]; rw [bv64_add_ofNat_eq]
            exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
        · intro i hi
          rw [h1_mem]
          cases i with
          | zero =>
            have ha : bufAddr + BitVec.ofNat 64 (8 * (r' + 1 + 0)) = curPtr := rfl
            rw [ha]
            exact topKSlotAt_write64_copy hPrevSlot
          | succ i' =>
            have hi' : i' < suffix.length := by simpa using hi
            have ha : bufAddr + BitVec.ofNat 64 (8 * (r' + 1 + (i' + 1))) =
                bufAddr + BitVec.ofNat 64 (8 * (r' + 1 + 1 + i')) := by
              congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
            rw [ha]
            refine topKSlotAt_of_read8_eq (fun k hk => ?_) (hsuf i' hi')
            rw [bv64_add_ofNat_eq]
            exact write64_read8_disjoint s.cpu.mem curPtr _ _ fun j hj => by
              dsimp only [curPtr]; rw [bv64_add_ofNat_eq]
              exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
        · intro s' hrun' hpc' hf' hbuf' hout' hos' hdev' hreg'
          refine hcont s' hrun' hpc' (hf1.trans (h1_mem ▸ hf')) ?_ ?_
            (hos'.trans (by rw [hs1]; exact hDos)) (hdev'.trans (by rw [hs1]; exact hDdev)) ?_
          · simp only [insertTopKBackAux, hBetterT, ↓reduceIte, List.reverse_cons, List.append_assoc,
              List.singleton_append]
            exact hbuf'
          · intro a ha
            rw [hout' a ha, h1_mem]
            exact write64_read8_disjoint s.cpu.mem curPtr a _ fun k hk => by
              dsimp only [curPtr]; rw [bv64_add_ofNat_eq]
              exact ha (8 * (r' + 1) + k) (by omega)
          · intro r h0 h1 h2 h11
            rw [hreg' r h0 h1 h2 h11, hs1]
            by_cases h31 : r = 31#5; · subst h31; rfl
            · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0,
                beq_false_of_ne h1, beq_false_of_ne h11, hDreg r h0 h1 h2 h11]
      have hRegStep : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 11#5 →
          (CpuState.writeReg64 ((CpuState.writeReg64 (s.cpu.setPC (pcAt 648)) .x2 prevPtr).setPC (pcAt 649))
            .x11 (prev.1.toBitVec.zeroExtend 64)).readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := by
        intro r _ _ h2 h11
        by_cases h31 : r = 31#5; · subst h31; rfl
        · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h2, beq_false_of_ne h11]
      by_cases hLo : candKey.toNat < prev.1.toNat
      · have hCondLo : ConditionHolds .CC (AddWithCarry64 (candKey.toBitVec.zeroExtend 64)
            (~~~(prev.1.toBitVec.zeroExtend 64)) true).2 = true := by
          rw [condHolds_lo_after_cmp64, decide_eq_true_eq, u16_zeroExtend_toNat, u16_zeroExtend_toNat]; exact hLo
        refine ls_bCond_true 651 661 .CC 0x28#64 (by simp [hrun]) rfl hcode
          (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
                show (10#5 == 31#5) = false by decide, show (10#5 == 11#5) = false by decide,
                show (10#5 == 2#5) = false by decide, show (11#5 == 31#5) = false by decide,
                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx10]; exact hCondLo) ?_
        refine hStoreHere ((topKBetter_false_iff _ _ _ _).mpr (Or.inl hLo)) _ (by simp [hrun]) rfl rfl rfl rfl
          (by simp [readReg64_writeReg64_gpr, hx0, curPtr])
          (by simp [readReg64_writeReg64_gpr, hx4])
          (by simp [readReg64_writeReg64_gpr, hx9])
          (by simp [readReg64_writeReg64_gpr, hx10])
          (fun r h0 h1 h2 h11 => by simpa [setPC_readReg64, setPState_readReg64] using hRegStep r h0 h1 h2 h11)
      · have hCondLoF : ConditionHolds .CC (AddWithCarry64 (candKey.toBitVec.zeroExtend 64)
            (~~~(prev.1.toBitVec.zeroExtend 64)) true).2 = false := by
          rw [condHolds_lo_after_cmp64, decide_eq_false_iff_not, u16_zeroExtend_toNat, u16_zeroExtend_toNat]; exact hLo
        refine ls_bCond_false 651 .CC 0x28#64 (by simp [hrun]) rfl hcode
          (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
                show (10#5 == 31#5) = false by decide, show (10#5 == 11#5) = false by decide,
                show (10#5 == 2#5) = false by decide, show (11#5 == 31#5) = false by decide,
                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx10]; exact hCondLoF) ?_
        by_cases hHi : prev.1.toNat < candKey.toNat
        · have hCondHi : ConditionHolds .HI (AddWithCarry64 (candKey.toBitVec.zeroExtend 64)
              (~~~(prev.1.toBitVec.zeroExtend 64)) true).2 = true := by
            rw [condHolds_hi_after_cmp64, decide_eq_true_eq, u16_zeroExtend_toNat, u16_zeroExtend_toNat]; exact hHi
          refine ls_bCond_true 652 656 .HI 0x10#64 (by simp [hrun]) rfl hcode
            (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
                  show (10#5 == 31#5) = false by decide, show (10#5 == 11#5) = false by decide,
                  show (10#5 == 2#5) = false by decide, show (11#5 == 31#5) = false by decide,
                  beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx10]; exact hCondHi) ?_
          refine hDoShift ((topKBetter_iff _ _ _ _).mpr (Or.inl hHi)) _ (by simp [hrun]) rfl rfl rfl rfl
            (by simp [readReg64_writeReg64_gpr, hx0, curPtr])
            (by simp [readReg64_writeReg64_gpr, hx1])
            (by simp [readReg64_writeReg64_gpr])
            (by simp [readReg64_writeReg64_gpr, hx4])
            (by simp [readReg64_writeReg64_gpr, hx9])
            (by simp [readReg64_writeReg64_gpr, hx10])
            (fun r h0 h1 h2 h11 => by simpa [setPC_readReg64, setPState_readReg64] using hRegStep r h0 h1 h2 h11)
        · have hKeyEq : candKey.toNat = prev.1.toNat := by omega
          have hCondHiF : ConditionHolds .HI (AddWithCarry64 (candKey.toBitVec.zeroExtend 64)
              (~~~(prev.1.toBitVec.zeroExtend 64)) true).2 = false := by
            rw [condHolds_hi_after_cmp64, decide_eq_false_iff_not, u16_zeroExtend_toNat, u16_zeroExtend_toNat]; exact hHi
          refine ls_bCond_false 652 .HI 0x10#64 (by simp [hrun]) rfl hcode
            (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
                  show (10#5 == 31#5) = false by decide, show (10#5 == 11#5) = false by decide,
                  show (10#5 == 2#5) = false by decide, show (11#5 == 31#5) = false by decide,
                  beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx10]; exact hCondHiF) ?_
          refine ls_ldr32 653 .x11 .x2 0#64 prevPtr prev.2.tokenId.toBitVec (by simp [hrun]) rfl hcode
            (by simp [readReg64_writeReg64_gpr]) hcrPrevTok hPrevSlot.1 ?_
          refine ls_cmpReg 654 .x4 .x11 (by simp [hrun]) rfl hcode ?_
          have hTokEq : (UInt32.ofNat candTok).toNat = candTok := by
            change candTok % 2 ^ 32 = candTok; exact Nat.mod_eq_of_lt htokLt
          by_cases hHs : prev.2.tokenId.toNat ≤ candTok
          · have hCondHs : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 candTok)
                (~~~(prev.2.tokenId.toBitVec.zeroExtend 64)) true).2 = true := by
              rw [condHolds_hs_after_cmp64, decide_eq_true_eq, u32_zeroExtend_toNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega)]
              exact hHs
            refine ls_bCond_true 655 661 .CS 0x18#64 (by simp [hrun]) rfl hcode
              (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, setPState_readReg64,
                    readReg64_writeReg64_gpr,
                    show (4#5 == 31#5) = false by decide, show (4#5 == 11#5) = false by decide,
                    show (4#5 == 2#5) = false by decide, show (11#5 == 31#5) = false by decide,
                    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx4]; exact hCondHs) ?_
            refine hStoreHere ((topKBetter_false_iff _ _ _ _).mpr (Or.inr ⟨hKeyEq, by omega⟩)) _
              (by simp [hrun]) rfl rfl rfl rfl
              (by simp [readReg64_writeReg64_gpr, hx0, curPtr])
              (by simp [readReg64_writeReg64_gpr, hx4])
              (by simp [readReg64_writeReg64_gpr, hx9])
              (by simp [readReg64_writeReg64_gpr, hx10])
              (fun r h0 h1 h2 h11 => by
                by_cases h31 : r = 31#5; · subst h31; rfl
                · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h2, beq_false_of_ne h11])
          · have hCondHsF : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 candTok)
                (~~~(prev.2.tokenId.toBitVec.zeroExtend 64)) true).2 = false := by
              rw [condHolds_hs_after_cmp64, decide_eq_false_iff_not, u32_zeroExtend_toNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega)]
              exact hHs
            refine ls_bCond_false 655 .CS 0x18#64 (by simp [hrun]) rfl hcode
              (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, setPState_readReg64,
                    readReg64_writeReg64_gpr,
                    show (4#5 == 31#5) = false by decide, show (4#5 == 11#5) = false by decide,
                    show (4#5 == 2#5) = false by decide, show (11#5 == 31#5) = false by decide,
                    beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx4]; exact hCondHsF) ?_
            refine hDoShift ((topKBetter_iff _ _ _ _).mpr (Or.inr ⟨hKeyEq, by omega⟩)) _
              (by simp [hrun]) rfl rfl rfl rfl
              (by simp [readReg64_writeReg64_gpr, hx0, curPtr])
              (by simp [readReg64_writeReg64_gpr, hx1])
              (by simp [readReg64_writeReg64_gpr])
              (by simp [readReg64_writeReg64_gpr, hx4])
              (by simp [readReg64_writeReg64_gpr, hx9])
              (by simp [readReg64_writeReg64_gpr, hx10])
              (fun r h0 h1 h2 h11 => by
                by_cases h31 : r = 31#5; · subst h31; rfl
                · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h2, beq_false_of_ne h11])

-- ============================================================================
-- 5. `topk_update` (`pcAt 638 → pcAt 664`), `topk_loop`, & `fn_topk_scan_chunk`
-- ============================================================================

private theorem topk_update_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {bufAddr : BitVec 64}
    {candTok topK : Nat} {u' candKey : UInt16} {acc : List (UInt16 × TopKEntry)}
    (htkPos : 0 < topK)
    (haccLen : acc.length = topK)
    (hsorted : TopKSorted acc)
    (hvalid : ∀ p ∈ acc, TopKEntryValid p)
    (h8k : 8 * topK < 2 ^ 64)
    (htokLt : candTok < 2 ^ 32)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 638)
    (hcode : LlmCodeLoaded s.cpu.mem)
    (hx4 : s.cpu.readReg64 .x4 = BitVec.ofNat 64 candTok)
    (hx6 : s.cpu.readReg64 .x6 = BitVec.ofNat 64 topK)
    (hx7 : s.cpu.readReg64 .x7 = bufAddr + BitVec.ofNat 64 (8 * (topK - 1)))
    (hx9 : s.cpu.readReg64 .x9 = u'.toBitVec.zeroExtend 64)
    (hx10 : s.cpu.readReg64 .x10 = candKey.toBitVec.zeroExtend 64)
    (hcrBuf : s.cpu.mem.canRead bufAddr (8 * topK) = true)
    (hcwBuf : s.cpu.mem.canWrite bufAddr (8 * topK) = true)
    (hbuf : TopKBufMatches s.cpu.mem bufAddr acc)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = pcAt 664 →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      TopKBufMatches s'.cpu.mem bufAddr
        (insertTopKList candKey { tokenId := UInt32.ofNat candTok, logitFp16 := u' } acc) →
      (∀ a, (∀ j < 8 * topK, a ≠ bufAddr + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 11#5 →
        s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  let candEntry : TopKEntry := { tokenId := UInt32.ofNat candTok, logitFp16 := u' }
  let acc' := insertTopKList candKey candEntry acc
  cases hRev : acc.reverse with
  | nil =>
    have : acc.length = 0 := by simpa [hRev] using (List.length_reverse (as := acc)).symm
    omega
  | cons last initRev =>
    have hInitLen : initRev.length = topK - 1 := by
      have hlen := List.length_reverse (as := acc)
      rw [hRev, haccLen] at hlen; simp at hlen; omega
    have hAccEq : acc = initRev.reverse ++ [last] := by
      have := congrArg List.reverse hRev
      simpa [List.reverse_cons] using this
    have hBackEq : insertTopKBack candKey candEntry acc = acc' :=
      insertTopKBack_eq_insertTopKList candKey candEntry acc hsorted hvalid
    let lastPtr := bufAddr + BitVec.ofNat 64 (8 * (topK - 1))
    have hLastSlot : TopKSlotAt s.cpu.mem lastPtr last := by
      have h := hbuf (topK - 1) (by omega)
      have heq : acc[topK - 1]'(by omega) = last := by
        simp only [hAccEq]; rw [List.getElem_append_right (by simp [hInitLen])]; simp [hInitLen]
      simpa [lastPtr, heq] using h
    have hcrLast : s.cpu.mem.canRead lastPtr 8 = true := by
      have h1 : s.cpu.mem.canRead bufAddr (8 * (topK - 1) + 8) = true := by
        rw [show 8 * (topK - 1) + 8 = 8 * topK by omega]; exact hcrBuf
      exact (canRead_split_add (a := 8 * (topK - 1)) (b := 8) h1).2
    have hcrLastKey : s.cpu.mem.canRead (lastPtr + 6#64) 2 = true := by
      simpa using (canRead_split_add (a := 6) (b := 2) (by simpa using hcrLast)).2
    have hcrLastTok : s.cpu.mem.canRead lastPtr 4 = true :=
      (canRead_split_add (a := 4) (b := 4) (by simpa using hcrLast)).1
    have hDoInsert : topKBetter candKey candEntry.tokenId last.1 last.2.tokenId = true →
        ∀ sI : VaneState,
          sI.cpu.status = .Running → sI.cpu.pc = pcAt 645 → sI.cpu.mem = s.cpu.mem →
          sI.cpu.os = s.cpu.os → sI.dev = s.dev →
          sI.cpu.readReg64 .x4 = BitVec.ofNat 64 candTok →
          sI.cpu.readReg64 .x6 = BitVec.ofNat 64 topK →
          sI.cpu.readReg64 .x7 = lastPtr →
          sI.cpu.readReg64 .x9 = u'.toBitVec.zeroExtend 64 →
          sI.cpu.readReg64 .x10 = candKey.toBitVec.zeroExtend 64 →
          (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 11#5 →
            sI.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
          VaneServerStepReachesTrace target done sI tr := by
      intro hBetT sI hIrun hIpc hImem hIos hIdev hIx4 hIx6 hIx7 hIx9 hIx10 hIreg
      have hIcode := hImem ▸ hcode
      refine ls_movReg 645 .x0 .x7 lastPtr hIrun hIpc hIcode hIx7 ?_
      refine ls_subImm 646 .x1 .x6 1#12 false (BitVec.ofNat 64 (topK - 1)) (by simp [hIrun]) rfl hIcode
        (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
              show (6#5 == 31#5) = false by decide, show (6#5 == 0#5) = false by decide,
              Bool.false_eq_true, ↓reduceIte, hIx6,
              show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
            rw [bv64_sub_ofNat (by omega) (by omega)]) ?_
      refine topk_shift_loop_spec (topK - 1) (bufAddr := bufAddr) (candTok := candTok) (topK := topK)
        (candLogit := u') (candKey := candKey) (initRev := initRev) (suffix := [])
        hInitLen (by simp; omega) h8k htokLt
        (by simp [hIrun]) rfl hIcode
        (by simp [readReg64_writeReg64_gpr, lastPtr])
        (by simp [readReg64_writeReg64_gpr])
        (by simp [readReg64_writeReg64_gpr, hIx4])
        (by simp [readReg64_writeReg64_gpr, hIx9])
        (by simp [readReg64_writeReg64_gpr, hIx10])
        (by simpa [hImem] using hcrBuf) (by simpa [hImem] using hcwBuf)
        (fun i hi => by
          have h := hbuf i (by omega)
          have heq : acc[i]'(by omega) = initRev.reverse[i]'(by simp [hInitLen]; omega) := by
            simp only [hAccEq]; rw [List.getElem_append_left (by simp [hInitLen]; omega)]
          simpa [hImem, heq] using h)
        (fun i hi => by simp at hi) ?_
      intro sN hNrun hNpc hNfr hNbuf hNout hNos hNdev hNreg
      have hAcc'Eq : (insertTopKBackAux candKey candEntry initRev).reverse ++ [] = acc' := by
        rw [List.append_nil, ← hBackEq]
        simp only [insertTopKBack, hRev, hBetT, ↓reduceIte]
      rw [hAcc'Eq] at hNbuf
      refine hcont sN hNrun hNpc (by simpa [hImem] using hNfr) hNbuf
        (by simpa [hImem] using hNout) (hNos.trans hIos) (hNdev.trans hIdev) ?_
      intro r h0 h1 h2 h11
      rw [hNreg r h0 h1 h2 h11]
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h0, beq_false_of_ne h1,
          hIreg r h0 h1 h2 h11]
    refine ls_ldrh 638 .x11 .x7 6#64 (lastPtr + 6#64) last.1.toBitVec hrun hpc hcode
      (by simp [hx7, lastPtr]) hcrLastKey hLastSlot.2.2 ?_
    refine ls_cmpReg 639 .x10 .x11 (by simp [hrun]) rfl hcode ?_
    by_cases hLo : candKey.toNat < last.1.toNat
    · have hBetF : topKBetter candKey candEntry.tokenId last.1 last.2.tokenId = false :=
        (topKBetter_false_iff _ _ _ _).mpr (Or.inl hLo)
      have hAccUnch : acc' = acc := by
        rw [← hBackEq]; simp only [insertTopKBack, hRev, hBetF, Bool.false_eq_true, ↓reduceIte]
      have hCondLo : ConditionHolds .CC (AddWithCarry64 (candKey.toBitVec.zeroExtend 64)
          (~~~(last.1.toBitVec.zeroExtend 64)) true).2 = true := by
        rw [condHolds_lo_after_cmp64, decide_eq_true_eq, u16_zeroExtend_toNat, u16_zeroExtend_toNat]; exact hLo
      refine ls_bCond_true 640 664 .CC 0x60#64 (by simp [hrun]) rfl hcode
        (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
              show (10#5 == 31#5) = false by decide, show (10#5 == 11#5) = false by decide,
              show (11#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
              hx10]; exact hCondLo) ?_
      refine hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
        (by change TopKBufMatches _ _ acc'; rw [hAccUnch]; exact hbuf)
        (fun _ _ => rfl) rfl rfl ?_
      intro r _ _ _ h11
      by_cases h31 : r = 31#5; · subst h31; rfl
      · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h11]
    · have hCondLoF : ConditionHolds .CC (AddWithCarry64 (candKey.toBitVec.zeroExtend 64)
          (~~~(last.1.toBitVec.zeroExtend 64)) true).2 = false := by
        rw [condHolds_lo_after_cmp64, decide_eq_false_iff_not, u16_zeroExtend_toNat, u16_zeroExtend_toNat]; exact hLo
      refine ls_bCond_false 640 .CC 0x60#64 (by simp [hrun]) rfl hcode
        (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
              show (10#5 == 31#5) = false by decide, show (10#5 == 11#5) = false by decide,
              show (11#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
              hx10]; exact hCondLoF) ?_
      by_cases hHi : last.1.toNat < candKey.toNat
      · have hCondHi : ConditionHolds .HI (AddWithCarry64 (candKey.toBitVec.zeroExtend 64)
            (~~~(last.1.toBitVec.zeroExtend 64)) true).2 = true := by
          rw [condHolds_hi_after_cmp64, decide_eq_true_eq, u16_zeroExtend_toNat, u16_zeroExtend_toNat]; exact hHi
        refine ls_bCond_true 641 645 .HI 0x10#64 (by simp [hrun]) rfl hcode
          (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
                show (10#5 == 31#5) = false by decide, show (10#5 == 11#5) = false by decide,
                show (11#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                hx10]; exact hCondHi) ?_
        refine hDoInsert ((topKBetter_iff _ _ _ _).mpr (Or.inl hHi)) _ (by simp [hrun]) rfl rfl rfl rfl
          (by simp [readReg64_writeReg64_gpr, hx4]) (by simp [readReg64_writeReg64_gpr, hx6])
          (by simp [readReg64_writeReg64_gpr, hx7, lastPtr]) (by simp [readReg64_writeReg64_gpr, hx9])
          (by simp [readReg64_writeReg64_gpr, hx10]) ?_
        intro r _ _ _ h11
        by_cases h31 : r = 31#5; · subst h31; rfl
        · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h11]
      · have hKeyEq : candKey.toNat = last.1.toNat := by omega
        have hCondHiF : ConditionHolds .HI (AddWithCarry64 (candKey.toBitVec.zeroExtend 64)
            (~~~(last.1.toBitVec.zeroExtend 64)) true).2 = false := by
          rw [condHolds_hi_after_cmp64, decide_eq_false_iff_not, u16_zeroExtend_toNat, u16_zeroExtend_toNat]; exact hHi
        refine ls_bCond_false 641 .HI 0x10#64 (by simp [hrun]) rfl hcode
          (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
                show (10#5 == 31#5) = false by decide, show (10#5 == 11#5) = false by decide,
                show (11#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                hx10]; exact hCondHiF) ?_
        refine ls_ldr32 642 .x11 .x7 0#64 lastPtr last.2.tokenId.toBitVec (by simp [hrun]) rfl hcode
          (by simp [readReg64_writeReg64_gpr, hx7, lastPtr]) hcrLastTok hLastSlot.1 ?_
        refine ls_cmpReg 643 .x4 .x11 (by simp [hrun]) rfl hcode ?_
        have hTokEq : candEntry.tokenId.toNat = candTok := by
          change candTok % 2 ^ 32 = candTok; exact Nat.mod_eq_of_lt htokLt
        by_cases hHs : last.2.tokenId.toNat ≤ candTok
        · have hBetF : topKBetter candKey candEntry.tokenId last.1 last.2.tokenId = false :=
            (topKBetter_false_iff _ _ _ _).mpr (Or.inr ⟨hKeyEq, by omega⟩)
          have hAccUnch : acc' = acc := by
            rw [← hBackEq]; simp only [insertTopKBack, hRev, hBetF, Bool.false_eq_true, ↓reduceIte]
          have hCondHs : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 candTok)
              (~~~(last.2.tokenId.toBitVec.zeroExtend 64)) true).2 = true := by
            rw [condHolds_hs_after_cmp64, decide_eq_true_eq, u32_zeroExtend_toNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega)]
            exact hHs
          refine ls_bCond_true 644 664 .CS 0x50#64 (by simp [hrun]) rfl hcode
            (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, setPState_readReg64,
                  readReg64_writeReg64_gpr,
                  show (4#5 == 31#5) = false by decide, show (4#5 == 11#5) = false by decide,
                  show (11#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                  hx4]; exact hCondHs) ?_
          refine hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _)
            (by change TopKBufMatches _ _ acc'; rw [hAccUnch]; exact hbuf)
            (fun _ _ => rfl) rfl rfl ?_
          intro r _ _ _ h11
          by_cases h31 : r = 31#5; · subst h31; rfl
          · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h11]
        · have hCondHsF : ConditionHolds .CS (AddWithCarry64 (BitVec.ofNat 64 candTok)
              (~~~(last.2.tokenId.toBitVec.zeroExtend 64)) true).2 = false := by
            rw [condHolds_hs_after_cmp64, decide_eq_false_iff_not, u32_zeroExtend_toNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega)]
            exact hHs
          refine ls_bCond_false 644 .CS 0x50#64 (by simp [hrun]) rfl hcode
            (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, setPState_readReg64,
                  readReg64_writeReg64_gpr,
                  show (4#5 == 31#5) = false by decide, show (4#5 == 11#5) = false by decide,
                  show (11#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                  hx4]; exact hCondHsF) ?_
          refine hDoInsert ((topKBetter_iff _ _ _ _).mpr (Or.inr ⟨hKeyEq, by omega⟩)) _ (by simp [hrun]) rfl rfl rfl rfl
            (by simp [readReg64_writeReg64_gpr, hx4]) (by simp [readReg64_writeReg64_gpr, hx6])
            (by simp [readReg64_writeReg64_gpr, hx7, lastPtr]) (by simp [readReg64_writeReg64_gpr, hx9])
            (by simp [readReg64_writeReg64_gpr, hx10]) ?_
          intro r _ _ _ h11
          by_cases h31 : r = 31#5; · subst h31; rfl
          · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h11]

private theorem topk_loop_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    (remVocab : Nat) :
    ∀ {s : VaneState} {tr : List VaneEffect} {lmOutPtr bufAddr retPc : BitVec 64}
      {candTok topK : Nat} {acc : List (UInt16 × TopKEntry)},
      0 < topK →
      acc.length = topK →
      TopKSorted acc →
      (∀ p ∈ acc, TopKEntryValid p) →
      8 * topK < 2 ^ 64 →
      candTok + remVocab < 2 ^ 32 →
      (∀ i < remVocab, ∀ k < 2, ∀ j < 8 * topK,
        lmOutPtr + BitVec.ofNat 64 (64 * i + k) ≠ bufAddr + BitVec.ofNat 64 j) →
      s.cpu.status = .Running →
      s.cpu.pc = pcAt 624 →
      LlmCodeLoaded s.cpu.mem →
      s.cpu.readReg64 .x3 = lmOutPtr →
      s.cpu.readReg64 .x4 = BitVec.ofNat 64 candTok →
      s.cpu.readReg64 .x5 = BitVec.ofNat 64 remVocab →
      s.cpu.readReg64 .x6 = BitVec.ofNat 64 topK →
      s.cpu.readReg64 .x7 = bufAddr + BitVec.ofNat 64 (8 * (topK - 1)) →
      s.cpu.readReg64 .x8 = bufAddr →
      s.cpu.readReg64 .x12 = 0x7fff#64 →
      s.cpu.readReg64 .x13 = 0x7c00#64 →
      s.cpu.readReg64 .x14 = 0x8000#64 →
      s.cpu.readReg64 .x15 = 0xffff#64 →
      s.cpu.readReg64 (.gpr 30#5) = retPc →
      (∀ i < remVocab, s.cpu.mem.canRead (lmOutPtr + BitVec.ofNat 64 (64 * i)) 2 = true) →
      s.cpu.mem.canRead bufAddr (8 * topK) = true →
      s.cpu.mem.canWrite bufAddr (8 * topK) = true →
      TopKBufMatches s.cpu.mem bufAddr acc →
      (∀ s',
        s'.cpu.status = .Running →
        s'.cpu.pc = retPc →
        MemFramePreserved s.cpu.mem s'.cpu.mem →
        (∀ a, (∀ j < 8 * topK, a ≠ bufAddr + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        (∀ r : BitVec 5, 16 ≤ r.toNat → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        (match exactTopKStepList acc (memReadLmHeadLogits s.cpu.mem lmOutPtr candTok remVocab) with
         | .ok finalAcc =>
           s'.cpu.readReg64 .x0 = 0#64 ∧ TopKBufMatches s'.cpu.mem bufAddr finalAcc
         | .error badTok =>
           s'.cpu.readReg64 .x0 = 1#64 ∧ s'.cpu.readReg64 .x1 = badTok.toBitVec.zeroExtend 64) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction remVocab with
  | zero =>
    intro s tr lmOutPtr bufAddr retPc candTok topK acc htkPos haccLen hsorted hvalid h8k htokLt
      hdisj hrun hpc hcode hx3 hx4 hx5 hx6 hx7 hx8 hx12 hx13 hx14 hx15 hlr hcrLm hcrBuf hcwBuf hbuf hcont
    refine ls_cbz_true 624 671 .x5 0xbc#64 hrun hpc hcode (by simpa using hx5) ?_
    refine ls_movz 671 .x0 0#16 0 0#64 (by simp [hrun]) rfl hcode ?_
    refine ls_ret 672 retPc (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hlr]) ?_
    refine hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _) (fun _ _ => rfl) rfl rfl ?_ ?_
    · intro r hr
      by_cases h31 : r = 31#5; · subst h31; rfl
      · have hne0 : r ≠ 0#5 := fun h => by subst h; simp at hr
        simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne hne0]
    · simp [memReadLmHeadLogits, exactTopKStepList, readReg64_writeReg64_gpr, hbuf]
  | succ rem' ih =>
    intro s tr lmOutPtr bufAddr retPc candTok topK acc htkPos haccLen hsorted hvalid h8k htokLt
      hdisj hrun hpc hcode hx3 hx4 hx5 hx6 hx7 hx8 hx12 hx13 hx14 hx15 hlr hcrLm hcrBuf hcwBuf hbuf hcont
    have hne0 : BitVec.ofNat 64 (rem' + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : rem' + 1 < 2 ^ 64)] at this; omega
    have hcr0 : s.cpu.mem.canRead lmOutPtr 2 = true := by
      simpa [Nat.mul_zero, BitVec.add_zero] using hcrLm 0 (Nat.zero_lt_succ _)
    let u : BitVec 16 := s.cpu.mem.read16 lmOutPtr
    refine ls_cbz_false 624 .x5 0xbc#64 hrun hpc hcode (by rw [hx5]; exact hne0) ?_
    refine ls_ldrh 625 .x9 .x3 0#64 lmOutPtr u (by simp [hrun]) rfl hcode (by simp [hx3]) hcr0 rfl ?_
    refine ls_andReg 626 .x10 .x9 .x12 (u.zeroExtend 64 &&& 0x7fff#64) (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hx12]) ?_
    refine ls_cmpReg 627 .x10 .x13 (by simp [hrun]) rfl hcode ?_
    by_cases hNaN : isF16NaN (UInt16.ofBitVec u) = true
    · have hHi : ConditionHolds .HI (AddWithCarry64 (u.zeroExtend 64 &&& 0x7fff#64) (~~~0x7c00#64) true).2 = true := by
        rw [condHolds_hi_after_cmp64, decide_eq_true_eq]; exact (bv16_isNaN_iff_hi u).mp hNaN
      refine ls_bCond_true 628 668 .HI 0xa0#64 (by simp [hrun]) rfl hcode
        (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
              show (10#5 == 31#5) = false by decide, show (13#5 == 31#5) = false by decide,
              show (13#5 == 10#5) = false by decide, show (13#5 == 9#5) = false by decide,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx13]; exact hHi) ?_
      refine ls_movz 668 .x0 1#16 0 1#64 (by simp [hrun]) rfl hcode ?_
      refine ls_movReg 669 .x1 .x4 (BitVec.ofNat 64 candTok) (by simp [hrun]) rfl hcode
        (by simp [readReg64_writeReg64_gpr, hx4]) ?_
      refine ls_ret 670 retPc (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hlr]) ?_
      refine hcont _ (by simp [hrun]) rfl (MemFramePreserved.refl _) (fun _ _ => rfl) rfl rfl ?_ ?_
      · intro r hr
        by_cases h31 : r = 31#5; · subst h31; rfl
        · have hne0' : r ≠ 0#5 := fun h => by subst h; simp at hr
          have hne1' : r ≠ 1#5 := fun h => by subst h; simp at hr
          have hne9' : r ≠ 9#5 := fun h => by subst h; simp at hr
          have hne10' : r ≠ 10#5 := fun h => by subst h; simp at hr
          simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne hne0',
            beq_false_of_ne hne1', beq_false_of_ne hne9', beq_false_of_ne hne10']
      · have hNaN' : isF16NaN (UInt16.ofBitVec (s.cpu.mem.read16 lmOutPtr)) = true := hNaN
        simp only [memReadLmHeadLogits, exactTopKStepList, hNaN', ↓reduceIte, setPC_readReg64,
          readReg64_writeReg64_gpr, show (0#5 == 31#5) = false by decide,
          show (1#5 == 31#5) = false by decide,
          beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
        refine ⟨rfl, ?_⟩
        apply BitVec.eq_of_toNat_eq
        rw [u32_zeroExtend_toNat, BitVec.toNat_ofNat]
        change candTok % 2 ^ 64 = candTok % 2 ^ 32
        rw [Nat.mod_eq_of_lt (by omega : candTok < 2 ^ 64), Nat.mod_eq_of_lt (by omega : candTok < 2 ^ 32)]
    · have hNaNF : isF16NaN (UInt16.ofBitVec u) = false := Bool.eq_false_iff.mpr hNaN
      have hNotHi : ConditionHolds .HI (AddWithCarry64 (u.zeroExtend 64 &&& 0x7fff#64) (~~~0x7c00#64) true).2 = false := by
        rw [condHolds_hi_after_cmp64, decide_eq_false_iff_not]
        intro hgt; exact hNaN ((bv16_isNaN_iff_hi u).mpr hgt)
      refine ls_bCond_false 628 .HI 0xa0#64 (by simp [hrun]) rfl hcode
        (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
              show (10#5 == 31#5) = false by decide, show (13#5 == 31#5) = false by decide,
              show (13#5 == 10#5) = false by decide, show (13#5 == 9#5) = false by decide,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hx13]; exact hNotHi) ?_
      refine ls_cmpReg 629 .x9 .x14 (by simp [hrun]) rfl hcode ?_
      let u' : UInt16 := canonicalizeNegZeroU16 (UInt16.ofBitVec u)
      let candKey : UInt16 := fp16OrderKey u'
      let candEntry : TopKEntry := { tokenId := UInt32.ofNat candTok, logitFp16 := u' }
      let acc' := insertTopKList candKey candEntry acc
      have hAtCanon : ∀ sC : VaneState,
          sC.cpu.status = .Running → sC.cpu.pc = pcAt 632 → sC.cpu.mem = s.cpu.mem →
          sC.cpu.os = s.cpu.os → sC.dev = s.dev →
          sC.cpu.readReg64 .x9 = u'.toBitVec.zeroExtend 64 →
          (∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → sC.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
          VaneServerStepReachesTrace target done sC tr := by
        intro sC hCrun hCpc hCmem hCos hCdev hCx9 hCreg
        refine topk_key_spec (canonicalizeNegZeroU16_idem _) hCrun hCpc (hCmem ▸ hcode) hCx9
          (by rw [hCreg 14#5 (by decide) (by decide), hx14])
          (by rw [hCreg 15#5 (by decide) (by decide), hx15]) ?_
        intro sK hKrun hKpc hKmem hKos hKdev hKx10 hKreg
        have hKCreg : ∀ r : BitVec 5, r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 →
            sK.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h9 h10 h11 =>
          (hKreg r h10 h11).trans (hCreg r h9 h10)
        refine topk_update_spec (candTok := candTok) htkPos haccLen hsorted hvalid h8k (by omega)
          hKrun hKpc (hKmem ▸ hCmem ▸ hcode)
          (by rw [hKCreg 4#5 (by decide) (by decide) (by decide), hx4])
          (by rw [hKCreg 6#5 (by decide) (by decide) (by decide), hx6])
          (by rw [hKCreg 7#5 (by decide) (by decide) (by decide), hx7])
          (by rw [hKreg 9#5 (by decide) (by decide), hCx9]) hKx10
          (by simpa [hKmem, hCmem] using hcrBuf) (by simpa [hKmem, hCmem] using hcwBuf)
          (by simpa [hKmem, hCmem] using hbuf) ?_
        intro sN hNrun hNpc hNfr hNbuf hNout hNos hNdev hNreg
        have hNfrS : MemFramePreserved s.cpu.mem sN.cpu.mem := by simpa [hKmem, hCmem] using hNfr
        have hNcode := hNfrS.codeLoaded hcode
        have hNregS : ∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 2#5 → r ≠ 9#5 → r ≠ 10#5 → r ≠ 11#5 →
            sN.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h0 h1 h2 h9 h10 h11 =>
          (hNreg r h0 h1 h2 h11).trans (hKCreg r h9 h10 h11)
        refine ls_addImm 664 .x3 .x3 64#12 false (lmOutPtr + 64#64) hNrun hNpc hNcode
          (by rw [hNregS 3#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx3]; rfl) ?_
        refine ls_addImm 665 .x4 .x4 1#12 false (BitVec.ofNat 64 (candTok + 1)) (by simp [hNrun]) rfl hNcode
          (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
                show (4#5 == 31#5) = false by decide, show (4#5 == 3#5) = false by decide,
                Bool.false_eq_true, ↓reduceIte,
                hNregS 4#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx4,
                show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat']) ?_
        refine ls_subImm 666 .x5 .x5 1#12 false (BitVec.ofNat 64 rem') (by simp [hNrun]) rfl hNcode
          (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
                show (5#5 == 31#5) = false by decide, show (5#5 == 4#5) = false by decide,
                show (5#5 == 3#5) = false by decide, Bool.false_eq_true, ↓reduceIte,
                hNregS 5#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx5,
                show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
              rw [bv64_sub_ofNat (by omega) (by omega)]; congr 1) ?_
        refine ls_b 667 624 0xffffffffffffff54#64 (by simp [hNrun]) rfl hNcode ?_
        apply srv_with_state; intro s1 hs1
        have h1_mem : s1.cpu.mem = sN.cpu.mem := by rw [hs1]; rfl
        have hCandValid : TopKEntryValid (candKey, candEntry) :=
          Or.inr ⟨rfl, canonicalizeNegZeroU16_nonNaN hNaNF, canonicalizeNegZeroU16_idem _⟩
        have hLogitsEq : memReadLmHeadLogits s1.cpu.mem (lmOutPtr + 64#64) (candTok + 1) rem' =
            memReadLmHeadLogits s.cpu.mem (lmOutPtr + 64#64) (candTok + 1) rem' := by
          apply memReadLmHeadLogits_congr; intro i hi k hk; rw [h1_mem]
          have ha : lmOutPtr + 64#64 + BitVec.ofNat 64 (64 * i + k) =
              lmOutPtr + BitVec.ofNat 64 (64 * (i + 1) + k) := by
            rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, bv64_add_ofNat_eq]
            congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
          rw [ha]
          have ho := hNout _ fun j hj => hdisj (i + 1) (Nat.succ_lt_succ hi) k hk j hj
          simpa [hKmem, hCmem] using ho
        refine ih (s := s1) (lmOutPtr := lmOutPtr + 64#64) (bufAddr := bufAddr) (retPc := retPc)
          (candTok := candTok + 1) (topK := topK) (acc := acc')
          htkPos (by rw [insertTopKList_length, haccLen]) (insertTopKList_sorted _ _ _ hsorted)
          (insertTopKList_valid _ _ _ hCandValid hvalid) h8k (by omega)
          (fun i hi k hk j hj => by
            have ha : lmOutPtr + 64#64 + BitVec.ofNat 64 (64 * i + k) =
                lmOutPtr + BitVec.ofNat 64 (64 * (i + 1) + k) := by
              rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, bv64_add_ofNat_eq]
              congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
            rw [ha]; exact hdisj (i + 1) (Nat.succ_lt_succ hi) k hk j hj)
          (by rw [hs1]; simp [hNrun]) (by rw [hs1]; rfl) (h1_mem ▸ hNcode)
          (by rw [hs1]; simp [readReg64_writeReg64_gpr])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hNregS 6#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx6])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hNregS 7#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx7])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hNregS 8#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx8])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hNregS 12#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx12])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hNregS 13#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx13])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hNregS 14#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx14])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hNregS 15#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hx15])
          (by rw [hs1]; simp [readReg64_writeReg64_gpr, hNregS 30#5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hlr])
          (fun i hi => by
            rw [h1_mem]
            have ha : lmOutPtr + 64#64 + BitVec.ofNat 64 (64 * i) =
                lmOutPtr + BitVec.ofNat 64 (64 * (i + 1)) := by
              rw [show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, bv64_add_ofNat_eq]
              congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
            rw [ha]; exact hNfrS.canRead (hcrLm (i + 1) (Nat.succ_lt_succ hi)))
          (by rw [h1_mem]; exact hNfrS.canRead hcrBuf)
          (by rw [h1_mem]; exact hNfrS.canWrite hcwBuf)
          (h1_mem ▸ hNbuf) ?_
        intro s' hrun' hpc' hf' hout' hos' hdev' hreg' hmatch'
        refine hcont s' hrun' hpc' (hNfrS.trans (h1_mem ▸ hf'))
          (fun a ha => by
            rw [hout' a ha, h1_mem, hNout a ha, hKmem, hCmem])
          (hos'.trans (by rw [hs1]; exact hNos.trans (hKos.trans hCos)))
          (hdev'.trans (by rw [hs1]; exact hNdev.trans (hKdev.trans hCdev)))
          (fun r hr => by
            rw [hreg' r hr, hs1]
            by_cases h31 : r = 31#5; · subst h31; rfl
            · have hlt : ∀ k : Nat, k < 16 → r ≠ BitVec.ofNat 5 k := fun k hk h => by
                subst h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at hr; omega
              simp [readReg64_writeReg64_gpr, beq_false_of_ne h31,
                beq_false_of_ne (hlt 3 (by omega)), beq_false_of_ne (hlt 4 (by omega)),
                beq_false_of_ne (hlt 5 (by omega)),
                hNregS r (hlt 0 (by omega)) (hlt 1 (by omega)) (hlt 2 (by omega))
                  (hlt 9 (by omega)) (hlt 10 (by omega)) (hlt 11 (by omega))]) ?_
        have hNaNF' : isF16NaN (UInt16.ofBitVec (s.cpu.mem.read16 lmOutPtr)) = false := hNaNF
        simp only [memReadLmHeadLogits, exactTopKStepList, hNaNF', Bool.false_eq_true, ↓reduceIte]
        rw [← hLogitsEq]; exact hmatch'
      by_cases hNeg0 : UInt16.ofBitVec u = 0x8000
      · have hEq64 : u.zeroExtend 64 = 0x8000#64 := (bv16_eq_negZero_iff u).mp hNeg0
        have hu'0 : u' = 0 := by simp [u', canonicalizeNegZeroU16, hNeg0]
        refine ls_bCond_false 630 .NE 0x8#64 (by simp [hrun]) rfl hcode
          (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, setPState_readReg64,
                readReg64_writeReg64_gpr,
                show (9#5 == 31#5) = false by decide, show (9#5 == 10#5) = false by decide,
                show (14#5 == 31#5) = false by decide, show (14#5 == 10#5) = false by decide,
                show (14#5 == 9#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                hx14, hEq64, (condHolds_after_cmp64 _ _).2, bne_self_eq_false]) ?_
        refine ls_movz 631 .x9 0#16 0 0#64 (by simp [hrun]) rfl hcode ?_
        refine hAtCanon _ (by simp [hrun]) rfl rfl rfl rfl (by simp [readReg64_writeReg64_gpr, hu'0]) ?_
        intro r h9 h10
        by_cases h31 : r = 31#5; · subst h31; rfl
        · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9, beq_false_of_ne h10]
      · have hNe64 : u.zeroExtend 64 ≠ 0x8000#64 := fun h => hNeg0 ((bv16_eq_negZero_iff u).mpr h)
        have hu'Eq : u' = UInt16.ofBitVec u := by
          simp [u', canonicalizeNegZeroU16, beq_false_of_ne hNeg0]
        refine ls_bCond_true 630 632 .NE 0x8#64 (by simp [hrun]) rfl hcode
          (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, setPState_readReg64,
                readReg64_writeReg64_gpr,
                show (9#5 == 31#5) = false by decide, show (9#5 == 10#5) = false by decide,
                show (14#5 == 31#5) = false by decide, show (14#5 == 10#5) = false by decide,
                show (14#5 == 9#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                hx14, (condHolds_after_cmp64 _ _).2, bne_iff_ne]; exact hNe64) ?_
        refine hAtCanon _ (by simp [hrun]) rfl rfl rfl rfl (by simp [readReg64_writeReg64_gpr, hu'Eq]) ?_
        intro r h9 h10
        by_cases h31 : r = 31#5; · subst h31; rfl
        · simp [readReg64_writeReg64_gpr, beq_false_of_ne h31, beq_false_of_ne h9, beq_false_of_ne h10]

/-- Exact machine-level specification of `fn_topk_scan_chunk` (`pcAt 613`):
    scans `vocabCount` 64 B-strided FP16 logits at `lmOutPtr` with token IDs starting at `candTok`,
    updating the Top-`topK` buffer at `bufAddr` bit-for-bit identically to `exactTopKStepList`,
    and short-circuiting with `(x0 = 1, x1 = badTok)` on the first FP16 NaN. -/
theorem fn_topk_scan_chunk_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect} {cfgPtr lmOutPtr bufAddr retPc : BitVec 64}
    {candTok vocabCount topK : Nat} {acc : List (UInt16 × TopKEntry)}
    (htkPos : 0 < topK)
    (haccLen : acc.length = topK)
    (hsorted : TopKSorted acc)
    (hvalid : ∀ p ∈ acc, TopKEntryValid p)
    (h8k : 8 * topK < 2 ^ 64)
    (htokLt : candTok + vocabCount < 2 ^ 32)
    (hdisj : ∀ i < vocabCount, ∀ k < 2, ∀ j < 8 * topK,
      lmOutPtr + BitVec.ofNat 64 (64 * i + k) ≠ bufAddr + BitVec.ofNat 64 j)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 613)
    (hcode : LlmCodeLoaded s.cpu.mem)
    (hx0 : s.cpu.readReg64 .x0 = lmOutPtr)
    (hx1 : s.cpu.readReg64 .x1 = BitVec.ofNat 64 candTok)
    (hx2 : s.cpu.readReg64 .x2 = BitVec.ofNat 64 vocabCount)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = cfgPtr)
    (hlr : s.cpu.readReg64 (.gpr 30#5) = retPc)
    (hcrTopK : s.cpu.mem.canRead (cfgPtr + 0x80#64) 8 = true)
    (hrdTopK : s.cpu.mem.read64 (cfgPtr + 0x80#64) = BitVec.ofNat 64 topK)
    (hcrBufPtr : s.cpu.mem.canRead (cfgPtr + 0x50#64) 8 = true)
    (hrdBufPtr : s.cpu.mem.read64 (cfgPtr + 0x50#64) = bufAddr)
    (hcrLm : ∀ i < vocabCount, s.cpu.mem.canRead (lmOutPtr + BitVec.ofNat 64 (64 * i)) 2 = true)
    (hcrBuf : s.cpu.mem.canRead bufAddr (8 * topK) = true)
    (hcwBuf : s.cpu.mem.canWrite bufAddr (8 * topK) = true)
    (hbuf : TopKBufMatches s.cpu.mem bufAddr acc)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = retPc →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      (∀ a, (∀ j < 8 * topK, a ≠ bufAddr + BitVec.ofNat 64 j) → s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, 16 ≤ r.toNat → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      (match exactTopKStepList acc (memReadLmHeadLogits s.cpu.mem lmOutPtr candTok vocabCount) with
       | .ok finalAcc =>
         s'.cpu.readReg64 .x0 = 0#64 ∧ TopKBufMatches s'.cpu.mem bufAddr finalAcc
       | .error badTok =>
         s'.cpu.readReg64 .x0 = 1#64 ∧ s'.cpu.readReg64 .x1 = badTok.toBitVec.zeroExtend 64) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  have hshl : (BitVec.ofNat 64 (topK - 1)) <<< 3 = BitVec.ofNat 64 (8 * (topK - 1)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : topK - 1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by omega : 8 * (topK - 1) < 2 ^ 64),
        Nat.shiftLeft_eq, Nat.mul_comm]
    exact Nat.mod_eq_of_lt (by omega : 2 ^ 3 * (topK - 1) < 2 ^ 64)
  refine ls_movReg 613 .x3 .x0 lmOutPtr hrun hpc hcode hx0 ?_
  refine ls_movReg 614 .x4 .x1 (BitVec.ofNat 64 candTok) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hx1]) ?_
  refine ls_movReg 615 .x5 .x2 (BitVec.ofNat 64 vocabCount) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hx2]) ?_
  refine ls_ldr64 616 .x6 (.gpr 19#5) 0x80#64 (cfgPtr + 0x80#64) (BitVec.ofNat 64 topK)
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hcrTopK hrdTopK ?_
  refine ls_subImm 617 .x7 .x6 1#12 false (BitVec.ofNat 64 (topK - 1)) (by simp [hrun]) rfl hcode
    (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          show (6#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl]
        rw [bv64_sub_ofNat (by omega) (by omega)]) ?_
  refine ls_ldr64 618 .x8 (.gpr 19#5) 0x50#64 (cfgPtr + 0x50#64) bufAddr
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hcrBufPtr hrdBufPtr ?_
  refine ls_addRegLsl 619 .x7 .x8 .x7 3 (bufAddr + BitVec.ofNat 64 (8 * (topK - 1)))
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hshl]) ?_
  refine ls_movz 620 .x12 0x7fff#16 0 0x7fff#64 (by simp [hrun]) rfl hcode ?_
  refine ls_movz 621 .x13 0x7c00#16 0 0x7c00#64 (by simp [hrun]) rfl hcode ?_
  refine ls_movz 622 .x14 0x8000#16 0 0x8000#64 (by simp [hrun]) rfl hcode ?_
  refine ls_movz 623 .x15 0xffff#16 0 0xffff#64 (by simp [hrun]) rfl hcode ?_
  refine topk_loop_spec vocabCount (retPc := retPc) htkPos haccLen hsorted hvalid h8k htokLt hdisj
    (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr])
    (by simp [readReg64_writeReg64_gpr, hlr])
    hcrLm hcrBuf hcwBuf hbuf ?_
  intro s' hrun' hpc' hf' hout' hos' hdev' hreg' hmatch'
  refine hcont s' hrun' hpc' hf' hout' hos' hdev' ?_ hmatch'
  intro r hr
  rw [hreg' r hr]
  by_cases h31 : r = 31#5; · subst h31; rfl
  · have hlt16 : ∀ k : Nat, k < 16 → r ≠ BitVec.ofNat 5 k := fun k hk h => by
      subst h; simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 32)] at hr; omega
    simp [readReg64_writeReg64_gpr, beq_false_of_ne h31,
      beq_false_of_ne (hlt16 3 (by omega)), beq_false_of_ne (hlt16 4 (by omega)),
      beq_false_of_ne (hlt16 5 (by omega)), beq_false_of_ne (hlt16 6 (by omega)),
      beq_false_of_ne (hlt16 7 (by omega)), beq_false_of_ne (hlt16 8 (by omega)),
      beq_false_of_ne (hlt16 12 (by omega)), beq_false_of_ne (hlt16 13 (by omega)),
      beq_false_of_ne (hlt16 14 (by omega)), beq_false_of_ne (hlt16 15 (by omega))]

end Vane.Proofs.Elf.LlmTopKLoop
