module

public import Vane.Proofs.Elf.Llm.TopK.Props
import all Vane.Proofs.Elf.Llm.TopK.Props
import Vane.Proofs.Elf.Server.Inv
import all Vane.Proofs.Elf.Llm.LeafLoops
import Vane.Proofs.Elf.ServerStepComb
import Vane.Proofs.Elf.Llm.Host.PackHelpers
import Vane.Proofs.Elf.Core.VaneSep.StructPack
public import Vane.Proofs.Elf.Llm.TopK.LoopHelpers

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
open Vane.Proofs.Elf.Decode
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmTopKProps
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.Core.VaneSep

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
      (∀ r : BitVec 5, regNotIn r [10#5, 11#5] = true → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr) :
    VaneServerStepReachesTrace target done s tr := by
  refine ls_andReg 632 .x11 .x9 .x14 (u'.toBitVec.zeroExtend 64 &&& 0x8000#64) hrun hpc hcode
    (by rw [hx9, hx14]) ?_
  by_cases hSign : u'.toBitVec.zeroExtend 64 &&& 0x8000#64 = 0#64
  · refine ls_cbnz_false 633 .x11 0xc#64 hrun rfl hcode
      (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_self_reg, hSign]) ?_
    refine ls_eorReg 634 .x10 .x9 .x14 ((fp16OrderKey u').toBitVec.zeroExtend 64) hrun rfl hcode
      (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg,
            hx9, hx14, bv64_fp16OrderKey_pos hIdem hSign]) ?_
    refine ls_b 635 638 0xc#64 hrun rfl hcode ?_
    refine hcont _ hrun rfl rfl rfl rfl
      (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_self_reg])
      (fun r hr => by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_notIn (h := hr)])
  · refine ls_cbnz_true 633 636 .x11 0xc#64 hrun rfl hcode
      (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_self_reg]; exact hSign) ?_
    refine ls_mvn 636 .x10 .x9 (~~~(u'.toBitVec.zeroExtend 64)) hrun rfl hcode
      (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, hx9]) ?_
    refine ls_andReg 637 .x10 .x10 .x15 ((fp16OrderKey u').toBitVec.zeroExtend 64) hrun rfl hcode
      (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg,
            readReg64_writeReg64_self_reg, hx15, bv64_fp16OrderKey_neg hIdem hSign]) ?_
    refine hcont _ hrun rfl rfl rfl rfl
      (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_self_reg])
      (fun r hr => by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_notIn (h := hr)])

/-- Shared 7-instruction Top-K candidate-vs-slot comparison sequence used at both
    `pcAt 638..644` (`ptrReg = .x7`, `worsePc = 664`, `betterPc = 645`) and
    `pcAt 649..655` (`ptrReg = .x2`, `worsePc = 661`, `betterPc = 656`).
    Branches to `pcAt betterPc` iff `topKBetter candKey (UInt32.ofNat candTok) slot.1 slot.2.tokenId = true`,
    else to `pcAt worsePc`, clobbering only `x11` and flags. -/
private theorem topk_cmp_slot_spec {target : TaskStream.Target} {done : VaneState → List VaneEffect → Prop}
    {s : VaneState} {tr : List VaneEffect}
    (pcBase worsePc betterPc : Nat) (ptrReg : Reg) (ccOff hiOff csOff : BitVec 64)
    {slotPtr : BitVec 64} {candTok : Nat} {candKey : UInt16} {slot : UInt16 × TopKEntry}
    (hptrNe11 : regDiff ptrReg .x11 = true)
    (htokLt : candTok < 2 ^ 32)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt pcBase)
    (hcode : LlmCodeLoaded s.cpu.mem)
    (hptr : s.cpu.readReg64 ptrReg = slotPtr)
    (hx4 : s.cpu.readReg64 .x4 = BitVec.ofNat 64 candTok)
    (hx10 : s.cpu.readReg64 .x10 = candKey.toBitVec.zeroExtend 64)
    (hcrSlot : s.cpu.mem.canRead slotPtr 8 = true)
    (hSlot : TopKSlotAt s.cpu.mem slotPtr slot)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = (if topKBetter candKey (UInt32.ofNat candTok) slot.1 slot.2.tokenId then pcAt betterPc else pcAt worsePc) →
      s'.cpu.mem = s.cpu.mem →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, r ≠ 11#5 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace target done s' tr)
    (hidx0 : pcBase < LLM_START_INSTR_COUNT := by decide)
    (heq0 : asmInstrToArm64 (llmServerStartInstrAt pcBase) = .ldr .W32 .H16 false .x11 (.Offset ptrReg 6#64) := by rfl)
    (hsp0 : checkRegSPAligned s.cpu ptrReg = true := by rfl)
    (hidx1 : pcBase + 1 < LLM_START_INSTR_COUNT := by decide)
    (heq1 : asmInstrToArm64 (llmServerStartInstrAt (pcBase + 1)) = .addSubShift .W64 .SUBS .xzr .x10 .x11 .LSL 0 := by rfl)
    (hidx2 : pcBase + 2 < LLM_START_INSTR_COUNT := by decide)
    (heq2 : asmInstrToArm64 (llmServerStartInstrAt (pcBase + 2)) = .bCond .CC ccOff := by rfl)
    (hdst2 : pcAt (pcBase + 2) + ccOff = pcAt worsePc := by decide)
    (hidx3 : pcBase + 3 < LLM_START_INSTR_COUNT := by decide)
    (heq3 : asmInstrToArm64 (llmServerStartInstrAt (pcBase + 3)) = .bCond .HI hiOff := by rfl)
    (hdst3 : pcAt (pcBase + 3) + hiOff = pcAt betterPc := by decide)
    (hidx4 : pcBase + 4 < LLM_START_INSTR_COUNT := by decide)
    (heq4 : asmInstrToArm64 (llmServerStartInstrAt (pcBase + 4)) = .ldr .W32 .W32 false .x11 (.Offset ptrReg 0#64) := by rfl)
    (hidx5 : pcBase + 5 < LLM_START_INSTR_COUNT := by decide)
    (heq5 : asmInstrToArm64 (llmServerStartInstrAt (pcBase + 5)) = .addSubShift .W64 .SUBS .xzr .x4 .x11 .LSL 0 := by rfl)
    (hidx6 : pcBase + 6 < LLM_START_INSTR_COUNT := by decide)
    (heq6 : asmInstrToArm64 (llmServerStartInstrAt (pcBase + 6)) = .bCond .CS csOff := by rfl)
    (hdst6 : pcAt (pcBase + 6) + csOff = pcAt worsePc := by decide)
    (hfall : pcBase + 7 = betterPc := by decide) :
    VaneServerStepReachesTrace target done s tr := by
  have hcrKey : s.cpu.mem.canRead (slotPtr + 6#64) 2 = true := (canRead_split_add (a := 6) (b := 2) hcrSlot).2
  have hcrTok : s.cpu.mem.canRead slotPtr 4 = true := (canRead_split_add (a := 4) (b := 4) hcrSlot).1
  refine ls_ldrh pcBase .x11 ptrReg 6#64 (slotPtr + 6#64) slot.1.toBitVec hrun hpc hcode
    (by rw [hptr]) hcrKey hSlot.2.2 ?_ hidx0 heq0 hsp0
  refine ls_cmpReg (pcBase + 1) .x10 .x11 hrun rfl hcode ?_ hidx1 heq1
  by_cases hLo : candKey.toNat < slot.1.toNat
  · have hBetF : topKBetter candKey (UInt32.ofNat candTok) slot.1 slot.2.tokenId = false :=
      (topKBetter_false_iff _ _ _ _).mpr (Or.inl hLo)
    refine ls_bCond_true (pcBase + 2) worsePc .CC ccOff hrun rfl hcode
      (by simp (discharger := decide) only [setPC_pstate, setPState_pstate, setPC_readReg64,
            readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg, hx10,
            condHolds_lo_after_cmp64, decide_eq_true_eq, u16_zeroExtend_toNat]; exact hLo) ?_ hidx2 heq2 hdst2
    exact hcont _ hrun (by simp only [hBetF, Bool.false_eq_true, ↓reduceIte]; rfl) rfl rfl rfl
      (fun r h11 => by simp only [setPC_readReg64, setPState_readReg64]; exact readReg64_writeReg64_gpr_ne _ h11 _)
  · refine ls_bCond_false (pcBase + 2) .CC ccOff hrun rfl hcode
      (by simp (discharger := decide) only [setPC_pstate, setPState_pstate, setPC_readReg64,
            readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg, hx10,
            condHolds_lo_after_cmp64, decide_eq_false_iff_not, u16_zeroExtend_toNat]; exact hLo) ?_ hidx2 heq2
    by_cases hHi : slot.1.toNat < candKey.toNat
    · have hBetT : topKBetter candKey (UInt32.ofNat candTok) slot.1 slot.2.tokenId = true :=
        (topKBetter_iff _ _ _ _).mpr (Or.inl hHi)
      refine ls_bCond_true (pcBase + 3) betterPc .HI hiOff hrun rfl hcode
        (by simp (discharger := decide) only [setPC_pstate, setPState_pstate, setPC_readReg64,
              readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg, hx10,
              condHolds_hi_after_cmp64, decide_eq_true_eq, u16_zeroExtend_toNat]; exact hHi) ?_ hidx3 heq3 hdst3
      exact hcont _ hrun (by simp only [hBetT, ↓reduceIte]; rfl) rfl rfl rfl
        (fun r h11 => by simp only [setPC_readReg64, setPState_readReg64]; exact readReg64_writeReg64_gpr_ne _ h11 _)
    · have hKeyEq : candKey.toNat = slot.1.toNat := by omega
      refine ls_bCond_false (pcBase + 3) .HI hiOff hrun rfl hcode
        (by simp (discharger := decide) only [setPC_pstate, setPState_pstate, setPC_readReg64,
              readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg, hx10,
              condHolds_hi_after_cmp64, decide_eq_false_iff_not, u16_zeroExtend_toNat]; exact hHi) ?_ hidx3 heq3
      refine ls_ldr32 (pcBase + 4) .x11 ptrReg 0#64 slotPtr slot.2.tokenId.toBitVec hrun rfl hcode
        (by simp only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_diff_reg _ _ _ _ hptrNe11, hptr, BitVec.add_zero])
        hcrTok hSlot.1 ?_ hidx4 heq4 (by
          cases ptrReg with
          | gpr _ => rfl
          | xzr => rfl
          | sp => exact hsp0)
      refine ls_cmpReg (pcBase + 5) .x4 .x11 hrun rfl hcode ?_ hidx5 heq5
      have hTokEq : (UInt32.ofNat candTok).toNat = candTok := by
        change candTok % 2 ^ 32 = candTok; exact Nat.mod_eq_of_lt htokLt
      by_cases hHs : slot.2.tokenId.toNat ≤ candTok
      · have hBetF : topKBetter candKey (UInt32.ofNat candTok) slot.1 slot.2.tokenId = false :=
          (topKBetter_false_iff _ _ _ _).mpr (Or.inr ⟨hKeyEq, hTokEq.symm ▸ hHs⟩)
        refine ls_bCond_true (pcBase + 6) worsePc .CS csOff hrun rfl hcode
          (by simp (discharger := decide) only [setPC_pstate, setPState_pstate, setPC_readReg64,
                setPState_readReg64, readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg, hx4,
                condHolds_hs_after_cmp64, decide_eq_true_eq, u32_zeroExtend_toNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : candTok < 2 ^ 64)]; exact hHs) ?_ hidx6 heq6 hdst6
        exact hcont _ hrun (by simp only [hBetF, Bool.false_eq_true, ↓reduceIte]; rfl) rfl rfl rfl
          (fun r h11 => by
            simp only [setPC_readReg64, setPState_readReg64]
            rw [readReg64_writeReg64_gpr_ne _ h11 _, setPC_readReg64, setPC_readReg64, setPC_readReg64,
                setPState_readReg64, setPC_readReg64, readReg64_writeReg64_gpr_ne _ h11 _])
      · have hBetT : topKBetter candKey (UInt32.ofNat candTok) slot.1 slot.2.tokenId = true :=
          (topKBetter_iff _ _ _ _).mpr (Or.inr ⟨hKeyEq, by omega⟩)
        refine ls_bCond_false (pcBase + 6) .CS csOff hrun rfl hcode
          (by simp (discharger := decide) only [setPC_pstate, setPState_pstate, setPC_readReg64,
                setPState_readReg64, readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg, hx4,
                condHolds_hs_after_cmp64, decide_eq_false_iff_not, u32_zeroExtend_toNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : candTok < 2 ^ 64)]; exact hHs) ?_ hidx6 heq6
        exact hcont _ hrun (by simp only [hBetT, ↓reduceIte, Nat.add_assoc, hfall]; rfl) rfl rfl rfl
          (fun r h11 => by
            simp only [setPC_readReg64, setPState_readReg64]
            rw [readReg64_writeReg64_gpr_ne _ h11 _, setPC_readReg64, setPC_readReg64, setPC_readReg64,
                setPState_readReg64, setPC_readReg64, readReg64_writeReg64_gpr_ne _ h11 _])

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
        TopKSlotAt s.cpu.mem (bufAddr + BitVec.ofNat 64 (8 * i))
          (initRev.reverse[i]'(by simp only [List.length_reverse, hlen]; exact hi))) →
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
        (∀ r : BitVec 5, regNotIn r [0#5, 1#5, 2#5, 11#5] = true →
          s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
        VaneServerStepReachesTrace target done s' tr) →
      VaneServerStepReachesTrace target done s tr := by
  induction rem with
  | zero =>
    intro s tr bufAddr candTok topK candLogit candKey initRev suffix hlen htot h8k htokLt
      hrun hpc hcode hx0 hx1 hx4 hx9 hx10 _ hcw _ hsuf hcont
    cases initRev with
    | cons _ _ => cases hlen
    | nil =>
      have hcw0 : s.cpu.mem.canWrite bufAddr 8 = true :=
        by simpa using canWrite_sub_range hcw (off := 0) (len := 8) (by omega)
      refine ls_cbz_true 647 661 .x1 0x38#64 hrun hpc hcode hx1 ?_
      refine topk_store_spec (candLogit := candLogit) (candKey := candKey) htokLt hrun rfl hcode
        (by simpa [Nat.mul_zero, BitVec.add_zero] using hx0) hx4 hx9 hx10 hcw0 ?_
      intro s' hrun' hpc' hf' hslot0 hout' hos' hdev' hreg'
      refine hcont s' hrun' hpc' hf' ?_ (fun a ha => hout' a fun k hk => ha k (by omega)) hos' hdev' (fun r _ => hreg' r)
      intro i hi
      simp only [insertTopKBackAux, List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append] at hi ⊢
      cases i with
      | zero => simpa only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero] using hslot0
      | succ i' =>
        have hi' : i' < suffix.length := by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hi
        have ha' : bufAddr + BitVec.ofNat 64 (8 * (0 + 1 + i')) = bufAddr + BitVec.ofNat 64 (8 * (i' + 1)) := by
          congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
        refine topKSlotAt_of_read8_eq (fun k hk => ?_) (ha' ▸ hsuf i' hi')
        rw [bv64_add_ofNat_eq]
        exact hout' _ fun j hj => bv64_add_ne_of_lt (by omega) (by omega) (by omega)
  | succ r' ih =>
    intro s tr bufAddr candTok topK candLogit candKey initRev suffix hlen htot h8k htokLt
      hrun hpc hcode hx0 hx1 hx4 hx9 hx10 hcr hcw hpref hsuf hcont
    cases initRev with
    | nil => cases hlen
    | cons prev restRev =>
      have hrestLen : restRev.length = r' := by simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen
      let curPtr := bufAddr + BitVec.ofNat 64 (8 * (r' + 1))
      let prevPtr := bufAddr + BitVec.ofNat 64 (8 * r')
      have hsub8 : curPtr - 8#64 = prevPtr := by
        dsimp only [curPtr, prevPtr]
        rw [BitVec.sub_eq_add_neg, BitVec.add_assoc, ← BitVec.sub_eq_add_neg,
            show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, bv64_sub_ofNat (by omega) (by omega)]
        congr 2
      have hcrPrev : s.cpu.mem.canRead prevPtr 8 = true := canRead_sub_range hcr (by omega)
      have hcwCur : s.cpu.mem.canWrite curPtr 8 = true := canWrite_sub_range hcw (by omega)
      have hPrevSlot : TopKSlotAt s.cpu.mem prevPtr prev := by
        have hp := hpref r' (Nat.lt_succ_self r')
        have heq : (prev :: restRev).reverse[r']'(by simp only [List.length_reverse, List.length_cons, hrestLen]; exact Nat.lt_succ_self _) = prev := by
          simp only [List.reverse_cons]
          rw [List.getElem_append_right (by simp only [List.length_reverse, hrestLen, Nat.le_refl])]
          simp only [List.length_reverse, hrestLen, Nat.sub_self, List.getElem_cons_zero]
        exact heq ▸ hp
      refine ls_cbz_false 647 .x1 0x38#64 hrun hpc hcode (hx1 ▸ bv64_ofNat_succ_ne_zero (by omega)) ?_
      refine ls_subImm 648 .x2 .x0 8#12 false prevPtr hrun rfl hcode
        (by simp only [setPC_readReg64, hx0, Bool.false_eq_true, ↓reduceIte,
              show BitVec.zeroExtend 64 8#12 = 8#64 from rfl, curPtr, hsub8]) ?_
      refine topk_cmp_slot_spec 649 661 656 .x2 0x28#64 0x10#64 0x18#64
        (slotPtr := prevPtr) (candTok := candTok) (candKey := candKey) (slot := prev)
        rfl htokLt hrun rfl hcode
        (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_self_reg])
        (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, hx4])
        (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, hx10])
        hcrPrev hPrevSlot ?_
      intro sC hCrun hCpc hCmem hCos hCdev hCreg
      simp only [setPC_mem, writeReg64_mem] at hCmem
      have hCcode := hCmem ▸ hcode
      have hCregS : ∀ r : BitVec 5, regNotIn r [2#5, 11#5] = true →
          sC.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr => by
        rw [hCreg r (reg_ne_of_notIn hr rfl)]
        simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_notIn (h := hr)]
      cases hBet : topKBetter candKey (UInt32.ofNat candTok) prev.1 prev.2.tokenId
      · rw [hBet] at hCpc; simp only [Bool.false_eq_true, ↓reduceIte] at hCpc
        refine topk_store_spec htokLt hCrun hCpc hCcode
          (by rw [hCregS 0#5 rfl, hx0]) (by rw [hCregS 4#5 rfl, hx4])
          (by rw [hCregS 9#5 rfl, hx9]) (by rw [hCregS 10#5 rfl, hx10]) (hCmem ▸ hcwCur) ?_
        intro s' hrun' hpc' hf' hslotCur hout' hos' hdev' hreg'
        refine hcont s' hrun' hpc' (hCmem ▸ hf') ?_
          (fun a ha => by
            rw [hout' a fun k hk => by rw [bv64_add_ofNat_eq]; exact ha (8 * (r' + 1) + k) (by omega), hCmem])
          (hos'.trans hCos) (hdev'.trans hCdev) (fun r hr => (hreg' r).trans (hCregS r (regNotIn_sub hr rfl)))
        intro i hi
        simp only [insertTopKBackAux, hBet, Bool.false_eq_true, ↓reduceIte] at hi ⊢
        have hFlat : (((candKey, { tokenId := UInt32.ofNat candTok, logitFp16 := candLogit }) ::
            prev :: restRev).reverse ++ suffix) =
            (prev :: restRev).reverse ++
              ((candKey, { tokenId := UInt32.ofNat candTok, logitFp16 := candLogit }) :: suffix) := by
          simp only [List.reverse_cons, List.append_assoc, List.cons_append, List.nil_append]
        by_cases hilt : i < r' + 1
        · have hElem : ((((candKey, { tokenId := UInt32.ofNat candTok, logitFp16 := candLogit }) ::
              prev :: restRev).reverse ++ suffix)[i]'hi) =
              ((prev :: restRev).reverse[i]'(by simp only [List.length_reverse, List.length_cons, hrestLen]; omega)) := by
            simp only [hFlat]; rw [List.getElem_append_left (by simp only [List.length_reverse, List.length_cons, hrestLen]; omega)]
          rw [hElem]
          refine topKSlotAt_of_read8_eq (fun k hk => ?_) (hpref i hilt)
          rw [bv64_add_ofNat_eq, hout' _ fun j hj => by
            rw [bv64_add_ofNat_eq]; exact bv64_add_ne_of_lt (by omega) (by omega) (by omega), hCmem]
        · by_cases heq : i = r' + 1
          · subst heq
            have hElem : ((((candKey, { tokenId := UInt32.ofNat candTok, logitFp16 := candLogit }) ::
                prev :: restRev).reverse ++ suffix)[r' + 1]'hi) =
                (candKey, { tokenId := UInt32.ofNat candTok, logitFp16 := candLogit }) := by
              simp only [hFlat]
              rw [List.getElem_append_right (by simp only [List.length_reverse, List.length_cons, hrestLen, Nat.le_refl])]
              simp only [List.length_reverse, List.length_cons, hrestLen, Nat.sub_self, List.getElem_cons_zero]
            rw [hElem]; exact hslotCur
          · have hiS : i - (r' + 2) < suffix.length := by
              simp only [List.length_append, List.length_reverse, List.length_cons, hrestLen] at hi; omega
            have hElem : ((((candKey, { tokenId := UInt32.ofNat candTok, logitFp16 := candLogit }) ::
                prev :: restRev).reverse ++ suffix)[i]'hi) = suffix[i - (r' + 2)]'hiS := by
              have hsub : i - (prev :: restRev).reverse.length = (i - (r' + 2)) + 1 := by
                simp only [List.length_reverse, List.length_cons, hrestLen]; omega
              simp only [hFlat]
              rw [List.getElem_append_right (by simp only [List.length_reverse, List.length_cons, hrestLen]; omega)]
              simp only [hsub, List.getElem_cons_succ]
            rw [hElem]
            have haddrEq : bufAddr + BitVec.ofNat 64 (8 * i) =
                bufAddr + BitVec.ofNat 64 (8 * (r' + 1 + 1 + (i - (r' + 2)))) := by
              congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
            rw [haddrEq]
            refine topKSlotAt_of_read8_eq (fun k hk => ?_) (hsuf (i - (r' + 2)) hiS)
            rw [← haddrEq, bv64_add_ofNat_eq, hout' _ fun j hj => by
              rw [bv64_add_ofNat_eq]; exact bv64_add_ne_of_lt (by omega) (by omega) (by omega), hCmem]
      · rw [hBet] at hCpc; simp only [↓reduceIte] at hCpc
        have hCx2 : sC.cpu.readReg64 .x2 = prevPtr := by
          rw [hCreg 2#5 (by decide)]; simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_self_reg]
        obtain ⟨hf1, _, hout1⟩ := packU64_mem s.cpu.mem curPtr (s.cpu.mem.read64 prevPtr) hcwCur
        have hf1' : MemFramePreserved s.cpu.mem (s.cpu.mem.write64 curPtr (s.cpu.mem.read64 prevPtr)) := hf1
        have hcode1 : LlmCodeLoaded (sC.cpu.mem.write64 curPtr (s.cpu.mem.read64 prevPtr)) :=
          hCmem.symm ▸ hcode.of_keepsFrozen hf1.1
        refine ls_ldr64 656 .x11 .x2 0#64 prevPtr (s.cpu.mem.read64 prevPtr) hCrun hCpc hCcode
          (by rw [hCx2, BitVec.add_zero]) (hCmem ▸ hcrPrev) (hCmem ▸ rfl) ?_
        refine ls_str64 657 .x11 .x0 0#64 curPtr (s.cpu.mem.read64 prevPtr) hCrun rfl hCcode
          (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, hCregS 0#5 rfl, hx0, BitVec.add_zero, curPtr])
          (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_self_reg]) (hCmem ▸ hcwCur) ?_
        refine ls_movReg 658 .x0 .x2 prevPtr hCrun rfl hcode1
          (by simp (discharger := decide) only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_diff_reg, hCx2]) ?_
        refine ls_subImm 659 .x1 .x1 1#12 false (BitVec.ofNat 64 r') hCrun rfl hcode1
          (by simp (discharger := decide) only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_diff_reg,
                hCregS 1#5 rfl, hx1, Bool.false_eq_true, ↓reduceIte]
              exact bv64_sub_one_ofNat (by omega)) ?_
        refine ls_b 660 647 0xffffffffffffffcc#64 hCrun rfl hcode1 ?_
        apply srv_with_state; intro s1 hs1
        have h1_mem : s1.cpu.mem = s.cpu.mem.write64 curPtr (s.cpu.mem.read64 prevPtr) := by rw [hs1]; exact hCmem ▸ rfl
        refine ih (s := s1) (bufAddr := bufAddr) (candTok := candTok) (topK := topK)
          (candLogit := candLogit) (candKey := candKey) (initRev := restRev) (suffix := prev :: suffix)
          hrestLen (by simp only [List.length_cons]; omega) h8k htokLt
          (hs1 ▸ hCrun) (by rw [hs1]; rfl) (by rw [h1_mem]; exact hcode.of_keepsFrozen hf1.1)
          (by rw [hs1]; simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg, prevPtr])
          (by rw [hs1]; simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_self_reg])
          (by rw [hs1]; simp (discharger := decide) only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_diff_reg, hCregS 4#5 rfl, hx4])
          (by rw [hs1]; simp (discharger := decide) only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_diff_reg, hCregS 9#5 rfl, hx9])
          (by rw [hs1]; simp (discharger := decide) only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_diff_reg, hCregS 10#5 rfl, hx10])
          (h1_mem ▸ hf1'.canRead hcr) (h1_mem ▸ hf1'.canWrite hcw) ?_ ?_ ?_
        · intro i hi
          rw [h1_mem]
          have hpr := hpref i (Nat.lt_succ_of_lt hi)
          have hElem : (prev :: restRev).reverse[i]'(by simp only [List.length_reverse, List.length_cons, hrestLen]; omega) =
              restRev.reverse[i]'(by simp only [List.length_reverse, hrestLen]; exact hi) := by
            simp only [List.reverse_cons]; rw [List.getElem_append_left (by simp only [List.length_reverse, hrestLen]; exact hi)]
          refine topKSlotAt_of_read8_eq (fun k hk => ?_) (hElem ▸ hpr)
          rw [bv64_add_ofNat_eq]
          exact hout1 _ fun j hj => by dsimp only [curPtr]; rw [bv64_add_ofNat_eq]; exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
        · intro i hi
          rw [h1_mem]
          cases i with
          | zero => exact topKSlotAt_write64_copy hPrevSlot
          | succ i' =>
            have hi' : i' < suffix.length := by simpa only [List.length_cons, Nat.add_lt_add_iff_right] using hi
            have ha : bufAddr + BitVec.ofNat 64 (8 * (r' + 1 + (i' + 1))) =
                bufAddr + BitVec.ofNat 64 (8 * (r' + 1 + 1 + i')) := by
              congr 1; exact congrArg (BitVec.ofNat 64) (by omega)
            rw [ha]
            refine topKSlotAt_of_read8_eq (fun k hk => ?_) (hsuf i' hi')
            rw [bv64_add_ofNat_eq]
            exact hout1 _ fun j hj => by dsimp only [curPtr]; rw [bv64_add_ofNat_eq]; exact bv64_add_ne_of_lt (by omega) (by omega) (by omega)
        · intro s' hrun' hpc' hf' hbuf' hout' hos' hdev' hreg'
          refine hcont s' hrun' hpc' (hf1'.trans (h1_mem ▸ hf'))
            (by simp only [insertTopKBackAux, hBet, ↓reduceIte, List.reverse_cons, List.append_assoc, List.singleton_append]; exact hbuf')
            (fun a ha => by
              rw [hout' a ha, h1_mem]
              exact hout1 a fun k hk => by dsimp only [curPtr]; rw [bv64_add_ofNat_eq]; exact ha (8 * (r' + 1) + k) (by omega))
            (hos'.trans (by rw [hs1]; exact hCos)) (hdev'.trans (by rw [hs1]; exact hCdev))
            (fun r hr => by
              rw [hreg' r hr, hs1]
              simp (discharger := decide) only [setPC_readReg64, setMem_readReg64, readReg64_writeReg64_notIn (h := hr)]
              exact hCregS r (regNotIn_sub hr rfl))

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
      (∀ r : BitVec 5, regNotIn r [0#5, 1#5, 2#5, 11#5] = true →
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
      rw [hRev, haccLen] at hlen; simp only [List.length_cons] at hlen; omega
    have hAccEq : acc = initRev.reverse ++ [last] := by
      simpa only [List.reverse_reverse, List.reverse_cons] using congrArg List.reverse hRev
    have hBackEq : insertTopKBack candKey candEntry acc = acc' :=
      insertTopKBack_eq_insertTopKList candKey candEntry acc hsorted hvalid
    let lastPtr := bufAddr + BitVec.ofNat 64 (8 * (topK - 1))
    have hLastSlot : TopKSlotAt s.cpu.mem lastPtr last := by
      have h := hbuf (topK - 1) (by omega)
      have heq : acc[topK - 1]'(by omega) = last := by
        simp only [hAccEq]; rw [List.getElem_append_right (by simp only [List.length_reverse, hInitLen, Nat.le_refl])]
        simp only [List.length_reverse, hInitLen, Nat.sub_self, List.getElem_cons_zero]
      exact heq ▸ h
    have hcrLast : s.cpu.mem.canRead lastPtr 8 = true := canRead_sub_range hcrBuf (by omega)
    refine topk_cmp_slot_spec 638 664 645 .x7 0x60#64 0x10#64 0x50#64
      (slotPtr := lastPtr) (candTok := candTok) (candKey := candKey) (slot := last)
      rfl htokLt hrun hpc hcode hx7 hx4 hx10 hcrLast hLastSlot ?_
    intro sC hCrun hCpc hCmem hCos hCdev hCreg
    cases hBet : topKBetter candKey candEntry.tokenId last.1 last.2.tokenId
    · rw [hBet] at hCpc; simp only [Bool.false_eq_true, ↓reduceIte] at hCpc
      have hAccUnch : acc' = acc := by
        rw [← hBackEq]; simp only [insertTopKBack, hRev, hBet, Bool.false_eq_true, ↓reduceIte]
      exact hcont sC hCrun hCpc (hCmem ▸ MemFramePreserved.refl _)
        (by change TopKBufMatches _ _ acc'; rw [hAccUnch, hCmem]; exact hbuf)
        (fun _ _ => by rw [hCmem]) hCos hCdev (fun r hr => hCreg r (reg_ne_of_notIn hr rfl))
    · rw [hBet] at hCpc; simp only [↓reduceIte] at hCpc
      have hCcode := hCmem ▸ hcode
      refine ls_movReg 645 .x0 .x7 lastPtr hCrun hCpc hCcode (by rw [hCreg 7#5 (by decide), hx7]) ?_
      refine ls_subImm 646 .x1 .x6 1#12 false (BitVec.ofNat 64 (topK - 1)) hCrun rfl hCcode
        (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg,
              hCreg 6#5 (by decide), hx6, Bool.false_eq_true, ↓reduceIte]
            rw [show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl, bv64_sub_ofNat htkPos (by omega)]) ?_
      refine topk_shift_loop_spec (topK - 1) (bufAddr := bufAddr) (candTok := candTok) (topK := topK)
        (candLogit := u') (candKey := candKey) (initRev := initRev) (suffix := [])
        hInitLen (by simp only [List.length_nil]; omega) h8k htokLt hCrun rfl hCcode
        (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg, lastPtr])
        (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_self_reg])
        (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, hCreg 4#5 (by decide), hx4])
        (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, hCreg 9#5 (by decide), hx9])
        (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, hCreg 10#5 (by decide), hx10])
        (hCmem ▸ hcrBuf) (hCmem ▸ hcwBuf)
        (fun i hi => by
          have h := hbuf i (by omega)
          have heq : acc[i]'(by omega) = initRev.reverse[i]'(by simp only [List.length_reverse, hInitLen]; exact hi) := by
            simp only [hAccEq]; rw [List.getElem_append_left (by simp only [List.length_reverse, hInitLen]; exact hi)]
          exact hCmem ▸ heq ▸ h)
        (fun _ hi => absurd hi (Nat.not_lt_zero _)) ?_
      intro sN hNrun hNpc hNfr hNbuf hNout hNos hNdev hNreg
      simp only [setPC_mem, writeReg64_mem] at hNfr hNout
      have hAcc'Eq : (insertTopKBackAux candKey candEntry initRev).reverse ++ [] = acc' := by
        rw [List.append_nil, ← hBackEq]; simp only [insertTopKBack, hRev, hBet, ↓reduceIte]
      rw [hAcc'Eq] at hNbuf
      refine hcont sN hNrun hNpc (hCmem ▸ hNfr) hNbuf (fun a ha => by rw [hNout a ha, hCmem])
        (hNos.trans hCos) (hNdev.trans hCdev) (fun r hr => by
          rw [hNreg r hr]
          simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_notIn (h := hr)]
          exact hCreg r (reg_ne_of_notIn hr rfl))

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
    intro s tr lmOutPtr bufAddr retPc candTok topK acc _ _ _ _ _ _ _ hrun hpc hcode _ _ hx5 _ _ _ _ _ _ _ hlr _ _ _ hbuf hcont
    refine ls_cbz_true 624 671 .x5 0xbc#64 hrun hpc hcode hx5 ?_
    refine ls_movz 671 .x0 0#16 0 0#64 hrun rfl hcode ?_
    refine ls_ret 672 retPc hrun rfl hcode
      (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, hlr]) ?_
    refine hcont _ hrun rfl (MemFramePreserved.refl _) (fun _ _ => rfl) rfl rfl
      (fun r hr => by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_lo (hlo := hr)])
      ⟨by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_self_reg], hbuf⟩
  | succ rem' ih =>
    intro s tr lmOutPtr bufAddr retPc candTok topK acc htkPos haccLen hsorted hvalid h8k htokLt
      hdisj hrun hpc hcode hx3 hx4 hx5 hx6 hx7 hx8 hx12 hx13 hx14 hx15 hlr hcrLm hcrBuf hcwBuf hbuf hcont
    have hcr0 : s.cpu.mem.canRead lmOutPtr 2 = true := by simpa [Nat.mul_zero, BitVec.add_zero] using hcrLm 0 (Nat.zero_lt_succ _)
    let u : BitVec 16 := s.cpu.mem.read16 lmOutPtr
    refine ls_cbz_false 624 .x5 0xbc#64 hrun hpc hcode (hx5 ▸ bv64_ofNat_succ_ne_zero (by omega)) ?_
    refine ls_ldrh 625 .x9 .x3 0#64 lmOutPtr u hrun rfl hcode (by rw [setPC_readReg64, hx3, BitVec.add_zero]) hcr0 rfl ?_
    refine ls_andReg 626 .x10 .x9 .x12 (u.zeroExtend 64 &&& 0x7fff#64) hrun rfl hcode
      (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg, hx12]) ?_
    refine ls_cmpReg 627 .x10 .x13 hrun rfl hcode ?_
    by_cases hNaN : isF16NaN (UInt16.ofBitVec u) = true
    · refine ls_bCond_true 628 668 .HI 0xa0#64 hrun rfl hcode
        (by simp (discharger := decide) only [setPC_pstate, setPState_pstate, setPC_readReg64,
              readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg, hx13,
              condHolds_hi_after_cmp64, decide_eq_true_eq]; exact (bv16_isNaN_iff_hi u).mp hNaN) ?_
      refine ls_movz 668 .x0 1#16 0 1#64 hrun rfl hcode ?_
      refine ls_movReg 669 .x1 .x4 (BitVec.ofNat 64 candTok) hrun rfl hcode
        (by simp (discharger := decide) only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_diff_reg, hx4]) ?_
      refine ls_ret 670 retPc hrun rfl hcode
        (by simp (discharger := decide) only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_diff_reg, hlr]) ?_
      refine hcont _ hrun rfl (MemFramePreserved.refl _) (fun _ _ => rfl) rfl rfl
        (fun r hr => by simp (discharger := decide) only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_lo (hlo := hr)]) ?_
      have hNaN' : isF16NaN (UInt16.ofBitVec (s.cpu.mem.read16 lmOutPtr)) = true := hNaN
      simp only [memReadLmHeadLogits, exactTopKStepList, hNaN', ↓reduceIte]
      refine ⟨by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg], ?_⟩
      simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_self_reg]
      apply BitVec.eq_of_toNat_eq
      rw [u32_zeroExtend_toNat, BitVec.toNat_ofNat]
      change candTok % 2 ^ 64 = candTok % 2 ^ 32
      rw [Nat.mod_eq_of_lt (by omega : candTok < 2 ^ 64), Nat.mod_eq_of_lt (by omega : candTok < 2 ^ 32)]
    · have hNaNF : isF16NaN (UInt16.ofBitVec u) = false := Bool.eq_false_iff.mpr hNaN
      refine ls_bCond_false 628 .HI 0xa0#64 hrun rfl hcode
        (by simp (discharger := decide) only [setPC_pstate, setPState_pstate, setPC_readReg64,
              readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg, hx13,
              condHolds_hi_after_cmp64, decide_eq_false_iff_not]
            exact fun hgt => hNaN ((bv16_isNaN_iff_hi u).mpr hgt)) ?_
      refine ls_cmpReg 629 .x9 .x14 hrun rfl hcode ?_
      let u' : UInt16 := canonicalizeNegZeroU16 (UInt16.ofBitVec u)
      let candKey : UInt16 := fp16OrderKey u'
      let candEntry : TopKEntry := { tokenId := UInt32.ofNat candTok, logitFp16 := u' }
      let acc' := insertTopKList candKey candEntry acc
      have hAtCanon : ∀ sC : VaneState,
          sC.cpu.status = .Running → sC.cpu.pc = pcAt 632 → sC.cpu.mem = s.cpu.mem →
          sC.cpu.os = s.cpu.os → sC.dev = s.dev →
          sC.cpu.readReg64 .x9 = u'.toBitVec.zeroExtend 64 →
          (∀ r : BitVec 5, regNotIn r [9#5, 10#5] = true → sC.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
          VaneServerStepReachesTrace target done sC tr := by
        intro sC hCrun hCpc hCmem hCos hCdev hCx9 hCreg
        refine topk_key_spec (canonicalizeNegZeroU16_idem _) hCrun hCpc (hCmem ▸ hcode) hCx9
          (by rw [hCreg 14#5 rfl, hx14]) (by rw [hCreg 15#5 rfl, hx15]) ?_
        intro sK hKrun hKpc hKmem hKos hKdev hKx10 hKreg
        have hKCreg : ∀ r : BitVec 5, regNotIn r [9#5, 10#5, 11#5] = true →
            sK.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr =>
          (hKreg r (regNotIn_sub hr rfl)).trans (hCreg r (regNotIn_sub hr rfl))
        refine topk_update_spec (candTok := candTok) htkPos haccLen hsorted hvalid h8k (by omega)
          hKrun hKpc (hKmem ▸ hCmem ▸ hcode)
          (by rw [hKCreg 4#5 rfl, hx4]) (by rw [hKCreg 6#5 rfl, hx6]) (by rw [hKCreg 7#5 rfl, hx7])
          (by rw [hKreg 9#5 rfl, hCx9]) hKx10
          (hKmem ▸ hCmem ▸ hcrBuf) (hKmem ▸ hCmem ▸ hcwBuf) (hKmem ▸ hCmem ▸ hbuf) ?_
        intro sN hNrun hNpc hNfr hNbuf hNout hNos hNdev hNreg
        have hNfrS : MemFramePreserved s.cpu.mem sN.cpu.mem := by simpa only [hKmem, hCmem] using hNfr
        have hNcode := hNfrS.codeLoaded hcode
        have hNregS : ∀ r : BitVec 5, regNotIn r [0#5, 1#5, 2#5, 9#5, 10#5, 11#5] = true →
            sN.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr =>
          (hNreg r (regNotIn_sub hr rfl)).trans (hKCreg r (regNotIn_sub hr rfl))
        refine ls_addImm 664 .x3 .x3 64#12 false (lmOutPtr + 64#64) hNrun hNpc hNcode
          (by rw [hNregS 3#5 rfl, hx3]; rfl) ?_
        refine ls_addImm 665 .x4 .x4 1#12 false (BitVec.ofNat 64 (candTok + 1)) hNrun rfl hNcode
          (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg,
                hNregS 4#5 rfl, hx4, Bool.false_eq_true, ↓reduceIte, bv64_add_one_ofNat]) ?_
        refine ls_subImm 666 .x5 .x5 1#12 false (BitVec.ofNat 64 rem') hNrun rfl hNcode
          (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg,
                hNregS 5#5 rfl, hx5, Bool.false_eq_true, ↓reduceIte]
              exact bv64_sub_one_ofNat (by omega)) ?_
        refine ls_b 667 624 0xffffffffffffff54#64 hNrun rfl hNcode ?_
        apply srv_with_state; intro s1 hs1
        have h1_mem : s1.cpu.mem = sN.cpu.mem := by rw [hs1]; rfl
        have hCandValid : TopKEntryValid (candKey, candEntry) :=
          Or.inr ⟨rfl, canonicalizeNegZeroU16_nonNaN hNaNF, canonicalizeNegZeroU16_idem _⟩
        have hSh64 := fun i k => bv64_stride_shift_mul lmOutPtr 64 i k
        have hLogitsEq : memReadLmHeadLogits s1.cpu.mem (lmOutPtr + 64#64) (candTok + 1) rem' =
            memReadLmHeadLogits s.cpu.mem (lmOutPtr + 64#64) (candTok + 1) rem' := by
          apply memReadLmHeadLogits_congr; intro i hi k hk
          rw [h1_mem, hSh64 i k, hNout _ fun j hj => hdisj (i + 1) (Nat.succ_lt_succ hi) k hk j hj, hKmem, hCmem]
        refine ih (s := s1) (lmOutPtr := lmOutPtr + 64#64) (bufAddr := bufAddr) (retPc := retPc)
          (candTok := candTok + 1) (topK := topK) (acc := acc')
          htkPos (by rw [insertTopKList_length, haccLen]) (insertTopKList_sorted _ _ _ hsorted)
          (insertTopKList_valid _ _ _ hCandValid hvalid) h8k (by omega)
          (fun i hi k hk j hj => by rw [hSh64 i k]; exact hdisj (i + 1) (Nat.succ_lt_succ hi) k hk j hj)
          (hs1 ▸ hNrun) (by rw [hs1]; rfl) (h1_mem ▸ hNcode)
          (by rw [hs1]; simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg])
          (by rw [hs1]; simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg])
          (by rw [hs1]; simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_self_reg])
          (by rw [hs1]; simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, hNregS 6#5 rfl, hx6])
          (by rw [hs1]; simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, hNregS 7#5 rfl, hx7])
          (by rw [hs1]; simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, hNregS 8#5 rfl, hx8])
          (by rw [hs1]; simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, hNregS 12#5 rfl, hx12])
          (by rw [hs1]; simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, hNregS 13#5 rfl, hx13])
          (by rw [hs1]; simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, hNregS 14#5 rfl, hx14])
          (by rw [hs1]; simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, hNregS 15#5 rfl, hx15])
          (by rw [hs1]; simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, hNregS 30#5 rfl, hlr])
          (fun i hi => by
            rw [h1_mem]; have := hSh64 i 0; simp only [Nat.add_zero] at this
            rw [this]; exact hNfrS.canRead (hcrLm (i + 1) (Nat.succ_lt_succ hi)))
          (h1_mem ▸ hNfrS.canRead hcrBuf) (h1_mem ▸ hNfrS.canWrite hcwBuf) (h1_mem ▸ hNbuf) ?_
        intro s' hrun' hpc' hf' hout' hos' hdev' hreg' hmatch'
        refine hcont s' hrun' hpc' (hNfrS.trans (h1_mem ▸ hf'))
          (fun a ha => by rw [hout' a ha, h1_mem, hNout a ha, hKmem, hCmem])
          (hos'.trans (by rw [hs1]; exact hNos.trans (hKos.trans hCos)))
          (hdev'.trans (by rw [hs1]; exact hNdev.trans (hKdev.trans hCdev)))
          (fun r hr => by
            rw [hreg' r hr, hs1]
            simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_lo (hlo := hr)]
            exact hNregS r (regNotIn_of_lo hr rfl)) ?_
        have hNaNF' : isF16NaN (UInt16.ofBitVec (s.cpu.mem.read16 lmOutPtr)) = false := hNaNF
        simp only [memReadLmHeadLogits, exactTopKStepList, hNaNF', Bool.false_eq_true, ↓reduceIte]
        rw [← hLogitsEq]; exact hmatch'
      by_cases hNeg0 : UInt16.ofBitVec u = 0x8000
      · have hEq64 : u.zeroExtend 64 = 0x8000#64 := (bv16_eq_negZero_iff u).mp hNeg0
        have hu'0 : u' = 0 := by simp only [u', canonicalizeNegZeroU16, hNeg0, beq_self_eq_true, ↓reduceIte]
        refine ls_bCond_false 630 .NE 0x8#64 hrun rfl hcode
          (by simp (discharger := decide) only [setPC_pstate, setPState_pstate, setPC_readReg64,
                setPState_readReg64, readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg,
                hx14, hEq64, (condHolds_after_cmp64 _ _).2, bne_self_eq_false]) ?_
        refine ls_movz 631 .x9 0#16 0 0#64 hrun rfl hcode ?_
        refine hAtCanon _ hrun rfl rfl rfl rfl
          (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_self_reg, hu'0]; rfl)
          (fun r hr => by simp (discharger := decide) only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_notIn (h := hr)])
      · have hNe64 : u.zeroExtend 64 ≠ 0x8000#64 := fun h => hNeg0 ((bv16_eq_negZero_iff u).mpr h)
        have hu'Eq : u' = UInt16.ofBitVec u := by
          simp only [u', canonicalizeNegZeroU16, beq_false_of_ne hNeg0, Bool.false_eq_true, ↓reduceIte]
        refine ls_bCond_true 630 632 .NE 0x8#64 hrun rfl hcode
          (by simp (discharger := decide) only [setPC_pstate, setPState_pstate, setPC_readReg64,
                setPState_readReg64, readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg,
                hx14, (condHolds_after_cmp64 _ _).2, bne_iff_ne]; exact hNe64) ?_
        refine hAtCanon _ hrun rfl rfl rfl rfl
          (by simp (discharger := decide) only [setPC_readReg64, setPState_readReg64,
                readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg, hu'Eq])
          (fun r hr => by simp (discharger := decide) only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_notIn (h := hr)])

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
  refine ls_movReg 613 .x3 .x0 lmOutPtr hrun hpc hcode hx0 ?_
  refine ls_movReg 614 .x4 .x1 (BitVec.ofNat 64 candTok) hrun rfl hcode
    (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, hx1]) ?_
  refine ls_movReg 615 .x5 .x2 (BitVec.ofNat 64 vocabCount) hrun rfl hcode
    (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, hx2]) ?_
  refine ls_ldr64 616 .x6 (.gpr 19#5) 0x80#64 (cfgPtr + 0x80#64) (BitVec.ofNat 64 topK) hrun rfl hcode
    (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, hx19]) hcrTopK hrdTopK ?_
  refine ls_subImm 617 .x7 .x6 1#12 false (BitVec.ofNat 64 (topK - 1)) hrun rfl hcode
    (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_self_reg, Bool.false_eq_true, ↓reduceIte]
        rw [show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl, bv64_sub_ofNat htkPos (by omega)]) ?_
  refine ls_ldr64 618 .x8 (.gpr 19#5) 0x50#64 (cfgPtr + 0x50#64) bufAddr hrun rfl hcode
    (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, hx19]) hcrBufPtr hrdBufPtr ?_
  refine ls_addRegLsl 619 .x7 .x8 .x7 3 (bufAddr + BitVec.ofNat 64 (8 * (topK - 1))) hrun rfl hcode
    (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg]
        rw [show (3 % 64 : Nat) = 3 from rfl, bv64_shl3_ofNat (by omega)]) ?_
  refine ls_movz 620 .x12 0x7fff#16 0 0x7fff#64 hrun rfl hcode ?_
  refine ls_movz 621 .x13 0x7c00#16 0 0x7c00#64 hrun rfl hcode ?_
  refine ls_movz 622 .x14 0x8000#16 0 0x8000#64 hrun rfl hcode ?_
  refine ls_movz 623 .x15 0xffff#16 0 0xffff#64 hrun rfl hcode ?_
  refine topk_loop_spec vocabCount (retPc := retPc) htkPos haccLen hsorted hvalid h8k htokLt hdisj
    hrun rfl hcode
    (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg])
    (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg])
    (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg])
    (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg])
    (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg])
    (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg])
    (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg])
    (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg])
    (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, readReg64_writeReg64_self_reg])
    (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_self_reg])
    (by simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_diff_reg, hlr])
    hcrLm hcrBuf hcwBuf hbuf ?_
  intro s' hrun' hpc' hf' hout' hos' hdev' hreg' hmatch'
  refine hcont s' hrun' hpc' hf' hout' hos' hdev' (fun r hr => by
    rw [hreg' r hr]; simp (discharger := decide) only [setPC_readReg64, readReg64_writeReg64_lo (hlo := hr)]) hmatch'

end Vane.Proofs.Elf.LlmTopKLoop
