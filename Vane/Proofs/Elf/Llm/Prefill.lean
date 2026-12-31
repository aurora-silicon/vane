module


import all Vane.Proofs.Elf.Llm.StepRules
public import Vane.Proofs.Elf.Llm.Inv
import Vane.Proofs.Elf.Llm.Prefill.Helpers
import Vane.Proofs.Elf.Llm.Prefill.Chunk
import Vane.Proofs.Elf.Llm.Prefill.Fallback
import Vane.Proofs.Elf.Llm.Prefill.Fast
import all Vane.Proofs.Elf.Llm.TopK.Props
import Vane.Proofs.Elf.Server.Inv
import Vane.Proofs.Elf.Llm.Decode.CoreHelpers
import Vane.Proofs.Elf.Llm.SurfaceBridge.Base

public section

/-!
# Prefill Body Specification (`Vane.Proofs.Elf.LlmPrefill`)

The full `handle_prefill` body specification:
`llm_handle_prefill_body_spec`.
-/

namespace Vane.Proofs.Elf.LlmPrefill

open AsmCore
open AsmCore.Process
open Arm64
open Vane.Hwx
open Vane.Verify
open Vane.Sections
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Padding
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmTopKProps
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmInv
open Vane.Proofs.Elf.LlmExecBridge
open Vane.Proofs.Elf.LlmSurfaceBridge
open Vane.Proofs.Elf.LlmDecodeCore

private theorem prefill_zext_u32 (x : UInt32) : x.toBitVec.zeroExtend 64 = BitVec.ofNat 64 x.toNat := by
  apply BitVec.eq_of_toNat_eq
  have hxLt : x.toNat < 2 ^ 32 := x.toBitVec.isLt
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 64)]

/-- Validation phase 1 (`pcAt 156..176`): check `kvSlot < maxSlots`, `count > 0`, `pos == slot.pos`, `pos + count ≤ ctxLen`. -/
private theorem prefill_validate_bounds_156 {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {kvSlot pos : UInt32} {tokens : List UInt32}
    (hLenLe : tokens.length ≤ spec.maxPrefillTokens)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hpc : s.cpu.pc = pcAt 156)
    (hReqSlot : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) = kvSlot.toBitVec)
    (hReqPos : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) = pos.toBitVec)
    (hReqCnt : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 24)) = BitVec.ofNat 32 tokens.length)
    (hBadSlotCont : ∀ sB,
      kvSlot.toNat ≥ spec.maxSlots →
      sB.cpu.status = .Running → sB.cpu.pc = pcAt 489 →
      sB.cpu.mem = s.cpu.mem → sB.cpu.os = s.cpu.os → sB.dev = s.dev →
      (∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
        sB.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done sB tr)
    (hBadPosCont : ∀ (hSlotLt : kvSlot.toNat < spec.maxSlots) (sB : VaneState),
      let origSlot := σ.slots[kvSlot.toNat]'(hinv.slotsSize.symm ▸ hSlotLt)
      (tokens.isEmpty || pos.toNat != origSlot.pos || decide (pos.toNat + tokens.length > spec.ctxLen) ||
        tokens.any (fun t => decide (t.toNat ≥ spec.vocabSize))) = true →
      sB.cpu.status = .Running → sB.cpu.pc = pcAt 491 →
      sB.cpu.mem = s.cpu.mem → sB.cpu.os = s.cpu.os → sB.dev = s.dev →
      (∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
        sB.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done sB tr)
    (hOkCont : ∀ (hSlotLt : kvSlot.toNat < spec.maxSlots) (sV : VaneState),
      tokens.length ≠ 0 → pos.toNat = (σ.slots[kvSlot.toNat]'(hinv.slotsSize.symm ▸ hSlotLt)).pos →
      pos.toNat + tokens.length ≤ spec.ctxLen →
      sV.cpu.status = .Running → sV.cpu.pc = pcAt 176 →
      sV.cpu.mem = s.cpu.mem → sV.cpu.os = s.cpu.os → sV.dev = s.dev →
      sV.cpu.readReg64 .x9 = llmBssAddr P.L P.L.bundle.bss.reqBufOff →
      sV.cpu.readReg64 .x10 = BitVec.ofNat 64 kvSlot.toNat →
      sV.cpu.readReg64 .x12 = BitVec.ofNat 64 tokens.length →
      sV.cpu.readReg64 .x13 = llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28) →
      sV.cpu.readReg64 .x14 = BitVec.ofNat 64 tokens.length →
      sV.cpu.readReg64 .x15 = BitVec.ofNat 64 spec.vocabSize →
      (∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → sV.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done sV tr) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hrun := hinv.running; have hmem := hinv.memOk; have hcode := hmem.codeLoaded
  have hReqGe := P.L.bssBounds.reqBuf_ge_prefill
  have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hMaxSlotsLt := specValid_maxSlotsLt P.specValid
  have hCtxLt := specValid_ctxLt P.specValid
  have hPP : POS_POISONED.toNat = 2 ^ 32 - 1 := rfl
  have hMaxPreLe := specValid_maxPrefillLe P.specValid
  have hTIV : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl
  have hCntZE : (BitVec.ofNat 32 tokens.length).zeroExtend 64 = BitVec.ofNat 64 tokens.length := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : tokens.length < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : tokens.length < 2 ^ 64)]
  have hCfg6 := llmCfg_bss_at hmem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg15 := llmCfg_at hmem 15 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  refine ls_ldr64 156 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
    (llmBssAddr P.L P.L.bundle.bss.reqBufOff) hrun hpc hcode (by rw [hinv.x19_eq]) hCfg6.1 hCfg6.2.1 ?_
  refine ls_ldr32 157 .x10 .x9 0x10#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) kvSlot.toBitVec
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, llmBssAddr_add])
    (llmBss_canRead hmem (by omega)) hReqSlot ?_
  refine ls_ldr64 158 .x11 (.gpr 19#5) 0x78#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x78#64)
    (BitVec.ofNat 64 spec.maxSlots) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, hinv.x19_eq]) hCfg15.1 hCfg15.2.1 ?_
  refine ls_cmpReg 159 .x10 .x11 (by simp [hrun]) rfl hcode ?_
  by_cases hSlotBad : kvSlot.toNat ≥ spec.maxSlots
  · have hCondT : ConditionHolds .CS
        (AddWithCarry64 (BitVec.ofNat 64 kvSlot.toNat) (~~~(BitVec.ofNat 64 spec.maxSlots)) true).2 = true := by
      have hKvLt64 : kvSlot.toNat < 2 ^ 64 := Nat.lt_trans kvSlot.toBitVec.isLt (by decide)
      rw [condHolds_hs_after_cmp64, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hKvLt64, Nat.mod_eq_of_lt (by omega), decide_eq_true_eq]; exact hSlotBad
    refine ls_bCond_true 160 489 .CS 0x524#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
            show (10#5 == 31#5) = false by decide, show (10#5 == 11#5) = false by decide,
            show (11#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, prefill_zext_u32]
          exact hCondT) ?_
    exact hBadSlotCont _ hSlotBad (by simp [hrun]) rfl rfl rfl rfl (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr])
  · have hSlotLt : kvSlot.toNat < spec.maxSlots := by omega
    let slotIdx := kvSlot.toNat
    let origSlot := σ.slots[slotIdx]'(hinv.slotsSize.symm ▸ hSlotLt)
    have hCondF : ConditionHolds .CS
        (AddWithCarry64 (BitVec.ofNat 64 slotIdx) (~~~(BitVec.ofNat 64 spec.maxSlots)) true).2 = false := by
      rw [condHolds_hs_after_cmp64, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), decide_eq_false_iff_not]; omega
    refine ls_bCond_false 160 .CS 0x524#64 (by simp [hrun]) rfl hcode
      (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
            show (10#5 == 31#5) = false by decide, show (10#5 == 11#5) = false by decide,
            show (11#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, prefill_zext_u32]
          exact hCondF) ?_
    refine ls_ldr32 161 .x11 .x9 0x14#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) pos.toBitVec
      (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, llmBssAddr_add])
      (llmBss_canRead hmem (by omega)) hReqPos ?_
    refine ls_ldr32 162 .x12 .x9 0x18#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 24)) (BitVec.ofNat 32 tokens.length)
      (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, llmBssAddr_add])
      (llmBss_canRead hmem (by omega)) hReqCnt ?_
    by_cases hEmpty : tokens.length = 0
    · refine ls_cbz_true 163 491 .x12 0x520#64 (by simp [hrun]) rfl hcode
        (by simp [readReg64_writeReg64_gpr, hEmpty]) ?_
      exact hBadPosCont hSlotLt _ (by cases tokens with | nil => rfl | cons _ _ => simp at hEmpty)
        (by simp [hrun]) rfl rfl rfl rfl (fun r hr => by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr])
    · have hCntNe0 : BitVec.ofNat 64 tokens.length ≠ 0#64 := by
        intro h; apply hEmpty; have h1 := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
      refine ls_cbz_false 163 .x12 0x520#64 (by simp [hrun]) rfl hcode
        (by simp [readReg64_writeReg64_gpr, hCntZE, hCntNe0]) ?_
      have hCfg9 := llmCfg_bss_at hmem 9 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
      have hSlotMatch := hinv.slotsMatch slotIdx hSlotLt
      have hSlotShl3 : (BitVec.ofNat 64 slotIdx) <<< 3 = BitVec.ofNat 64 (8 * slotIdx) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.shiftLeft_eq,
            show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm]
        exact (Nat.mod_eq_of_lt (by omega)).symm
      refine ls_ldr64 164 .x13 (.gpr 19#5) 0x48#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x48#64)
        (llmBssAddr P.L P.L.bundle.bss.slotPosOff) (by simp [hrun]) rfl hcode
        (by simp [readReg64_writeReg64_gpr, hinv.x19_eq]) hCfg9.1 hCfg9.2.1 ?_
      refine ls_addRegLsl 165 .x13 .x13 .x10 3 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx))
        (by simp [hrun]) rfl hcode
        (by simp [readReg64_writeReg64_gpr, prefill_zext_u32, show BitVec.ofNat 64 kvSlot.toNat = BitVec.ofNat 64 slotIdx from rfl, hSlotShl3, llmBssAddr_add]) ?_
      refine ls_ldr64 166 .x14 .x13 0#64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx))
        (BitVec.ofNat 64 origSlot.pos) (by simp [hrun]) rfl hcode
        (by simp [readReg64_writeReg64_gpr]) (llmBss_canRead hmem (by omega)) hSlotMatch.posEq ?_
      refine ls_cmpReg 167 .x11 .x14 (by simp [hrun]) rfl hcode ?_
      by_cases hPosNe : pos.toNat ≠ origSlot.pos
      · have hOrigPosLe : origSlot.pos ≤ spec.ctxLen := hSlotMatch.posLe
        have hPosLt64 : pos.toNat < 2 ^ 64 := Nat.lt_trans pos.toBitVec.isLt (by decide)
        have hBvNe : BitVec.ofNat 64 pos.toNat ≠ BitVec.ofNat 64 origSlot.pos := by
          intro h; have := congrArg BitVec.toNat h
          rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hPosLt64, Nat.mod_eq_of_lt (by omega)] at this
          exact hPosNe this
        refine ls_bCond_true 168 491 .NE 0x50c#64 (by simp [hrun]) rfl hcode
          (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
                show (11#5 == 31#5) = false by decide, show (11#5 == 14#5) = false by decide,
                show (11#5 == 13#5) = false by decide, show (11#5 == 12#5) = false by decide,
                show (14#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, prefill_zext_u32]
              rw [(condHolds_after_cmp64 _ _).2.1]; simp [bne, beq_false_of_ne hBvNe]) ?_
        exact hBadPosCont hSlotLt _ (by simp only [Bool.or_eq_true, bne_iff_ne]; left; left; right; exact hPosNe) (by simp [hrun]) rfl rfl rfl rfl (fun r hr => by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr])
      · have hPosEq : pos.toNat = origSlot.pos := by omega
        have hPosLeCtx : pos.toNat ≤ spec.ctxLen := by rw [hPosEq]; exact hSlotMatch.posLe
        refine ls_bCond_false 168 .NE 0x50c#64 (by simp [hrun]) rfl hcode
          (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
                show (11#5 == 31#5) = false by decide, show (11#5 == 14#5) = false by decide,
                show (11#5 == 13#5) = false by decide, show (11#5 == 12#5) = false by decide,
                show (14#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, prefill_zext_u32, hPosEq]
              rw [(condHolds_after_cmp64 _ _).2.1]; simp) ?_
        have hCfg18 := llmCfg_at hmem 18 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
        refine ls_addRegLsl 169 .x14 .x11 .x12 0 (BitVec.ofNat 64 (pos.toNat + tokens.length))
          (by simp [hrun]) rfl hcode
          (by have hZPos : pos.toBitVec.zeroExtend 64 = BitVec.ofNat 64 pos.toNat := prefill_zext_u32 pos
              simp only [setPC_readReg64, setPState_readReg64, readReg64_writeReg64_gpr,
                show (11#5 == 31#5) = false by decide, show (12#5 == 31#5) = false by decide,
                show (11#5 == 14#5) = false by decide, show (11#5 == 13#5) = false by decide,
                show (11#5 == 12#5) = false by decide, show (12#5 == 14#5) = false by decide,
                show (12#5 == 13#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
                hZPos, hCntZE, show (0 : Nat) % 64 = 0 from rfl, BitVec.shiftLeft_zero, bv64_add_ofNat_pack]) ?_
        refine ls_ldr64 170 .x15 (.gpr 19#5) 0x90#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x90#64)
          (BitVec.ofNat 64 spec.ctxLen) (by simp [hrun]) rfl hcode
          (by simp [readReg64_writeReg64_gpr, hinv.x19_eq]) hCfg18.1 hCfg18.2.1 ?_
        refine ls_cmpReg 171 .x14 .x15 (by simp [hrun]) rfl hcode ?_
        by_cases hOver : pos.toNat + tokens.length > spec.ctxLen
        · have hCondT : ConditionHolds .HI
              (AddWithCarry64 (BitVec.ofNat 64 (pos.toNat + tokens.length)) (~~~(BitVec.ofNat 64 spec.ctxLen)) true).2 = true := by
            rw [condHolds_hi_after_cmp64, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), decide_eq_true_eq]; exact hOver
          refine ls_bCond_true 172 491 .HI 0x4fc#64 (by simp [hrun]) rfl hcode
            (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
                  show (14#5 == 31#5) = false by decide, show (14#5 == 15#5) = false by decide,
                  show (15#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                exact hCondT) ?_
          exact hBadPosCont hSlotLt _ (by simp [hOver]) (by simp [hrun]) rfl rfl rfl rfl (fun r hr => by
            rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr])
        · have hPosFit : pos.toNat + tokens.length ≤ spec.ctxLen := by omega
          have hCondF : ConditionHolds .HI
              (AddWithCarry64 (BitVec.ofNat 64 (pos.toNat + tokens.length)) (~~~(BitVec.ofNat 64 spec.ctxLen)) true).2 = false := by
            rw [condHolds_hi_after_cmp64, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), decide_eq_false_iff_not]; omega
          refine ls_bCond_false 172 .HI 0x4fc#64 (by simp [hrun]) rfl hcode
            (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
                  show (14#5 == 31#5) = false by decide, show (14#5 == 15#5) = false by decide,
                  show (15#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
                exact hCondF) ?_
          have hCfg20 := llmCfg_at hmem 20 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
          refine ls_addImm 173 .x13 .x9 0x1c#12 false (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28))
            (by simp [hrun]) rfl hcode
            (by simp [readReg64_writeReg64_gpr, show BitVec.zeroExtend 64 0x1c#12 = BitVec.ofNat 64 28 from rfl, llmBssAddr_add]) ?_
          refine ls_movReg 174 .x14 .x12 (BitVec.ofNat 64 tokens.length) (by simp [hrun]) rfl hcode
            (by simp [readReg64_writeReg64_gpr, hCntZE]) ?_
          refine ls_ldr64 175 .x15 (.gpr 19#5) 0xa0#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0xa0#64)
            (BitVec.ofNat 64 spec.vocabSize) (by simp [hrun]) rfl hcode
            (by simp [readReg64_writeReg64_gpr, hinv.x19_eq]) hCfg20.1 hCfg20.2.1 ?_
          apply srv_with_state; intro sV hsV
          refine hOkCont hSlotLt sV hEmpty hPosEq hPosFit
            (by rw [hsV]; simp [hrun]) (by rw [hsV]; rfl) (by rw [hsV]; rfl) (by rw [hsV]; rfl) (by rw [hsV])
            (by rw [hsV]; simp [readReg64_writeReg64_gpr])
            (by rw [hsV]; simp [readReg64_writeReg64_gpr, prefill_zext_u32])
            (by rw [hsV]; simp [readReg64_writeReg64_gpr, hCntZE])
            (by rw [hsV]; simp [readReg64_writeReg64_gpr])
            (by rw [hsV]; simp [readReg64_writeReg64_gpr])
            (by rw [hsV]; simp [readReg64_writeReg64_gpr]) ?_
          intro r hr1 hr2
          have hne := reg_ne_of_range hr1 hr2
          rw [hsV]
          simp [readReg64_writeReg64_gpr,
            beq_false_of_ne (hne 31 (Or.inr (by omega)) (by omega)),
            beq_false_of_ne (hne 15 (Or.inl (by omega)) (by omega)),
            beq_false_of_ne (hne 14 (Or.inl (by omega)) (by omega)),
            beq_false_of_ne (hne 13 (Or.inl (by omega)) (by omega)),
            beq_false_of_ne (hne 12 (Or.inl (by omega)) (by omega)),
            beq_false_of_ne (hne 11 (Or.inl (by omega)) (by omega)),
            beq_false_of_ne (hne 10 (Or.inl (by omega)) (by omega)),
            beq_false_of_ne (hne 9 (Or.inl (by omega)) (by omega))]

/-- Shared decode-fallback entry (`pcAt 233..246`): init `x24 = 0`, `x25 = count`, run `prefill_fallback_loop_run`. -/
private theorem prefill_fallback_entry_233 {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s sFB : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {slotIdx : Nat} {pos : UInt32} {tokens : List UInt32}
    (hSlotLt : slotIdx < spec.maxSlots)
    (hLenLe : tokens.length ≤ spec.maxPrefillTokens)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hPosEq : pos.toNat = (σ.slots[slotIdx]'(hinv.slotsSize.symm ▸ hSlotLt)).pos)
    (hPosFit : pos.toNat + tokens.length ≤ spec.ctxLen)
    (hToksValid : ∀ i (hi : i < tokens.length), (tokens[i]'hi).toNat < spec.vocabSize)
    (hNoFast : (!spec.prefillChunks.isEmpty && decide (tokens.length == spec.prefillLen)) = false)
    (hReqPos : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) = pos.toBitVec)
    (hReqToks : ∀ i (hi : i < tokens.length),
      s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28 + 4 * i)) = (tokens[i]'hi).toBitVec)
    (hFBr : sFB.cpu.status = .Running) (hFBpc : sFB.cpu.pc = pcAt 233)
    (hFBmem : sFB.cpu.mem = s.cpu.mem) (hFBos : sFB.cpu.os = s.cpu.os) (hFBdev : sFB.dev = s.dev)
    (hFBx12 : sFB.cpu.readReg64 .x12 = BitVec.ofNat 64 tokens.length)
    (hFBx26 : sFB.cpu.readReg64 (.gpr 26#5) = llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride))
    (hFBregs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      sFB.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hFrom247 : ∀ (expectedExecs : Nat) (sN : VaneState) (trN : List VaneEffect),
      let origSlot := σ.slots[slotIdx]'(hinv.slotsSize.symm ▸ hSlotLt)
      runPrefillSlot spec srv.execCounts origSlot pos.toNat tokens =
        some ({ initLlmKvSlotState spec with lastTopK := origSlot.lastTopK }, POS_POISONED, expectedExecs) →
      sN.cpu.status = .Running → sN.cpu.pc = pcAt 247 →
      MemFramePreserved s.cpu.mem sN.cpu.mem →
      (∀ a,
        (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
        (∀ off < P.L.bundle.bss.kvSlotStride,
          a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off)) →
        sN.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      sN.cpu.os = s.cpu.os → sN.dev = s.dev →
      accelExecCount trN = accelExecCount tr + expectedExecs →
      aneOpenCount trN = aneOpenCount tr →
      aneLoadCount trN = aneLoadCount tr →
      aneCloseCount trN = aneCloseCount tr →
      (∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
        sN.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done sN trN)
    (hFrom256 : ∀ (kFin vFin : Array (Machine.Surface UInt16)) (expectedExecs : Nat)
      (sK : VaneState) (trK : List VaneEffect),
      let origSlot := σ.slots[slotIdx]'(hinv.slotsSize.symm ▸ hSlotLt)
      let slot' : LlmKvSlotState := { pos := pos.toNat + tokens.length, kCache := kFin, vCache := vFin, lastTopK := origSlot.lastTopK }
      runPrefillSlot spec srv.execCounts origSlot pos.toNat tokens =
        some (slot', (pos.toNat + tokens.length).toUInt32, expectedExecs) →
      sK.cpu.status = .Running → sK.cpu.pc = pcAt 256 →
      MemFramePreserved s.cpu.mem sK.cpu.mem →
      (hkSzF : kFin.size = spec.numLayers) → (hvSzF : vFin.size = spec.numLayers) →
      (∀ l (hl : l < spec.numLayers),
        SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (kFin[l]'(hkSzF.symm ▸ hl)) ∧
        SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (vFin[l]'(hvSzF.symm ▸ hl)) ∧
        SurfaceClean (kFin[l]'(hkSzF.symm ▸ hl)) ∧ SurfaceClean (vFin[l]'(hvSzF.symm ▸ hl)) ∧
        sK.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
          (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
          surfaceToBytes (kFin[l]'(hkSzF.symm ▸ hl)) ∧
        sK.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
          (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
          surfaceToBytes (vFin[l]'(hvSzF.symm ▸ hl))) →
      (∀ a,
        (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
        (∀ off < P.L.bundle.bss.kvSlotStride,
          a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off)) →
        sK.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      sK.cpu.os = s.cpu.os → sK.dev = s.dev →
      accelExecCount trK = accelExecCount tr + expectedExecs →
      aneOpenCount trK = aneOpenCount tr →
      aneLoadCount trK = aneLoadCount tr →
      aneCloseCount trK = aneCloseCount tr →
      (∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
        sK.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done sK trK) :
    VaneServerStepReachesTrace .h17 done sFB tr := by
  have hmem := hinv.memOk; have hcode := hmem.codeLoaded; have hwt := hinv.wtMapped
  let origSlot := σ.slots[slotIdx]'(hinv.slotsSize.symm ▸ hSlotLt)
  have hSlotMatch := hinv.slotsMatch slotIdx hSlotLt
  refine ls_movz 233 (.gpr 24#5) 0#16 0 0#64 hFBr hFBpc (hFBmem ▸ hcode) ?_
  refine ls_movReg 234 (.gpr 25#5) .x12 (BitVec.ofNat 64 tokens.length) (by simp [hFBr]) rfl (hFBmem ▸ hcode)
    (by simp [readReg64_writeReg64_gpr, hFBx12]) ?_
  apply srv_with_state; intro sL hsL
  have hL_mem : sL.cpu.mem = s.cpu.mem := by rw [hsL]; exact hFBmem
  have hL_os : sL.cpu.os = s.cpu.os := by rw [hsL]; exact hFBos
  have hL_dev : sL.dev = s.dev := by rw [hsL]; exact hFBdev
  have hL_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      sL.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr => by
    rw [hsL]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp [readReg64_writeReg64_gpr]; exact hFBregs _ (by simp)
  refine prefill_fallback_loop_run (P := P) (ctx := ctx) (wBase := wBase)
    (slotIdx := slotIdx) (p0 := pos.toNat) (count := tokens.length)
    (tokens := tokens) (origLastTopK := origSlot.lastTopK)
    hSlotLt rfl hLenLe hPosFit hToksValid tokens.length (idx := 0) (slot := origSlot)
    (s := sL) (tr := tr) (execsAcc := 0) (Nat.zero_le _) (Nat.sub_zero _)
    (by dsimp only [origSlot]; omega) rfl hSlotMatch.kSize hSlotMatch.vSize hSlotMatch.kDims hSlotMatch.vDims
    (fun l hl => hSlotMatch.clean.2.2.1 l (hSlotMatch.kSize.symm ▸ hl))
    (fun l hl => hSlotMatch.clean.2.2.2 l (hSlotMatch.vSize.symm ▸ hl))
    (fun l hl => by rw [hL_mem]; exact hSlotMatch.kMem l hl)
    (fun l hl => by rw [hL_mem]; exact hSlotMatch.vMem l hl)
    (by rw [hsL]; simp [hFBr]) (by rw [hsL]; rfl) (hL_mem ▸ hmem) (hL_mem ▸ hwt)
    (by rw [hL_os]; exact hinv.aneOpen) (fun j hj => by rw [hL_mem]; exact hinv.slotFdsMem j hj)
    (by rw [hL_dev]; exact hinv.aneSlots)
    (by rw [hL_mem, hReqPos]; apply BitVec.eq_of_toNat_eq; simp)
    (fun i hi => by rw [hL_mem]; exact hReqToks i hi)
    (by rw [hL_regs 19#5 (Or.inl rfl), hinv.x19_eq])
    (by rw [hL_regs 20#5 (Or.inr (Or.inl rfl)), hinv.x20_eq])
    (by rw [hL_regs 22#5 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hinv.x22_eq])
    (by rw [hL_regs 23#5 (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))), hinv.x23_eq])
    (by rw [hsL]; simp [readReg64_writeReg64_gpr])
    (by rw [hsL]; simp [readReg64_writeReg64_gpr])
    (by rw [hsL]; simp [readReg64_writeReg64_gpr, hFBx26]) ?_
  intro slotFin newPos execsFin s' tr' hRunFB hrun' hf' hUnch' hos' hdev' hOp' hLd' hCl' hEx' hreg' hOut'
  have hRunSlotEq : runPrefillSlot spec srv.execCounts origSlot pos.toNat tokens =
      some (slotFin, newPos, execsFin) := by
    unfold runPrefillSlot
    have hCondF' : (!spec.prefillChunks.isEmpty && (tokens.length == spec.prefillLen)) = false := by
      simpa using hNoFast
    simp only [hCondF', Bool.false_eq_true, ↓reduceIte]
    simpa using hRunFB
  by_cases hPois : newPos = POS_POISONED
  · simp only [hPois, ↓reduceIte] at hOut'
    rcases hOut' with ⟨hpc', hSlotFinEq⟩
    rw [hPois, hSlotFinEq] at hRunSlotEq
    exact hFrom247 execsFin s' tr' hRunSlotEq hrun' hpc' (hL_mem ▸ hf')
      (fun a haLA haScr haKv => (hUnch' a haLA haScr haKv).trans (by rw [hL_mem]))
      (hos'.trans hL_os) (hdev'.trans hL_dev) (by omega) hOp' hLd' hCl'
      (fun r hr => (hreg' r hr).trans (hL_regs r hr))
  · simp only [hPois, ↓reduceIte] at hOut'
    rcases hOut' with ⟨hpc', hNewPosEq, hPosFin, hLastFin, hkSzF, hvSzF, hKvF⟩
    have hSlotEq : slotFin = { pos := pos.toNat + tokens.length, kCache := slotFin.kCache, vCache := slotFin.vCache, lastTopK := origSlot.lastTopK } := by
      cases slotFin; simp only at hPosFin hLastFin; subst hPosFin hLastFin; rfl
    rw [hNewPosEq, hSlotEq] at hRunSlotEq
    exact hFrom256 slotFin.kCache slotFin.vCache execsFin s' tr' hRunSlotEq hrun' hpc'
      (hL_mem ▸ hf') hkSzF hvSzF hKvF
      (fun a haLA haScr haKv => (hUnch' a haLA haScr haKv).trans (by rw [hL_mem]))
      (hos'.trans hL_os) (hdev'.trans hL_dev) (by omega) hOp' hLd' hCl'
      (fun r hr => (hreg' r hr).trans (hL_regs r hr))

/-- Dispatch phase (`pcAt 183..192`): compute `x26 = kvSlotAddr`, branch to fast path (`192`) or fallback (`233`). -/
private theorem prefill_dispatch_183 {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s sA : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {slotIdx : Nat} {pos : UInt32} {tokens : List UInt32}
    (hSlotLt : slotIdx < spec.maxSlots)
    (hLenLe : tokens.length ≤ spec.maxPrefillTokens)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hPosEq : pos.toNat = (σ.slots[slotIdx]'(hinv.slotsSize.symm ▸ hSlotLt)).pos)
    (hPosFit : pos.toNat + tokens.length ≤ spec.ctxLen)
    (hToksValid : ∀ i (hi : i < tokens.length), (tokens[i]'hi).toNat < spec.vocabSize)
    (hReqPos : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) = pos.toBitVec)
    (hReqCnt : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 24)) = BitVec.ofNat 32 tokens.length)
    (hReqToks : ∀ i (hi : i < tokens.length),
      s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28 + 4 * i)) = (tokens[i]'hi).toBitVec)
    (hAr : sA.cpu.status = .Running) (hApc : sA.cpu.pc = pcAt 183)
    (hA_mem : sA.cpu.mem = s.cpu.mem) (hA_os : sA.cpu.os = s.cpu.os) (hA_dev : sA.dev = s.dev)
    (hA_x9 : sA.cpu.readReg64 .x9 = llmBssAddr P.L P.L.bundle.bss.reqBufOff)
    (hA_x10 : sA.cpu.readReg64 .x10 = BitVec.ofNat 64 slotIdx)
    (hA_x12 : sA.cpu.readReg64 .x12 = BitVec.ofNat 64 tokens.length)
    (hA_hi : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → sA.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hFrom247 : ∀ (expectedExecs : Nat) (sN : VaneState) (trN : List VaneEffect),
      let origSlot := σ.slots[slotIdx]'(hinv.slotsSize.symm ▸ hSlotLt)
      runPrefillSlot spec srv.execCounts origSlot pos.toNat tokens =
        some ({ initLlmKvSlotState spec with lastTopK := origSlot.lastTopK }, POS_POISONED, expectedExecs) →
      sN.cpu.status = .Running → sN.cpu.pc = pcAt 247 →
      MemFramePreserved s.cpu.mem sN.cpu.mem →
      (∀ a,
        (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
        (∀ off < P.L.bundle.bss.kvSlotStride,
          a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off)) →
        sN.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      sN.cpu.os = s.cpu.os → sN.dev = s.dev →
      accelExecCount trN = accelExecCount tr + expectedExecs →
      aneOpenCount trN = aneOpenCount tr →
      aneLoadCount trN = aneLoadCount tr →
      aneCloseCount trN = aneCloseCount tr →
      (∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
        sN.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done sN trN)
    (hFrom256 : ∀ (kFin vFin : Array (Machine.Surface UInt16)) (expectedExecs : Nat)
      (sK : VaneState) (trK : List VaneEffect),
      let origSlot := σ.slots[slotIdx]'(hinv.slotsSize.symm ▸ hSlotLt)
      let slot' : LlmKvSlotState := { pos := pos.toNat + tokens.length, kCache := kFin, vCache := vFin, lastTopK := origSlot.lastTopK }
      runPrefillSlot spec srv.execCounts origSlot pos.toNat tokens =
        some (slot', (pos.toNat + tokens.length).toUInt32, expectedExecs) →
      sK.cpu.status = .Running → sK.cpu.pc = pcAt 256 →
      MemFramePreserved s.cpu.mem sK.cpu.mem →
      (hkSzF : kFin.size = spec.numLayers) → (hvSzF : vFin.size = spec.numLayers) →
      (∀ l (hl : l < spec.numLayers),
        SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (kFin[l]'(hkSzF.symm ▸ hl)) ∧
        SurfaceHasDims { c := spec.numKVHeads, h := spec.ctxLen - 1, w := spec.headDim } (vFin[l]'(hvSzF.symm ▸ hl)) ∧
        SurfaceClean (kFin[l]'(hkSzF.symm ▸ hl)) ∧ SurfaceClean (vFin[l]'(hvSzF.symm ▸ hl)) ∧
        sK.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
          (2 * l) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
          surfaceToBytes (kFin[l]'(hkSzF.symm ▸ hl)) ∧
        sK.cpu.mem.readBytes (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride +
          (2 * l + 1) * P.L.bundle.bss.kvPersistBytes)) P.L.bundle.bss.kvPersistBytes =
          surfaceToBytes (vFin[l]'(hvSzF.symm ▸ hl))) →
      (∀ a,
        (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
        (∀ off, P.L.bundle.bss.xBufAOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
        (∀ off < P.L.bundle.bss.kvSlotStride,
          a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off)) →
        sK.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      sK.cpu.os = s.cpu.os → sK.dev = s.dev →
      accelExecCount trK = accelExecCount tr + expectedExecs →
      aneOpenCount trK = aneOpenCount tr →
      aneLoadCount trK = aneLoadCount tr →
      aneCloseCount trK = aneCloseCount tr →
      (∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
        sK.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done sK trK) :
    VaneServerStepReachesTrace .h17 done sA tr := by
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hCtxLt := specValid_ctxLt P.specValid
  have hPP : POS_POISONED.toNat = 2 ^ 32 - 1 := rfl
  have hSlotFit := llmBss_kvSlot_fit P.L hSlotLt
  have hmem := hinv.memOk
  have hCfg38 := llmCfg_at (hA_mem ▸ hmem) 38 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg37 := llmCfg_bss_at (hA_mem ▸ hmem) 37 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg46 := llmCfg_at (hA_mem ▸ hmem) 46 (by decide) (by rw [P.L.cfg_fields_eq, P.preChunksLen]; rfl)
  have hAcode := (hA_mem ▸ hmem).codeLoaded
  refine ls_ldr64 183 .x0 (.gpr 19#5) 0x130#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x130#64)
    (BitVec.ofNat 64 P.L.bundle.bss.kvSlotStride) hAr hApc hAcode
    (by rw [hA_hi 19#5 (by decide) (by decide), hinv.x19_eq]) hCfg38.1 hCfg38.2.1 ?_
  refine ls_mul 184 (.gpr 26#5) .x10 .x0 (BitVec.ofNat 64 (slotIdx * P.L.bundle.bss.kvSlotStride))
    (by simp [hAr]) rfl hAcode
    (by simp [readReg64_writeReg64_gpr, hA_x10, bv64_mul_nat (a := slotIdx) (b := P.L.bundle.bss.kvSlotStride) (by omega)]) ?_
  refine ls_ldr64 185 .x0 (.gpr 19#5) 0x128#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x128#64)
    (llmBssAddr P.L P.L.bundle.bss.kvBaseOff) (by simp [hAr]) rfl hAcode
    (by simp [readReg64_writeReg64_gpr, hA_hi 19#5 (by decide) (by decide), hinv.x19_eq]) hCfg37.1 hCfg37.2.1 ?_
  refine ls_addRegLsl 186 (.gpr 26#5) (.gpr 26#5) .x0 0
    (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride))
    (by simp [hAr]) rfl hAcode
    (by simp only [setPC_readReg64, readReg64_writeReg64_gpr,
          show (26#5 == 31#5) = false by decide, show (26#5 == 0#5) = false by decide,
          show (0#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte,
          show (0 : Nat) % 64 = 0 from rfl, BitVec.shiftLeft_zero, llmBssAddr, bv64_add_ofNat_pack]
        exact congrArg (BitVec.ofNat 64) (by omega)) ?_
  refine ls_ldr64 187 .x0 (.gpr 19#5) 0x170#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x170#64)
    (BitVec.ofNat 64 spec.prefillChunks.size) (by simp [hAr]) rfl hAcode
    (by simp [readReg64_writeReg64_gpr, hA_hi 19#5 (by decide) (by decide), hinv.x19_eq]) hCfg46.1 hCfg46.2.1 ?_
  by_cases hPreEmp : spec.prefillChunks.isEmpty = true
  · have hPreSz0 : spec.prefillChunks.size = 0 := by
      have := Array.isEmpty_iff.mp hPreEmp; rw [this]; rfl
    refine ls_cbz_true 188 233 .x0 0xb4#64 (by simp [hAr]) rfl hAcode
      (by simp [readReg64_writeReg64_gpr, hPreSz0]) ?_
    exact prefill_fallback_entry_233 hSlotLt hLenLe hinv hPosEq hPosFit hToksValid (by simp [hPreEmp]) hReqPos hReqToks
      (by simp [hAr]) rfl hA_mem hA_os hA_dev
      (by simp [readReg64_writeReg64_gpr, hA_x12])
      (by simp [readReg64_writeReg64_gpr])
      (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> · simp [readReg64_writeReg64_gpr]; exact hA_hi _ (by decide) (by decide))
      hFrom247 hFrom256
  · have hHasPre : (!spec.prefillChunks.isEmpty) = true := by
      cases hb : spec.prefillChunks.isEmpty <;> simp_all
    have hPreSzPos : 0 < spec.prefillChunks.size := by
      cases hz : spec.prefillChunks.size with
      | zero => have he := Array.eq_empty_of_size_eq_zero hz; rw [he] at hHasPre; simp at hHasPre
      | succ _ => exact Nat.succ_pos _
    have hPreSzLt : spec.prefillChunks.size < 2 ^ 32 := by
      have hL := P.preChunksLen
      have hAt := (P.L.preChunkTable_at (spec.prefillChunks.size - 1) (by omega)).1
      rw [P.L.elfBytes_eq, baBytes_length, P.L.buf_size, llmChunkDescBytes_length] at hAt
      have hS1 : SEG0_VADDR + P.L.seg0Len ≤ P.L.seg1Vaddr := by rw [P.L.seg1Vaddr_eq]; exact alignUp_ge _ _
      have hMax := P.L.userEnd_le; have hMaxV : MAX_USER_END = 2 ^ 37 := rfl; omega
    have hPreSzNe0 : BitVec.ofNat 64 spec.prefillChunks.size ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : spec.prefillChunks.size < 2 ^ 64),
          show (0#64 : BitVec 64).toNat = 0 from rfl] at this
      omega
    have hPreCond : 0 < spec.prefillLen ∧ spec.prefillLen < spec.ctxLen := by
      have hPre := specValid_prefillCond P.specValid
      have hEmpF : spec.prefillChunks.isEmpty = false := by revert hHasPre; cases spec.prefillChunks.isEmpty <;> decide
      simp only [hEmpF, Bool.false_eq_true, ↓reduceIte] at hPre; exact ⟨by omega, hPre.2.1⟩
    have hCfg19 := llmCfg_at (hA_mem ▸ hmem) 19 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
    refine ls_cbz_false 188 .x0 0xb4#64 (by simp [hAr]) rfl hAcode
      (by simp [readReg64_writeReg64_gpr, hPreSzNe0]) ?_
    refine ls_ldr64 189 .x1 (.gpr 19#5) 0x98#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x98#64)
      (BitVec.ofNat 64 spec.prefillLen) (by simp [hAr]) rfl hAcode
      (by simp [readReg64_writeReg64_gpr, hA_hi 19#5 (by decide) (by decide), hinv.x19_eq]) hCfg19.1 hCfg19.2.1 ?_
    refine ls_cmpReg 190 .x12 .x1 (by simp [hAr]) rfl hAcode ?_
    by_cases hLenNe : tokens.length ≠ spec.prefillLen
    · have hBvNe : BitVec.ofNat 64 tokens.length ≠ BitVec.ofNat 64 spec.prefillLen := by
        intro h; have := congrArg BitVec.toNat h
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
        exact hLenNe this
      refine ls_bCond_true 191 233 .NE 0xa8#64 (by simp [hAr]) rfl hAcode
        (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
              show (12#5 == 31#5) = false by decide, show (12#5 == 1#5) = false by decide,
              show (12#5 == 0#5) = false by decide, show (12#5 == 26#5) = false by decide,
              show (1#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hA_x12]
            rw [(condHolds_after_cmp64 _ _).2.1]; simp [bne, beq_false_of_ne hBvNe]) ?_
      exact prefill_fallback_entry_233 hSlotLt hLenLe hinv hPosEq hPosFit hToksValid (by simp [hLenNe]) hReqPos hReqToks
        (by simp [hAr]) rfl hA_mem hA_os hA_dev
        (by simp [readReg64_writeReg64_gpr, hA_x12])
        (by simp [readReg64_writeReg64_gpr])
        (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> · simp [readReg64_writeReg64_gpr]; exact hA_hi _ (by decide) (by decide))
        hFrom247 hFrom256
    · have hLenEq : tokens.length = spec.prefillLen := by omega
      refine ls_bCond_false 191 .NE 0xa8#64 (by simp [hAr]) rfl hAcode
        (by simp only [setPC_pstate, setPState_pstate, setPC_readReg64, readReg64_writeReg64_gpr,
              show (12#5 == 31#5) = false by decide, show (12#5 == 1#5) = false by decide,
              show (12#5 == 0#5) = false by decide, show (12#5 == 26#5) = false by decide,
              show (1#5 == 31#5) = false by decide, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, hA_x12, hLenEq]
            rw [(condHolds_after_cmp64 _ _).2.1]; simp) ?_
      apply srv_with_state; intro sF hsF
      exact prefill_fast_path_192 hSlotLt hHasPre hPreCond hLenEq hLenLe hPosFit hToksValid hinv
        hReqPos hReqCnt hReqToks (by rw [hsF]; simp [hAr]) (by rw [hsF]; rfl)
        (by rw [hsF]; exact hA_mem) (by rw [hsF]; exact hA_os) (by rw [hsF]; exact hA_dev)
        (by rw [hsF]; simp [setPState_readReg64, readReg64_writeReg64_gpr, hA_x9])
        (by rw [hsF]; simp [setPState_readReg64, readReg64_writeReg64_gpr, hA_x12])
        (by rw [hsF]; simp [setPState_readReg64, readReg64_writeReg64_gpr])
        (fun r hr => by rw [hsF]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> · simp [setPState_readReg64, readReg64_writeReg64_gpr]; exact hA_hi _ (by decide) (by decide))
        hFrom247 hFrom256

/-- Exact specification of `handle_prefill` body (`pcAt 156..275` after payload read):
    - On `.reject ERR_BAD_SLOT`: reaches `pcAt 489` with state, memory, `os`, `dev`, `tr` unchanged.
    - On `.reject ERR_BAD_POS`: reaches `pcAt 491` with state, memory, `os`, `dev`, `tr` unchanged.
    - On `.ok σ' (.prefillOk reqId kvSlot newPos) expectedExecs`: reaches `pcAt 502` with
      `LlmExecInv P ctx σ' s' ...`, `x0 = respBuf`, `x1 = 24`,
      `s'.cpu.mem.readBytes respBuf 24 = encodeVaneResponse (.prefillOk reqId kvSlot newPos)`,
      `shmUnchanged s s'`, and `accelExecCount tr' = accelExecCount tr + expectedExecs`. -/
theorem llm_handle_prefill_body_spec {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {reqId : UInt64} {kvSlot pos : UInt32} {tokens : List UInt32}
    (hLenLe : tokens.length ≤ spec.maxPrefillTokens)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hpc : s.cpu.pc = pcAt 156)
    (hReqId : s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec)
    (hReqSlot : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) = kvSlot.toBitVec)
    (hReqPos : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 20)) = pos.toBitVec)
    (hReqCnt : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 24)) = BitVec.ofNat 32 tokens.length)
    (hReqToks : ∀ i (hi : i < tokens.length),
      s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28 + 4 * i)) = (tokens[i]'hi).toBitVec)
    (hcont : ∀ s' tr',
      (match llmServerSpecStep spec srv.execCounts σ (.prefillChunk reqId kvSlot pos tokens) with
      | .reject errCode =>
        (errCode = ERR_BAD_SLOT ∧ s'.cpu.pc = pcAt 489 ∨ errCode = ERR_BAD_POS ∧ s'.cpu.pc = pcAt 491) ∧
        LlmExecInv P ctx σ s' P.L.bundle.numProgs wBase shmBase ∧
        s'.cpu.mem = s.cpu.mem ∧ s'.cpu.os = s.cpu.os ∧ s'.dev = s.dev ∧ tr' = tr
      | .ok σ' resp expectedExecs =>
        s'.cpu.pc = pcAt 502 ∧
        LlmExecInv P ctx σ' s' P.L.bundle.numProgs wBase shmBase ∧
        s'.cpu.readReg64 .x0 = llmBssAddr P.L P.L.bundle.bss.respBufOff ∧
        s'.cpu.readReg64 .x1 = 24#64 ∧
        s'.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.respBufOff) 24 = encodeVaneResponse resp ∧
        shmUnchanged s s' ∧
        s'.cpu.os = s.cpu.os ∧ s'.dev = s.dev ∧
        accelExecCount tr' = accelExecCount tr + expectedExecs ∧
        aneOpenCount tr' = aneOpenCount tr ∧
        aneLoadCount tr' = aneLoadCount tr ∧
        aneCloseCount tr' = aneCloseCount tr) →
        VaneServerStepReachesTrace .h17 done s' tr') :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hOrd := llmBss_chain_order P.L
  have hSegLt := llmBss_seg1MemSz_lt64 P.L
  have hReqGe := P.L.bssBounds.reqBuf_ge_prefill
  have hVocabLt := specValid_vocabLt P.specValid
  have hCtxLt := specValid_ctxLt P.specValid
  have hPP : POS_POISONED.toNat = 2 ^ 32 - 1 := rfl
  have hTIV : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl
  have hMaxPreLe := specValid_maxPrefillLe P.specValid
  have hRejectPos : ∀ (hSlotLt : kvSlot.toNat < spec.maxSlots) (sB : VaneState),
      let origSlot := σ.slots[kvSlot.toNat]'(hinv.slotsSize.symm ▸ hSlotLt)
      (tokens.isEmpty || pos.toNat != origSlot.pos || decide (pos.toNat + tokens.length > spec.ctxLen) ||
        tokens.any (fun t => decide (t.toNat ≥ spec.vocabSize))) = true →
      sB.cpu.status = .Running → sB.cpu.pc = pcAt 491 →
      sB.cpu.mem = s.cpu.mem → sB.cpu.os = s.cpu.os → sB.dev = s.dev →
      (∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
        sB.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done sB tr := fun hSlotLt sB hCond hBr hBpc hBmem hBos hBdev hBregs => by
    have hGetSlot : σ.getSlot? kvSlot.toNat = some (σ.slots[kvSlot.toNat]'(hinv.slotsSize.symm ▸ hSlotLt)) := by
      unfold LlmServerState.getSlot?; simp
    have hStepEq : llmServerSpecStep spec srv.execCounts σ (.prefillChunk reqId kvSlot pos tokens) = .reject ERR_BAD_POS := by
      unfold llmServerSpecStep
      simp only [show ¬(kvSlot.toNat ≥ spec.maxSlots) by omega, ↓reduceIte]
      rw [hGetSlot]; simp only [hCond, ↓reduceIte]
    have hC := hcont sB tr; rw [hStepEq] at hC
    exact hC ⟨Or.inr ⟨rfl, hBpc⟩, llmExecInv_of_unchanged hinv hBr hBmem (by rw [hBos]) (by rw [hBdev]) hBregs, hBmem, hBos, hBdev, rfl⟩
  refine prefill_validate_bounds_156 hLenLe hinv hpc hReqSlot hReqPos hReqCnt ?_ hRejectPos ?_
  · intro sB hSlotBad hBr hBpc hBmem hBos hBdev hBregs
    have hStepEq : llmServerSpecStep spec srv.execCounts σ (.prefillChunk reqId kvSlot pos tokens) = .reject ERR_BAD_SLOT := by
      unfold llmServerSpecStep; simp [hSlotBad]
    have hC := hcont sB tr; rw [hStepEq] at hC
    exact hC ⟨Or.inl ⟨rfl, hBpc⟩, llmExecInv_of_unchanged hinv hBr hBmem (by rw [hBos]) (by rw [hBdev]) hBregs, hBmem, hBos, hBdev, rfl⟩
  · intro hSlotLt sV hNotEmpty hPosEq hPosFit hVr hVpc hV_mem hV_os hV_dev hV_x9 hV_x10 hV_x12 hV_x13 hV_x14 hV_x15 hV_hi
    let slotIdx := kvSlot.toNat
    let origSlot := σ.slots[slotIdx]'(hinv.slotsSize.symm ▸ hSlotLt)
    have hGetSlot : σ.getSlot? slotIdx = some origSlot := by unfold LlmServerState.getSlot?; simp [origSlot]
    refine prefill_val_tok_loop_run (vocabSize := spec.vocabSize) (by omega) tokens
      (s := sV) (ptr := llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 28))
      (by omega) (by omega) hVr hVpc (hV_mem ▸ hinv.memOk.codeLoaded)
      hV_x13 hV_x14 hV_x15
      (by rw [hV_mem]; exact llmBss_canRead hinv.memOk (by omega))
      (fun i hi => by rw [hV_mem, llmBssAddr_add]; exact hReqToks i hi) ?_
    intro sA hAr hAmem hAos hAdev hAreg hApc
    have hA_mem : sA.cpu.mem = s.cpu.mem := hAmem.trans hV_mem
    have hA_os : sA.cpu.os = s.cpu.os := hAos.trans hV_os
    have hA_dev : sA.dev = s.dev := hAdev.trans hV_dev
    have hA_hi : ∀ r : BitVec 5, 16 ≤ r.toNat → r.toNat ≤ 28 → sA.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => by
      have hne := reg_ne_of_range hr1 hr2
      rw [hAreg r (hne 0 (Or.inl (by omega)) (by omega)) (hne 13 (Or.inl (by omega)) (by omega)) (hne 14 (Or.inl (by omega)) (by omega))]
      exact hV_hi r hr1 hr2
    by_cases hBadTok : tokens.any (fun t => decide (t.toNat ≥ spec.vocabSize)) = true
    · simp only [hBadTok, ↓reduceIte] at hApc
      exact hRejectPos hSlotLt sA (by simp [hBadTok]) hAr hApc hA_mem hA_os hA_dev
        (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> exact hA_hi _ (by decide) (by decide))
    · have hBadTokF : tokens.any (fun t => decide (t.toNat ≥ spec.vocabSize)) = false := by
        cases hb : tokens.any (fun t => decide (t.toNat ≥ spec.vocabSize)) with
        | false => rfl | true => exact absurd hb hBadTok
      simp only [hBadTokF, Bool.false_eq_true, ↓reduceIte] at hApc
      have hToksValid : ∀ i (hi : i < tokens.length), (tokens[i]'hi).toNat < spec.vocabSize := by
        intro i hi
        have hnot := List.any_eq_false.mp hBadTokF (tokens[i]'hi) (List.getElem_mem hi)
        simp only [decide_eq_true_eq] at hnot; omega
      have hNotEmptyB : tokens.isEmpty = false := by
        cases tokens with | nil => exact absurd rfl hNotEmpty | cons _ _ => rfl
      have hStepOkOf : ∀ slot' newPos expectedExecs,
          runPrefillSlot spec srv.execCounts origSlot pos.toNat tokens = some (slot', newPos, expectedExecs) →
          llmServerSpecStep spec srv.execCounts σ (.prefillChunk reqId kvSlot pos tokens) =
            .ok (σ.setSlot slotIdx slot') (.prefillOk reqId kvSlot newPos) expectedExecs := fun slot' newPos expectedExecs hRun => by
        unfold llmServerSpecStep
        simp only [show ¬(kvSlot.toNat ≥ spec.maxSlots) by omega, ↓reduceIte]
        rw [hGetSlot]
        have hOrigPos : origSlot.pos = pos.toNat := hPosEq.symm
        simp only [hNotEmptyB, hOrigPos, bne_self_eq_false, show ¬(pos.toNat + tokens.length > spec.ctxLen) by omega,
          decide_false, hBadTokF, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
        rw [hRun]
      refine prefill_dispatch_183 hSlotLt hLenLe hinv hPosEq hPosFit hToksValid hReqPos hReqCnt hReqToks
        hAr hApc hA_mem hA_os hA_dev
        (by rw [hAreg 9#5 (by decide) (by decide) (by decide), hV_x9])
        (by rw [hAreg 10#5 (by decide) (by decide) (by decide), hV_x10])
        (by rw [hAreg 12#5 (by decide) (by decide) (by decide), hV_x12])
        hA_hi ?_ ?_
      · dsimp only
        intro expectedExecs sN trN hRunN hNr hNpc hfN hUnchN hNos hNdev hNex hNop hNld hNcl hNregs
        exact prefill_nan_poison_247 hSlotLt hinv hReqId hReqSlot hNr hNpc hfN hUnchN hNos hNdev hNex hNop hNld hNcl hNregs
          fun sEnd hpcE hInvE hx0E hx1E hBytesE hShmE hosE hdevE hExE hOpE hLdE hClE => by
            have hC := hcont sEnd trN
            rw [hStepOkOf { initLlmKvSlotState spec with lastTopK := origSlot.lastTopK } POS_POISONED expectedExecs hRunN] at hC
            exact hC ⟨hpcE, hInvE, hx0E, hx1E, hBytesE, hShmE, hosE, hdevE, hExE, hOpE, hLdE, hClE⟩
      · dsimp only
        intro kFin vFin expectedExecs sK trK hRunK hKr hKpc hfK hkSzF hvSzF hKvF hUnchK hKos hKdev hKex hKop hKld hKcl hKregs
        exact prefill_all_ok_256 hSlotLt hPosFit hinv hReqId hReqSlot hReqPos hReqCnt
          hKr hKpc hfK hkSzF hvSzF hKvF hUnchK hKos hKdev hKex hKop hKld hKcl hKregs
          fun sEnd hpcE hInvE hx0E hx1E hBytesE hShmE hosE hdevE hExE hOpE hLdE hClE => by
            have hC := hcont sEnd trK
            rw [hStepOkOf _ _ expectedExecs hRunK] at hC
            exact hC ⟨hpcE, hInvE, hx0E, hx1E, hBytesE, hShmE, hosE, hdevE, hExE, hOpE, hLdE, hClE⟩

end Vane.Proofs.Elf.LlmPrefill
