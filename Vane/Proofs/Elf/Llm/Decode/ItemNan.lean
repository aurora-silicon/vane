module


import all Vane.Proofs.Elf.Llm.StepRules
public import Vane.Proofs.Elf.Llm.Inv
import all Vane.Proofs.Elf.Llm.TopK.Props
import Vane.Proofs.Elf.Llm.SurfaceBridge
import Vane.Proofs.Elf.Llm.Decode.CoreHelpers
import Vane.Proofs.Elf.Llm.Request.Helpers
import Vane.Proofs.Elf.Core.VaneSep.StructPack

public section

/-!
# Decode-Item NaN Handler (`Vane.Proofs.Elf.LlmDecodeItem`)

The NaN handler and its invariant-restoration helpers:
`dec_item_nan_run`, `dec_item_mkInvAfter`, and `dec_item_finish_nan`.
-/

namespace Vane.Proofs.Elf.LlmDecodeItem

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
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerStepComb
open Vane.Proofs.Elf.ServerLoader
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmTopKProps
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmTopKLoop
open Vane.Proofs.Elf.LlmInv
open Vane.Proofs.Elf.LlmSurfaceBridge
open Vane.Proofs.Elf.LlmDecodeCore
open Vane.Proofs.Elf.LlmRequest
open Vane.Proofs.Elf.Decode
open Vane.Proofs.Elf.Core.VaneSep

theorem dec_bv64_shl_nat {a k : Nat} (hlt : a * 2 ^ k < 2 ^ 64) :
    (BitVec.ofNat 64 a) <<< k = BitVec.ofNat 64 (2 ^ k * a) := by
  have ha : a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right a (Nat.pow_pos (by omega))) hlt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt ha, Nat.shiftLeft_eq, Nat.mul_comm a (2 ^ k), Nat.mod_eq_of_lt (by rwa [Nat.mul_comm])]

theorem dec_reg_ne_of_lt {r : BitVec 5} {lo k : Nat} (hr : lo ≤ r.toNat) (hk : k < lo) (hk32 : k < 32) :
    r ≠ BitVec.ofNat 5 k := fun h => by
  subst h; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk32] at hr; omega

theorem dec_shmOutFit_of_slot {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {slotIdx : Nat} (hs : slotIdx < spec.maxSlots) :
    slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset +
      P.L.bundle.shmLayout.outBytes ≤ P.L.bundle.shmLayout.totalSize := by
  have hShmEq : P.L.bundle.shmLayout = llmShmSlotLayout spec.maxSlots spec.topK := by
    rw [← P.L.shmLayout_eq]; exact P.shmEqSpec
  have hShmWf : shmSlotLayoutWellFormed P.L.bundle.shmLayout := P.L.shmLayout_eq ▸ P.shmWf
  have h1 : (slotIdx + 1) * P.L.bundle.shmLayout.slotStride ≤
      P.L.bundle.shmLayout.numSlots * P.L.bundle.shmLayout.slotStride := by
    apply Nat.mul_le_mul_right; rw [hShmEq]; unfold llmShmSlotLayout; dsimp only; omega
  rw [Nat.add_mul, Nat.one_mul] at h1
  have h2 := hShmWf.2.2.2.2.2.1; have h3 := hShmWf.2.2.2.2.2.2.1; omega

/-- Shared 8-instruction SHM output-slice zeroer (`idx0..idx0+7` → `idx0+8`): computes
    `x17 := shmBase + slotIdx * slotStride + outOffset` from `srcReg` and invokes `fn_memzero8`.
    Reused by `dec_item_nan_zero_shm` (`457`, `srcReg = 17#5`) and `dec_write_shm_zero_phase`
    (`403`, `srcReg = 16#5`). -/
theorem dec_zero_shm_slice_core {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {wBase shmBase : BitVec 64} {slotIdx idx0 : Nat} {srcReg : BitVec 5} {blImm : BitVec 64}
    {s : VaneState} {tr : List VaneEffect}
    (hs : slotIdx < spec.maxSlots)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt idx0)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hshm : LlmShmMappedOk P.L s.cpu.mem wBase srv.bundleBytes.size shmBase P.L.bundle.shmLayout.totalSize)
    (hSrc : s.cpu.readReg64 (.gpr srcReg) = BitVec.ofNat 64 slotIdx)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (hx28 : s.cpu.readReg64 (.gpr 28#5) = shmBase)
    (hcont : ∀ s',
      s'.cpu.status = .Running → s'.cpu.pc = pcAt (idx0 + 8) → MemFramePreserved s.cpu.mem s'.cpu.mem →
      (∀ k < P.L.bundle.shmLayout.outBytes,
        s'.cpu.mem.read8 (shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset) + BitVec.ofNat 64 k) = 0#8) →
      (∀ a, (∀ k < P.L.bundle.shmLayout.outBytes,
        a ≠ shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset) + BitVec.ofNat 64 k) →
        s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      s'.cpu.readReg64 (.gpr 17#5) = shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset) →
      (∀ r : BitVec 5, r ≠ 0#5 → r ≠ 1#5 → r ≠ 17#5 → r ≠ 30#5 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s' tr)
    (hSrc0 : srcReg ≠ 0#5 := by decide) (hSrc31 : srcReg ≠ 31#5 := by decide)
    (h0lt : idx0 < LLM_START_INSTR_COUNT := by decide) (h0e : asmInstrToArm64 (llmServerStartInstrAt idx0) = .ldr .W64 .X64 false .x0 (.Offset (.gpr 19#5) 0x58#64) := by rfl)
    (h1lt : idx0 + 1 < LLM_START_INSTR_COUNT := by decide) (h1e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 1)) = .dataProc3 .W64 .MADD (.gpr 17#5) (.gpr srcReg) .x0 .xzr := by rfl)
    (h2lt : idx0 + 2 < LLM_START_INSTR_COUNT := by decide) (h2e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 2)) = .addSubShift .W64 .ADD (.gpr 17#5) (.gpr 17#5) (.gpr 28#5) .LSL 0 := by rfl)
    (h3lt : idx0 + 3 < LLM_START_INSTR_COUNT := by decide) (h3e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 3)) = .ldr .W64 .X64 false .x0 (.Offset (.gpr 19#5) 0x60#64) := by rfl)
    (h4lt : idx0 + 4 < LLM_START_INSTR_COUNT := by decide) (h4e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 4)) = .addSubShift .W64 .ADD (.gpr 17#5) (.gpr 17#5) .x0 .LSL 0 := by rfl)
    (h5lt : idx0 + 5 < LLM_START_INSTR_COUNT := by decide) (h5e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 5)) = .logicalShift .W64 .ORR .x0 .xzr (.gpr 17#5) .LSL 0 := by rfl)
    (h6lt : idx0 + 6 < LLM_START_INSTR_COUNT := by decide) (h6e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 6)) = .ldr .W64 .X64 false .x1 (.Offset (.gpr 19#5) 0x68#64) := by rfl)
    (h7lt : idx0 + 7 < LLM_START_INSTR_COUNT := by decide) (h7e : asmInstrToArm64 (llmServerStartInstrAt (idx0 + 7)) = .bl blImm := by rfl)
    (hBlPc : pcAt (idx0 + 7) + blImm = pcAt 527 := by decide) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hShmEq : P.L.bundle.shmLayout = llmShmSlotLayout spec.maxSlots spec.topK := by
    rw [← P.L.shmLayout_eq]; exact P.shmEqSpec
  have hShmOutFit := dec_shmOutFit_of_slot P hs
  have hShmTotLt := P.hShmTotalLe
  have hOutMod8 : P.L.bundle.shmLayout.outBytes % 8 = 0 := by
    rw [hShmEq]; unfold llmShmSlotLayout; dsimp only
    have h := alignUp64_mod (LLM_SHM_HEADER_BYTES + LLM_TOPK_ENTRY_BYTES * spec.topK); omega
  have h8q : 8 * (P.L.bundle.shmLayout.outBytes / 8) = P.L.bundle.shmLayout.outBytes := by omega
  have hcode := hmem.codeLoaded
  let shmOutAddr := shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset)
  have hCfg11 := llmCfg_at hmem 11 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg12 := llmCfg_at hmem 12 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg13 := llmCfg_at hmem 13 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  refine ls_ldr64 idx0 .x0 (.gpr 19#5) 0x58#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x58#64)
    (BitVec.ofNat 64 P.L.bundle.shmLayout.slotStride) hrun hpc hcode (by rw [hx19]) hCfg11.1 hCfg11.2.1 ?_ h0lt h0e
  refine ls_mul (idx0 + 1) (.gpr 17#5) (.gpr srcReg) .x0 (BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride))
    (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, beq_false_of_ne hSrc31, beq_false_of_ne hSrc0, hSrc,
              bv64_mul_nat (a := slotIdx) (b := P.L.bundle.shmLayout.slotStride) (by omega)]) ?_ h1lt h1e
  refine ls_addRegLsl (idx0 + 2) (.gpr 17#5) (.gpr 17#5) (.gpr 28#5) 0
    (shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride)) (by simp [hrun]) (by simp [Nat.add_assoc]) hcode
    (by simp [readReg64_writeReg64_gpr, hx28, BitVec.add_comm]) ?_ h2lt h2e
  refine ls_ldr64 (idx0 + 3) .x0 (.gpr 19#5) 0x60#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x60#64)
    (BitVec.ofNat 64 P.L.bundle.shmLayout.outOffset) (by simp [hrun]) (by simp [Nat.add_assoc]) hcode
    (by simp [readReg64_writeReg64_gpr, hx19]) hCfg12.1 hCfg12.2.1 ?_ h3lt h3e
  refine ls_addRegLsl (idx0 + 4) (.gpr 17#5) (.gpr 17#5) .x0 0 shmOutAddr (by simp [hrun]) (by simp [Nat.add_assoc]) hcode
    (by simp [readReg64_writeReg64_gpr, shmOutAddr, bv64_add_ofNat_eq]) ?_ h4lt h4e
  refine ls_movReg (idx0 + 5) .x0 (.gpr 17#5) shmOutAddr (by simp [hrun]) (by simp [Nat.add_assoc]) hcode
    (by simp [readReg64_writeReg64_gpr]) ?_ h5lt h5e
  refine ls_ldr64 (idx0 + 6) .x1 (.gpr 19#5) 0x68#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x68#64)
    (BitVec.ofNat 64 P.L.bundle.shmLayout.outBytes) (by simp [hrun]) (by simp [Nat.add_assoc]) hcode
    (by simp [readReg64_writeReg64_gpr, hx19]) hCfg13.1 hCfg13.2.1 ?_ h6lt h6e
  refine ls_bl (idx0 + 7) 527 blImm (by simp [hrun]) (by simp [Nat.add_assoc]) hcode ?_ h7lt h7e hBlPc
  apply srv_with_state; intro sb hsb
  have hb_mem : sb.cpu.mem = s.cpu.mem := by rw [hsb]; rfl
  have hb_os : sb.cpu.os = s.cpu.os := by rw [hsb]; rfl
  have hb_dev : sb.dev = s.dev := by rw [hsb]
  refine fn_memzero8_spec (P.L.bundle.shmLayout.outBytes / 8) (dst := shmOutAddr) (retPc := pcAt (idx0 + 8))
    (by omega) (by rw [hsb]; simp [hrun]) (by rw [hsb]; rfl) (hb_mem ▸ hcode)
    (by rw [hsb]; simp [readReg64_writeReg64_gpr]) (by rw [hsb]; simp [readReg64_writeReg64_gpr, h8q])
    (by rw [hsb]; simp [readReg64_writeReg64_gpr, Nat.add_assoc]) (by rw [hb_mem, h8q]; exact hshm.canWrite_shm hShmOutFit) ?_
  intro s' hr' hpc' hf' hZ' hOut' hos' hdev' hreg'
  refine hcont s' hr' hpc' (hb_mem ▸ hf') (fun k hk => hZ' k (by omega))
    (fun a ha => (hOut' a fun k hk => ha k (by omega)).trans (by rw [hb_mem]))
    (hos'.trans hb_os) (hdev'.trans hb_dev)
    (by rw [hreg' 17#5 (by decide) (by decide), hsb]; simp [readReg64_writeReg64_gpr, shmOutAddr]) ?_
  intro r hr0 hr1 hr17 hr30
  rw [hreg' r hr0 hr1, hsb]
  by_cases hr31 : r = 31#5
  · subst hr31; rfl
  · simp [readReg64_writeReg64_gpr, beq_false_of_ne hr31, beq_false_of_ne hr30,
          beq_false_of_ne hr17, beq_false_of_ne hr1, beq_false_of_ne hr0]

private theorem dec_item_nan_zero_kv {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {slotIdx itemIdx : Nat} {s : VaneState} {tr : List VaneEffect}
    (hs : slotIdx < spec.maxSlots) (hItemLt : itemIdx < spec.maxSlots)
    (hrun : s.cpu.status = .Running) (hpc : s.cpu.pc = pcAt 446)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hReqSlot : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx)) = BitVec.ofNat 32 slotIdx)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (hx24 : s.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 itemIdx)
    (hcont : ∀ s1,
      s1.cpu.status = .Running →
      s1.cpu.pc = pcAt 454 →
      MemFramePreserved s.cpu.mem s1.cpu.mem →
      (∀ o < P.L.bundle.bss.kvSlotStride,
        s1.cpu.mem.read8 (llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + o)) = 0#8) →
      (∀ a, (∀ o < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + o)) →
        s1.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s1.cpu.os = s.cpu.os →
      s1.dev = s.dev →
      s1.cpu.readReg64 (.gpr 16#5) = s.cpu.readReg64 .x1 →
      s1.cpu.readReg64 (.gpr 17#5) = BitVec.ofNat 64 slotIdx →
      s1.cpu.readReg64 (.gpr 18#5) = s.cpu.readReg64 .x2 →
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s1 tr) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hOrd := llmBss_chain_order P.L; have hcode := hmem.codeLoaded
  have hMaxSlotsLt := specValid_maxSlotsLt P.specValid
  have hSlotLt32 : slotIdx < 2 ^ 32 := by have : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl; omega
  have hReqGe := P.L.bssBounds.reqBuf_ge_decode
  have hCfg6 := llmCfg_bss_at hmem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hItemShl4 : (BitVec.ofNat 64 itemIdx) <<< 4 = BitVec.ofNat 64 (16 * itemIdx) := by
    have : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl; exact dec_bv64_shl_nat (by omega)
  have hZextSlot : (BitVec.ofNat 32 slotIdx).zeroExtend 64 = BitVec.ofNat 64 slotIdx := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hSlotLt32, Nat.mod_eq_of_lt (by omega : slotIdx < 2 ^ 64)]
  refine ls_movReg 446 (.gpr 16#5) .x1 (s.cpu.readReg64 .x1) hrun hpc hcode rfl ?_
  refine ls_movReg 447 (.gpr 18#5) .x2 (s.cpu.readReg64 .x2) (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr]) ?_
  refine ls_ldr64 448 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
    (llmBssAddr P.L P.L.bundle.bss.reqBufOff) (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx19]) hCfg6.1 hCfg6.2.1 ?_
  refine ls_addImm 449 .x9 .x9 32#12 false (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32))
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, show BitVec.zeroExtend 64 32#12 = BitVec.ofNat 64 32 from rfl, llmBssAddr_add]) ?_
  refine ls_addRegLsl 450 .x9 .x9 (.gpr 24#5) 4 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx))
    (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr, hx24, hItemShl4, llmBssAddr_add]) ?_
  refine ls_ldr32 451 (.gpr 17#5) .x9 0#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx))
    (BitVec.ofNat 32 slotIdx) (by simp [hrun]) rfl hcode (by simp [readReg64_writeReg64_gpr]) (llmBss_canRead hmem (by omega)) hReqSlot ?_
  apply srv_with_state; intro s0a hs0a
  have h0a_mem : s0a.cpu.mem = s.cpu.mem := by rw [hs0a]; rfl
  refine llm_zero_kv_slot_at (idx0 := 452) (slotReg := 17#5) (blImm := 0x49c#64) hs
    (by rw [hs0a]; simp [hrun]) (by rw [hs0a]; rfl) (h0a_mem ▸ hmem)
    (by rw [hs0a]; simp [readReg64_writeReg64_gpr, hZextSlot])
    (by rw [hs0a]; simp [readReg64_writeReg64_gpr, hx19]) ?_
  intro s1 h1r h1pc hf1 hKvZero1 hOut1 hos1 hdev1 h1reg
  refine hcont s1 h1r h1pc (h0a_mem ▸ hf1) hKvZero1 (fun a ha => (hOut1 a ha).trans (congrArg (·.read8 a) h0a_mem))
    (hos1.trans (by rw [hs0a]; rfl)) (hdev1.trans (by rw [hs0a]))
    (by rw [h1reg 16#5 (by decide) (by decide), hs0a]; simp [readReg64_writeReg64_gpr])
    (by rw [h1reg 17#5 (by decide) (by decide), hs0a]; simp [readReg64_writeReg64_gpr, hZextSlot])
    (by rw [h1reg 18#5 (by decide) (by decide), hs0a]; simp [readReg64_writeReg64_gpr])
    (fun r hr1 hr2 => by
      rw [h1reg r (by omega) hr2, hs0a]
      simp [readReg64_writeReg64_gpr, beq_false_of_ne (show r ≠ 31#5 from fun h => by subst h; simp at hr2),
        beq_false_of_ne (dec_reg_ne_of_lt hr1 (k := 9) (by omega) (by omega)),
        beq_false_of_ne (dec_reg_ne_of_lt hr1 (k := 16) (by omega) (by omega)),
        beq_false_of_ne (dec_reg_ne_of_lt hr1 (k := 17) (by omega) (by omega)),
        beq_false_of_ne (dec_reg_ne_of_lt hr1 (k := 18) (by omega) (by omega))])

private theorem dec_item_nan_zero_shm {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {wBase shmBase : BitVec 64} {slotIdx : Nat} {s1 : VaneState} {tr : List VaneEffect}
    (hs : slotIdx < spec.maxSlots)
    (h1r : s1.cpu.status = .Running) (h1pc : s1.cpu.pc = pcAt 454)
    (h1mem : LlmMemOk P.L ctx s1.cpu.mem)
    (h1shm : LlmShmMappedOk P.L s1.cpu.mem wBase srv.bundleBytes.size shmBase P.L.bundle.shmLayout.totalSize)
    (h1_x17 : s1.cpu.readReg64 (.gpr 17#5) = BitVec.ofNat 64 slotIdx)
    (h1_x19 : s1.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (h1_x28 : s1.cpu.readReg64 (.gpr 28#5) = shmBase)
    (hcont : ∀ s3,
      s3.cpu.status = .Running →
      s3.cpu.pc = pcAt 465 →
      MemFramePreserved s1.cpu.mem s3.cpu.mem →
      s3.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx)) = 0#64 →
      (∀ k < P.L.bundle.shmLayout.outBytes,
        s3.cpu.mem.read8 (shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset) + BitVec.ofNat 64 k) = 0#8) →
      (∀ a,
        (∀ k < 8, a ≠ llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx + k)) →
        (∀ k < P.L.bundle.shmLayout.outBytes,
          a ≠ shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset) + BitVec.ofNat 64 k) →
        s3.cpu.mem.read8 a = s1.cpu.mem.read8 a) →
      s3.cpu.os = s1.cpu.os →
      s3.dev = s1.dev →
      s3.cpu.readReg64 (.gpr 16#5) = s1.cpu.readReg64 (.gpr 16#5) →
      s3.cpu.readReg64 (.gpr 17#5) = shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset) →
      s3.cpu.readReg64 (.gpr 18#5) = s1.cpu.readReg64 (.gpr 18#5) →
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → s3.cpu.readReg64 (.gpr r) = s1.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s3 tr) :
    VaneServerStepReachesTrace .h17 done s1 tr := by
  have hOrd := llmBss_chain_order P.L; have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hShmOutFit := dec_shmOutFit_of_slot P hs
  refine llm_write_slotPos_at (idx0 := 454) (tmpReg := 10#5) (slotReg := 17#5) (valReg := .xzr) (val := 0#64)
    hs h1r h1pc h1mem h1_x19 h1_x17 rfl ?_
  intro s2 h2r h2pc hf2 hPos2 hOut2 hos2 hdev2 h2reg
  refine dec_zero_shm_slice_core (idx0 := 457) (srcReg := 17#5) (blImm := 0xfc#64) hs
    h2r h2pc (llmMemOk_of_frame h1mem hf2) (llmShmMappedOk_of_frame h1shm hf2)
    (by rw [h2reg 17#5 (by decide), h1_x17])
    (by rw [h2reg 19#5 (by decide), h1_x19]) (by rw [h2reg 28#5 (by decide), h1_x28]) ?_
  intro s3 h3r h3pc hf3 hShmZero3 hOut3 hos3 hdev3 h3_x17 h3reg
  have hPos3 : s3.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx)) = 0#64 := by
    refine (read64_eq_of_read8 (m2 := s2.cpu.mem) fun k hk => ?_).trans hPos2
    exact hOut3 _ fun j hj => by rw [llmBssAddr_add, bv64_add_ofNat_eq]; exact llmBss_addr_ne_shm h1shm (by omega) (by omega)
  exact hcont s3 h3r h3pc (hf2.trans hf3) hPos3 hShmZero3
    (fun a haPos haShm => by rw [hOut3 a haShm, hOut2 a haPos])
    (hos3.trans hos2) (hdev3.trans hdev2)
    (by rw [h3reg 16#5 (by decide) (by decide) (by decide) (by decide), h2reg 16#5 (by decide)])
    h3_x17
    (by rw [h3reg 18#5 (by decide) (by decide) (by decide) (by decide), h2reg 18#5 (by decide)])
    (fun r hr1 hr2 => by
      rw [h3reg r (dec_reg_ne_of_lt hr1 (by omega) (by omega)) (dec_reg_ne_of_lt hr1 (by omega) (by omega))
            (dec_reg_ne_of_lt hr1 (by omega) (by omega)) (fun h => by subst h; simp at hr2),
          h2reg r (dec_reg_ne_of_lt hr1 (k := 10) (by omega) (by omega))])

private theorem dec_item_nan_write_hdr {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {wBase shmBase : BitVec 64} {slotIdx itemIdx : Nat} {stage off : UInt32}
    {s3 : VaneState} {tr : List VaneEffect}
    (hs : slotIdx < spec.maxSlots) (hItemLt : itemIdx < spec.maxSlots)
    (h3r : s3.cpu.status = .Running) (h3pc : s3.cpu.pc = pcAt 465)
    (h3mem : LlmMemOk P.L ctx s3.cpu.mem)
    (h3shm : LlmShmMappedOk P.L s3.cpu.mem wBase srv.bundleBytes.size shmBase P.L.bundle.shmLayout.totalSize)
    (hShmZero3 : ∀ k < P.L.bundle.shmLayout.outBytes,
      s3.cpu.mem.read8 (shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset) + BitVec.ofNat 64 k) = 0#8)
    (h3_x16 : (s3.cpu.readReg64 (.gpr 16#5)).truncate 32 = stage.toBitVec)
    (h3_x17 : s3.cpu.readReg64 (.gpr 17#5) = shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset))
    (h3_x18 : (s3.cpu.readReg64 (.gpr 18#5)).truncate 32 = off.toBitVec)
    (h3_x19 : s3.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (h3_x24 : s3.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 itemIdx)
    (hcont : ∀ sFin,
      sFin.cpu.status = .Running →
      sFin.cpu.pc = pcAt 475 →
      MemFramePreserved s3.cpu.mem sFin.cpu.mem →
      sFin.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset))
        P.L.bundle.shmLayout.outBytes = encodeSlotTopKBytes spec.topK (.nanReset stage off) →
      sFin.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx)) = TOKEN_INVALID.toBitVec →
      (∀ a,
        (∀ k < 4, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx + k)) →
        (∀ k < 16, a ≠ shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset) + BitVec.ofNat 64 k) →
        sFin.cpu.mem.read8 a = s3.cpu.mem.read8 a) →
      sFin.cpu.os = s3.cpu.os →
      sFin.dev = s3.dev →
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → sFin.cpu.readReg64 (.gpr r) = s3.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done sFin tr) :
    VaneServerStepReachesTrace .h17 done s3 tr := by
  let shmOutAddr := shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset)
  have hOrd := llmBss_chain_order P.L
  have hRespGe := P.L.bssBounds.respBuf_ge
  have hShmEq : P.L.bundle.shmLayout = llmShmSlotLayout spec.maxSlots spec.topK := by
    rw [← P.L.shmLayout_eq]; exact P.shmEqSpec
  have hShmOutFit := dec_shmOutFit_of_slot P hs
  have hShmTotLt := P.hShmTotalLe
  have hMaxSlotsLt := specValid_maxSlotsLt P.specValid
  have hOutGe16 : 16 ≤ P.L.bundle.shmLayout.outBytes := by
    rw [hShmEq]; unfold llmShmSlotLayout; dsimp only
    exact Nat.le_trans (by unfold LLM_SHM_HEADER_BYTES; omega) (alignUp64_ge _)
  have hOutEq : P.L.bundle.shmLayout.outBytes = alignUp64 (LLM_SHM_HEADER_BYTES + LLM_TOPK_ENTRY_BYTES * spec.topK) := by
    rw [hShmEq]; rfl
  have hItemShl2 : (BitVec.ofNat 64 itemIdx) <<< 2 = BitVec.ofNat 64 (4 * itemIdx) := by
    have : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl; exact dec_bv64_shl_nat (by omega)
  have h3code := h3mem.codeLoaded
  have hcw16 : s3.cpu.mem.canWrite shmOutAddr 16 = true := h3shm.canWrite_shm (by omega)
  have hcwS0 : s3.cpu.mem.canWrite shmOutAddr 4 = true := by simpa using canWrite_subrange hcw16 (off := 0) (sub := 4) (by omega)
  obtain ⟨hf47, ⟨hRd0, hRd4, hRd8, hRd12⟩, hOut16⟩ := pack4xU32_mem s3.cpu.mem shmOutAddr 1#32 0#32 stage.toBitVec off.toBitVec hcw16
  refine ls_movz 465 .x10 1#16 0 1#64 h3r h3pc h3code ?_
  refine ls_str32 466 .x10 (.gpr 17#5) 0#64 shmOutAddr 1#32 (by simp [h3r]) rfl h3code
    (by simp [readReg64_writeReg64_gpr, h3_x17, shmOutAddr]) (by simp [readReg64_writeReg64_gpr]) hcwS0 ?_
  have hf4 := memFramePreserved_write32 1#32 hcwS0
  have hcwS4 := hf4.canWrite (canWrite_subrange hcw16 (off := 4) (sub := 4) (by omega))
  refine ls_str32 467 .xzr (.gpr 17#5) 4#64 (shmOutAddr + 4#64) 0#32 (by simp [h3r]) rfl (hf4.codeLoaded h3code)
    (by simp [readReg64_writeReg64_gpr, h3_x17, shmOutAddr]) rfl hcwS4 ?_
  have hf45 := hf4.trans (memFramePreserved_write32 0#32 hcwS4)
  have hcwS8 := hf45.canWrite (canWrite_subrange hcw16 (off := 8) (sub := 4) (by omega))
  refine ls_str32 468 (.gpr 16#5) (.gpr 17#5) 8#64 (shmOutAddr + 8#64) stage.toBitVec (by simp [h3r]) rfl (hf45.codeLoaded h3code)
    (by simp [readReg64_writeReg64_gpr, h3_x17, shmOutAddr]) (by simp [readReg64_writeReg64_gpr, h3_x16]) hcwS8 ?_
  have hf46 := hf45.trans (memFramePreserved_write32 stage.toBitVec hcwS8)
  have hcwS12 := hf46.canWrite (canWrite_subrange hcw16 (off := 12) (sub := 4) (by omega))
  refine ls_str32 469 (.gpr 18#5) (.gpr 17#5) 12#64 (shmOutAddr + 12#64) off.toBitVec (by simp [h3r]) rfl (hf46.codeLoaded h3code)
    (by simp [readReg64_writeReg64_gpr, h3_x17, shmOutAddr]) (by simp [readReg64_writeReg64_gpr, h3_x18]) hcwS12 ?_
  apply srv_with_state; intro s7 hs7
  have h7_mem : s7.cpu.mem = (((s3.cpu.mem.write32 shmOutAddr 1#32).write32 (shmOutAddr + 4#64) 0#32).write32 (shmOutAddr + 8#64) stage.toBitVec).write32 (shmOutAddr + 12#64) off.toBitVec := by
    rw [hs7]; rfl
  have h7r : s7.cpu.status = .Running := by rw [hs7]; simp [h3r]
  have h7mem := llmMemOk_of_frame h3mem (h7_mem ▸ hf47)
  have h7_reg : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → s7.cpu.readReg64 (.gpr r) = s3.cpu.readReg64 (.gpr r) := fun r hr1 hr2 => by
    rw [hs7]; simp [readReg64_writeReg64_gpr, beq_false_of_ne (show r ≠ 31#5 from fun h => by subst h; simp at hr2),
      beq_false_of_ne (dec_reg_ne_of_lt hr1 (k := 10) (by omega) (by omega))]
  refine ls_movn 470 .x10 0#16 0 0xffffffffffffffff#64 h7r (by rw [hs7]; rfl) h7mem.codeLoaded ?_
  apply srv_with_state; intro s7a hs7a
  have h7a_mem : s7a.cpu.mem = s7.cpu.mem := by rw [hs7a]; rfl
  refine llm_write_respTok_at (idx0 := 471) (valReg := 10#5) (tok := 0xffffffff#32) hItemLt
    (by rw [hs7a]; simp [h7r]) (by rw [hs7a]; rfl) (h7a_mem ▸ h7mem)
    (by rw [hs7a]; simp [readReg64_writeReg64_gpr, h7_reg 19#5 (by decide) (by decide), h3_x19])
    (by rw [hs7a]; simp [readReg64_writeReg64_gpr, h7_reg 24#5 (by decide) (by decide), h3_x24])
    (by rw [hs7a]; simp [readReg64_writeReg64_gpr]) ?_
  intro sFin hFr hFpc hfResp hRespFin hOutResp hosFin hdevFin hFreg
  have hShmUnchResp : ∀ j < P.L.bundle.shmLayout.outBytes,
      sFin.cpu.mem.read8 (shmOutAddr + BitVec.ofNat 64 j) = s7.cpu.mem.read8 (shmOutAddr + BitVec.ofNat 64 j) := fun j hj => by
    rw [← h7a_mem]; exact hOutResp _ fun k hk => by dsimp only [shmOutAddr]; rw [bv64_add_ofNat_eq]; exact (llmBss_addr_ne_shm h3shm (by omega) (by omega)).symm
  have hRd32Eq : ∀ off0, off0 + 4 ≤ 16 →
      sFin.cpu.mem.read32 (shmOutAddr + BitVec.ofNat 64 off0) = s7.cpu.mem.read32 (shmOutAddr + BitVec.ofNat 64 off0) := fun off0 hle =>
    read32_eq_of_read8 fun k hk => by rw [bv64_add_ofNat_eq]; exact hShmUnchResp (off0 + k) (by omega)
  have hShmBytes : sFin.cpu.mem.readBytes shmOutAddr P.L.bundle.shmLayout.outBytes =
      encodeSlotTopKBytes spec.topK (.nanReset stage off) := by
    rw [hOutEq]
    refine shmOut_nanReset_bytes_eq (m := sFin.cpu.mem) (shmOutPtr := shmOutAddr) (topK := spec.topK) (stage := stage) (off := off)
      (by simpa [h7_mem, hRd0, LLM_STATUS_NAN_RESET] using hRd32Eq 0 (by omega))
      (by simpa [h7_mem, hRd4] using hRd32Eq 4 (by omega))
      (by simpa [h7_mem, hRd8] using hRd32Eq 8 (by omega))
      (by simpa [h7_mem, hRd12] using hRd32Eq 12 (by omega)) (fun k hk1 hk2 => by
        have hkOut : k < P.L.bundle.shmLayout.outBytes := by rw [hOutEq]; exact hk2
        have hHdr16 : LLM_SHM_HEADER_BYTES = 16 := rfl
        rw [hShmUnchResp k hkOut, h7_mem, hOut16 _ (fun j hj => bv64_add_ne_of_lt (by omega) (by omega) (by omega))]
        exact hShmZero3 k hkOut)
  exact hcont sFin hFr hFpc ((h7_mem ▸ hf47).trans (h7a_mem ▸ hfResp))
    hShmBytes hRespFin
    (fun a haResp haShm => by rw [hOutResp a haResp, h7a_mem, h7_mem, hOut16 a haShm])
    (hosFin.trans (by rw [hs7a, hs7]; rfl)) (hdevFin.trans (by rw [hs7a, hs7]))
    (fun r hr1 hr2 => by
      rw [hFreg r (dec_reg_ne_of_lt hr1 (k := 12) (by omega) (by omega)), hs7a]
      simp only [setPC_readReg64, readReg64_writeReg64_gpr,
        beq_false_of_ne (show r ≠ 31#5 from fun h => by subst h; simp at hr2),
        beq_false_of_ne (dec_reg_ne_of_lt hr1 (k := 10) (by omega) (by omega)), Bool.false_eq_true, ↓reduceIte]
      exact h7_reg r hr1 hr2)

/-- `dec_item_nan` (`pcAt 446..475`): zeroes `kvSlot`, resets `slotPos[kvSlot] := 0`,
    writes `STATUS_NAN_RESET` header (`[1, 0, stage, off]`) to `SHM_SLOT[kvSlot]`,
    and stores `TOKEN_INVALID (0xFFFFFFFF)` into `respBuf[20 + 4 * itemIdx]`. -/
theorem dec_item_nan_run {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {wBase shmBase : BitVec 64} {slotIdx itemIdx : Nat} {stage off : UInt32}
    {s : VaneState} {tr : List VaneEffect}
    (hs : slotIdx < spec.maxSlots)
    (hItemLt : itemIdx < spec.maxSlots)
    (hrun : s.cpu.status = .Running)
    (hpc : s.cpu.pc = pcAt 446)
    (hmem : LlmMemOk P.L ctx s.cpu.mem)
    (hshm : LlmShmMappedOk P.L s.cpu.mem wBase srv.bundleBytes.size shmBase P.L.bundle.shmLayout.totalSize)
    (hReqSlot : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx)) = BitVec.ofNat 32 slotIdx)
    (hx1 : (s.cpu.readReg64 .x1).truncate 32 = stage.toBitVec)
    (hx2 : (s.cpu.readReg64 .x2).truncate 32 = off.toBitVec)
    (hx19 : s.cpu.readReg64 (.gpr 19#5) = BitVec.ofNat 64 LLM_CFG_VADDR)
    (hx24 : s.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 itemIdx)
    (hx28 : s.cpu.readReg64 (.gpr 28#5) = shmBase)
    (hcont : ∀ s',
      s'.cpu.status = .Running →
      s'.cpu.pc = pcAt 475 →
      MemFramePreserved s.cpu.mem s'.cpu.mem →
      LlmSlotMatchesMem P.L s'.cpu.mem slotIdx { initLlmKvSlotState spec with lastTopK := some (.nanReset stage off) } →
      s'.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset))
        P.L.bundle.shmLayout.outBytes = encodeSlotTopKBytes spec.topK (.nanReset stage off) →
      s'.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx)) = TOKEN_INVALID.toBitVec →
      (∀ a,
        (∀ off' < P.L.bundle.bss.kvSlotStride,
          a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off')) →
        (∀ k < 8, a ≠ llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx + k)) →
        (∀ k < 4, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx + k)) →
        (∀ k < P.L.bundle.shmLayout.outBytes,
          a ≠ shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset + k)) →
        s'.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      s'.cpu.os = s.cpu.os →
      s'.dev = s.dev →
      (∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r)) →
      VaneServerStepReachesTrace .h17 done s' tr) :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hOrd := llmBss_chain_order P.L
  have hRespGe := P.L.bssBounds.respBuf_ge
  have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hSlotFit := llmBss_kvSlot_fit P.L hs
  have hShmOutFit := dec_shmOutFit_of_slot P hs
  have hShmEq : P.L.bundle.shmLayout = llmShmSlotLayout spec.maxSlots spec.topK := by
    rw [← P.L.shmLayout_eq]; exact P.shmEqSpec
  have hOutGe16 : 16 ≤ P.L.bundle.shmLayout.outBytes := by
    rw [hShmEq]; unfold llmShmSlotLayout; dsimp only
    exact Nat.le_trans (by unfold LLM_SHM_HEADER_BYTES; omega) (alignUp64_ge _)
  refine dec_item_nan_zero_kv hs hItemLt hrun hpc hmem hReqSlot hx19 hx24 ?_
  intro s1 h1r h1pc hf1 hKvZero1 hOut1 hos1 hdev1 h1_x16 h1_x17 h1_x18 h1reg
  have h1mem := llmMemOk_of_frame hmem hf1
  have h1shm := llmShmMappedOk_of_frame hshm hf1
  refine dec_item_nan_zero_shm hs h1r h1pc h1mem h1shm h1_x17
    (by rw [h1reg 19#5 (by decide) (by decide), hx19])
    (by rw [h1reg 28#5 (by decide) (by decide), hx28]) ?_
  intro s3 h3r h3pc hf3 hPos3 hShmZero3 hOut3 hos3 hdev3 h3_x16 h3_x17 h3_x18 h3reg
  have h3mem := llmMemOk_of_frame h1mem hf3
  have h3shm := llmShmMappedOk_of_frame h1shm hf3
  refine dec_item_nan_write_hdr hs hItemLt h3r h3pc h3mem h3shm hShmZero3
    (by rw [h3_x16, h1_x16, hx1]) h3_x17 (by rw [h3_x18, h1_x18, hx2])
    (by rw [h3reg 19#5 (by decide) (by decide), h1reg 19#5 (by decide) (by decide), hx19])
    (by rw [h3reg 24#5 (by decide) (by decide), h1reg 24#5 (by decide) (by decide), hx24]) ?_
  intro sFin hFr hFpc hfFin hShmFin hRespFin hOutFin hosFin hdevFin hFreg
  have hOutAll : ∀ a,
      (∀ off' < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off')) →
      (∀ k < 8, a ≠ llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx + k)) →
      (∀ k < 4, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx + k)) →
      (∀ k < P.L.bundle.shmLayout.outBytes,
        a ≠ shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset + k)) →
      sFin.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a haKv haPos haResp haShm => by
    rw [hOutFin a haResp (fun k hk => by rw [bv64_add_ofNat_eq]; exact haShm k (by omega)),
        hOut3 a haPos (fun k hk => by rw [bv64_add_ofNat_eq]; exact haShm k hk),
        hOut1 a haKv]
  have hSlotInit : LlmSlotMatchesMem P.L sFin.cpu.mem slotIdx (initLlmKvSlotState spec) := by
    refine llmSlotMatchesMem_init P hs ?_ ?_
    · rw [← hPos3]
      refine read64_eq_of_read8 fun k hk => ?_
      rw [llmBssAddr_add]
      exact hOutFin _ (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
        (fun j hj => by rw [bv64_add_ofNat_eq]; exact llmBss_addr_ne_shm hshm (by omega) (by omega))
    · intro o ho
      rw [← hKvZero1 o ho]
      rw [hOutFin _ (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            (fun j hj => by rw [bv64_add_ofNat_eq]; exact llmBss_addr_ne_shm hshm (by omega) (by omega))]
      exact hOut3 _ (fun j hj => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
        (fun j hj => by rw [bv64_add_ofNat_eq]; exact llmBss_addr_ne_shm hshm (by omega) (by omega))
  exact hcont sFin hFr hFpc (hf1.trans (hf3.trans hfFin)) { hSlotInit with }
    hShmFin hRespFin hOutAll ((hosFin.trans hos3).trans hos1) ((hdevFin.trans hdev3).trans hdev1)
    (fun r hr1 hr2 => (hFreg r hr1 hr2).trans ((h3reg r hr1 hr2).trans (h1reg r hr1 hr2)))

theorem dec_item_mkInvAfter {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {σ : LlmServerState} {s s' : VaneState}
    {wBase shmBase : BitVec 64} {slotIdx itemIdx batchCount : Nat} {slot' : LlmKvSlotState}
    (hItemLt : itemIdx < batchCount) (hBatchLe : batchCount ≤ spec.maxSlots)
    (hSlotLt : slotIdx < spec.maxSlots)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hrun' : s'.cpu.status = .Running)
    (hf' : MemFramePreserved s.cpu.mem s'.cpu.mem)
    (hos' : s'.cpu.os = s.cpu.os) (hdev' : s'.dev = s.dev)
    (hregs' : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      s'.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hUnch' : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ k < 8, a ≠ llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx + k)) →
      (∀ k < 4, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx + k)) →
      (∀ off, P.L.bundle.bss.topKBufOff ≤ off → off < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off) →
      (∀ off < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + off)) →
      (∀ k < P.L.bundle.shmLayout.outBytes,
        a ≠ shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset + k)) →
      s'.cpu.mem.read8 a = s.cpu.mem.read8 a)
    (hSlotMatch' : LlmSlotMatchesMem P.L s'.cpu.mem slotIdx slot') :
    LlmExecInv P ctx (σ.setSlot slotIdx slot') s' P.L.bundle.numProgs wBase shmBase := by
  have hOrd := llmBss_chain_order P.L; have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hRespGe := P.L.bssBounds.respBuf_ge; have hSlotFit := llmBss_kvSlot_fit P.L hSlotLt
  have hshm := hinv.shmMapped; have hShmFit' := dec_shmOutFit_of_slot P hSlotLt
  have hUnchBss : ∀ off, off < P.L.seg1MemSz →
      (off < P.L.bundle.bss.loadArgsOff + 320 ∨ P.L.bundle.bss.loadArgsOff + 400 ≤ off) →
      (off < P.L.bundle.bss.slotPosOff + 8 * slotIdx ∨ P.L.bundle.bss.slotPosOff + 8 * slotIdx + 8 ≤ off) →
      (off < P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx ∨ P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx + 4 ≤ off) →
      (off < P.L.bundle.bss.topKBufOff ∨ P.L.bundle.bss.kvBaseOff ≤ off) →
      (off < P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride ∨
       P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + P.L.bundle.bss.kvSlotStride ≤ off) →
      s'.cpu.mem.read8 (llmBssAddr P.L off) = s.cpu.mem.read8 (llmBssAddr P.L off) :=
    fun off hlt h1 h2 h3 h4 h5 =>
      hUnch' _ (fun b hb => llmBss_addr_ne_of_lt P.L hlt (by omega) (by omega))
        (fun b hb => llmBss_addr_ne_of_lt P.L hlt (by omega) (by omega))
        (fun b hb => llmBss_addr_ne_of_lt P.L hlt (by omega) (by omega))
        (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L hlt (by omega) (by omega))
        (fun o ho => llmBss_addr_ne_of_lt P.L hlt (by omega) (by omega))
        (fun b hb => llmBss_addr_ne_shm hshm hlt (by omega))
  exact llmExecInv_setSlot_of_frame hSlotLt hinv hrun' hf' (by rw [hos']) (by rw [hdev']) hregs'
    (fun j hj k hk => hUnchBss _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun other hOther heq k hk => hUnchBss _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    (fun other hOther heq o ho => by
      have hOFit := llmBss_kvSlot_fit P.L hOther
      exact hUnch' _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
        (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
        (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
        (fun off ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
        (fun off ho' => llmBss_kvSlot_ne_other P.L hOther hSlotLt heq ho ho')
        (fun b hb => llmBss_addr_ne_shm hshm (by omega) (by omega)))
    hSlotMatch'

theorem dec_item_post_frames {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {m mFin : Arm64.Memory} {wBase shmBase : BitVec 64} {slotIdx itemIdx batchCount : Nat}
    (hItemLt : itemIdx < batchCount) (hBatchLe : batchCount ≤ spec.maxSlots)
    (hSlotLt : slotIdx < spec.maxSlots)
    (hshm : LlmShmMappedOk P.L m wBase srv.bundleBytes.size shmBase P.L.bundle.shmLayout.totalSize)
    (hUnchTot : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ k < 8, a ≠ llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx + k)) →
      (∀ k < 4, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx + k)) →
      (∀ o, P.L.bundle.bss.topKBufOff ≤ o → o < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L o) →
      (∀ o < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + o)) →
      (∀ k < P.L.bundle.shmLayout.outBytes,
        a ≠ shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset + k)) →
      mFin.read8 a = m.read8 a) :
    (∀ shmOff < P.L.bundle.shmLayout.totalSize,
      (∀ k < P.L.bundle.shmLayout.outBytes,
        shmOff ≠ slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset + k) →
      mFin.read8 (shmBase + BitVec.ofNat 64 shmOff) = m.read8 (shmBase + BitVec.ofNat 64 shmOff)) ∧
    (∀ off, P.L.bundle.bss.reqBufOff ≤ off → off < P.L.bundle.bss.respBufOff →
      mFin.read8 (llmBssAddr P.L off) = m.read8 (llmBssAddr P.L off)) ∧
    (∀ k < itemIdx,
      mFin.read32 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * k)) =
      m.read32 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * k))) := by
  have hOrd := llmBss_chain_order P.L; have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hRespGe := P.L.bssBounds.respBuf_ge; have hSlotFit := llmBss_kvSlot_fit P.L hSlotLt
  have hShmFit := dec_shmOutFit_of_slot P hSlotLt; have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl; have hVa := hshm.vaLimit
  have hBssLow : ∀ off, P.L.bundle.bss.reqBufOff ≤ off → off < P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx →
      mFin.read8 (llmBssAddr P.L off) = m.read8 (llmBssAddr P.L off) := fun off h1 h2 =>
    hUnchTot _ (fun k hk => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun k hk => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun k hk => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun o' ho'1 ho'2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun o' ho' => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      (fun k hk => llmBss_addr_ne_shm hshm (by omega) (by omega))
  refine ⟨fun shmOff hShmOff hNotOut =>
      hUnchTot _ (fun k hk => (llmBss_addr_ne_shm hshm (by omega) hShmOff).symm)
        (fun k hk => (llmBss_addr_ne_shm hshm (by omega) hShmOff).symm)
        (fun k hk => (llmBss_addr_ne_shm hshm (by omega) hShmOff).symm)
        (fun o ho1 ho2 => (llmBss_addr_ne_shm hshm (by omega) hShmOff).symm)
        (fun o ho => (llmBss_addr_ne_shm hshm (by omega) hShmOff).symm)
        (fun k hk => bv64_add_ne_of_lt (by omega) (by omega) (hNotOut k hk)),
    fun o ho1 ho2 => hBssLow o ho1 (by omega),
    fun k hk => read32_eq_of_read8 fun b hb => by rw [llmBssAddr_add]; exact hBssLow _ (by omega) (by omega)⟩

theorem dec_item_finish_nan {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s sN : VaneState} {tr trN : List VaneEffect}
    {wBase shmBase : BitVec 64} {itemIdx batchCount : Nat} {item : DecodeBatchItem}
    {stage off : UInt32} {execsFin : Nat}
    (hItemLt : itemIdx < batchCount) (hBatchLe : batchCount ≤ spec.maxSlots)
    (hSlotLt : item.kvSlot.toNat < spec.maxSlots)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hx24 : s.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 itemIdx)
    (hx25 : s.cpu.readReg64 (.gpr 25#5) = BitVec.ofNat 64 batchCount)
    (hItemSlot : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx)) = item.kvSlot.toBitVec)
    (hRunN : runDecodeOneToken spec srv.execCounts (σ.slots[item.kvSlot.toNat]'(hinv.slotsSize.symm ▸ hSlotLt))
      item.pos.toNat item.token.toNat ((item.flags &&& DECODE_FLAG_NO_LOGITS) != 0) =
      some ({ initLlmKvSlotState spec with lastTopK := some (.nanReset stage off) }, TOKEN_INVALID, execsFin))
    (hNr : sN.cpu.status = .Running) (hNpc : sN.cpu.pc = pcAt 446)
    (hfN : MemFramePreserved s.cpu.mem sN.cpu.mem)
    (hUnchN : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ off', P.L.bundle.bss.topKBufOff ≤ off' → off' < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L off') →
      (∀ off' < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + item.kvSlot.toNat * P.L.bundle.bss.kvSlotStride + off')) →
      sN.cpu.mem.read8 a = s.cpu.mem.read8 a)
    (hosN : sN.cpu.os = s.cpu.os) (hdevN : sN.dev = s.dev)
    (hExN : accelExecCount trN = accelExecCount tr + execsFin)
    (hOpN : aneOpenCount trN = aneOpenCount tr)
    (hLdN : aneLoadCount trN = aneLoadCount tr)
    (hClN : aneCloseCount trN = aneCloseCount tr)
    (hx1N : (sN.cpu.readReg64 .x1).truncate 32 = stage.toBitVec)
    (hx2N : (sN.cpu.readReg64 .x2).truncate 32 = off.toBitVec)
    (hNreg : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 26#5 → r ≠ 27#5 →
      sN.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hcont : ∀ slot' outTok stepExecs s' tr',
      let slotIdx := item.kvSlot.toNat
      let noLogits := (item.flags &&& DECODE_FLAG_NO_LOGITS) != 0
      runDecodeOneToken spec srv.execCounts (σ.slots[slotIdx]'(hinv.slotsSize.symm ▸ hSlotLt))
        item.pos.toNat item.token.toNat noLogits = some (slot', outTok, stepExecs) →
      LlmExecInv P ctx (σ.setSlot slotIdx slot') s' P.L.bundle.numProgs wBase shmBase →
      s'.cpu.pc = pcAt 475 →
      s'.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 itemIdx →
      s'.cpu.readReg64 (.gpr 25#5) = BitVec.ofNat 64 batchCount →
      s'.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx)) = outTok.toBitVec →
      (match slot'.lastTopK with
       | some out =>
         if !noLogits ∨ outTok = TOKEN_INVALID then
           s'.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset))
             P.L.bundle.shmLayout.outBytes = encodeSlotTopKBytes spec.topK out
         else True
       | none => True) →
      (if noLogits ∧ outTok ≠ TOKEN_INVALID then
        ∀ shmOff < P.L.bundle.shmLayout.totalSize,
          s'.cpu.mem.read8 (shmBase + BitVec.ofNat 64 shmOff) = s.cpu.mem.read8 (shmBase + BitVec.ofNat 64 shmOff)
       else
        ∀ shmOff < P.L.bundle.shmLayout.totalSize,
          (∀ k < P.L.bundle.shmLayout.outBytes,
            shmOff ≠ slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset + k) →
          s'.cpu.mem.read8 (shmBase + BitVec.ofNat 64 shmOff) = s.cpu.mem.read8 (shmBase + BitVec.ofNat 64 shmOff)) →
      (∀ off, P.L.bundle.bss.reqBufOff ≤ off → off < P.L.bundle.bss.respBufOff →
        s'.cpu.mem.read8 (llmBssAddr P.L off) = s.cpu.mem.read8 (llmBssAddr P.L off)) →
      (∀ k < itemIdx,
        s'.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * k)) =
        s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * k))) →
      s'.cpu.os = s.cpu.os → s'.dev = s.dev →
      accelExecCount tr' = accelExecCount tr + stepExecs →
      aneOpenCount tr' = aneOpenCount tr →
      aneLoadCount tr' = aneLoadCount tr →
      aneCloseCount tr' = aneCloseCount tr →
      VaneServerStepReachesTrace .h17 done s' tr') :
    VaneServerStepReachesTrace .h17 done sN trN := by
  let slotIdx := item.kvSlot.toNat
  have hOrd := llmBss_chain_order P.L
  have hReqGe := P.L.bssBounds.reqBuf_ge_decode
  have hSlotFit := llmBss_kvSlot_fit P.L hSlotLt
  have hNslot : sN.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * itemIdx)) =
      BitVec.ofNat 32 slotIdx := by
    rw [read32_eq_of_read8 (m2 := s.cpu.mem) (fun k hk => by
          rw [llmBssAddr_add]
          exact hUnchN _ (fun b hb => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            (fun o ho1 ho2 => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
            (fun o ho => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))), hItemSlot]
    apply BitVec.eq_of_toNat_eq; simp [slotIdx]
  refine dec_item_nan_run (P := P) (ctx := ctx) (wBase := wBase) (shmBase := shmBase)
    (slotIdx := slotIdx) (itemIdx := itemIdx) (stage := stage) (off := off)
    hSlotLt (by omega) hNr hNpc (llmMemOk_of_frame hinv.memOk hfN) (llmShmMappedOk_of_frame hinv.shmMapped hfN)
    hNslot hx1N hx2N
    (by rw [hNreg 19#5 (by decide) (by decide) (by decide) (by decide), hinv.x19_eq])
    (by rw [hNreg 24#5 (by decide) (by decide) (by decide) (by decide), hx24])
    (by rw [hNreg 28#5 (by decide) (by decide) (by decide) (by decide), hinv.x28_eq]) ?_
  intro sFin hFr hFpc hfFin hSlotFin hShmFin hRespFin hUnchFin hosFin hdevFin hFreg
  have hUnchTot : ∀ a,
      (∀ k < 80, a ≠ llmBssAddr P.L (P.L.bundle.bss.loadArgsOff + 320 + k)) →
      (∀ k < 8, a ≠ llmBssAddr P.L (P.L.bundle.bss.slotPosOff + 8 * slotIdx + k)) →
      (∀ k < 4, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * itemIdx + k)) →
      (∀ o, P.L.bundle.bss.topKBufOff ≤ o → o < P.L.bundle.bss.kvBaseOff → a ≠ llmBssAddr P.L o) →
      (∀ o < P.L.bundle.bss.kvSlotStride,
        a ≠ llmBssAddr P.L (P.L.bundle.bss.kvBaseOff + slotIdx * P.L.bundle.bss.kvSlotStride + o)) →
      (∀ k < P.L.bundle.shmLayout.outBytes,
        a ≠ shmBase + BitVec.ofNat 64 (slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset + k)) →
      sFin.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a haLA haPos haResp haTop haKv haShm => by
    rw [hUnchFin a haKv haPos haResp haShm, hUnchN a haLA haTop haKv]
  have hInvFin := dec_item_mkInvAfter hItemLt hBatchLe hSlotLt hinv
    hFr (hfN.trans hfFin) (hosFin.trans hosN) (hdevFin.trans hdevN)
    (fun r hr => by
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact (hFreg _ (by decide) (by decide)).trans (hNreg _ (by decide) (by decide) (by decide) (by decide)))
    hUnchTot hSlotFin
  obtain ⟨hShmUnch, hReqUnch, hRespUnch⟩ := dec_item_post_frames hItemLt hBatchLe hSlotLt hinv.shmMapped hUnchTot
  refine hcont _ TOKEN_INVALID execsFin sFin trN hRunN hInvFin hFpc
    (by rw [hFreg 24#5 (by decide) (by decide), hNreg 24#5 (by decide) (by decide) (by decide) (by decide), hx24])
    (by rw [hFreg 25#5 (by decide) (by decide), hNreg 25#5 (by decide) (by decide) (by decide) (by decide), hx25])
    hRespFin (by simpa [slotIdx] using hShmFin)
    (by simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]; exact hShmUnch)
    hReqUnch hRespUnch (hosFin.trans hosN) (hdevFin.trans hdevN) hExN hOpN hLdN hClN

end Vane.Proofs.Elf.LlmDecodeItem
