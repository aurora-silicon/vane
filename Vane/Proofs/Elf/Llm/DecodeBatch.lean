module

public import Vane.Proofs.Elf.Llm.Inv
import all Vane.Proofs.Elf.Llm.StepRules
import Vane.Proofs.Elf.Llm.DecodeCoreHelpers
import Vane.Proofs.Elf.Llm.DecodeItem
import Vane.Proofs.Elf.Server.Inv
import Vane.Proofs.Elf.Llm.DecodeBatchValidate

public section

/-!
# `TAG_DECODE_BATCH` Body Proof (`Vane.Proofs.Elf.LlmDecodeBatch`)

Proves `llm_handle_decode_body_spec` (`pcAt 292..488` → `489` / `491` / `502`): the two upfront
validation passes live in `LlmDecodeBatchValidate`; here the sequential execution loop
(`341..476`) invokes `LlmDecodeItem.llm_decode_item_spec` across pairwise-distinct slots and
the `TAG_DECODE_TOKENS` header builder (`477..488` → `502`) proves the exact wire encoding
and `llmServerShmPost`.
-/
namespace Vane.Proofs.Elf.LlmDecodeBatch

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
open Vane.Proofs.Elf.ServerInv
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmTopKProps
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmInv
open Vane.Proofs.Elf.LlmDecodeCore
open Vane.Proofs.Elf.LlmDecodeItem

-- ============================================================================
-- 4. Sequential Per-Item Execution Loop (`dec_item_loop`: `342..476` → `477`)
-- ============================================================================

private theorem decodeBatchItemsPosOk_getElem {spec : LlmModelSpec} {σ : LlmServerState}
    {items : List DecodeBatchItem} (hOk : decodeBatchItemsPosOk spec σ items = true)
    (i : Nat) (hi : i < items.length) :
    ∃ slot, σ.getSlot? (items[i]'hi).kvSlot.toNat = some slot ∧
      (items[i]'hi).pos.toNat = slot.pos ∧
      (items[i]'hi).pos.toNat < spec.ctxLen ∧
      (items[i]'hi).token.toNat < spec.vocabSize ∧
      ((items[i]'hi).flags &&& ~~~DECODE_FLAG_NO_LOGITS) = 0 := by
  induction items generalizing i with
  | nil => simp at hi
  | cons it rest ih =>
    unfold decodeBatchItemsPosOk at hOk
    cases hGet : σ.getSlot? it.kvSlot.toNat with
    | none => rw [hGet] at hOk; cases hOk
    | some sl =>
      rw [hGet] at hOk
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hOk
      cases i with
      | zero => exact ⟨sl, hGet, hOk.1.1.1.1, hOk.1.1.1.2, hOk.1.1.2, hOk.1.2⟩
      | succ k => exact ih hOk.2 k (by simpa using hi)

private theorem runDecodeOneToken_lastTopK_some {spec : LlmModelSpec} {ec : LlmExecPlanCounts}
    {slot slot' : LlmKvSlotState} {pos token stepExecs : Nat} {noLogits : Bool} {outTok : UInt32}
    (hDecRun : runDecodeOneToken spec ec slot pos token noLogits = some (slot', outTok, stepExecs))
    (hNeedWrite : (!noLogits) = true ∨ outTok = TOKEN_INVALID) :
    ∃ out, slot'.lastTopK = some out := by
  unfold runDecodeOneToken at hDecRun; dsimp only at hDecRun
  cases hD : runDecodeChunksAux spec ec
      (packRoPEDecode spec.cosTable spec.sinTable pos spec.headDim).1
      (packRoPEDecode spec.cosTable spec.sinTable pos spec.headDim).2
      (fillDecodeMask pos spec.ctxLen spec.maskFP16) pos 0
      (packEmbedDecode spec.embedTable spec.hiddenSize token)
      slot.kCache slot.vCache 0 with
  | none => rw [hD] at hDecRun; cases hDecRun
  | some res =>
    rw [hD] at hDecRun
    cases res with
    | nanFault st off ex =>
      simp only [Option.some.injEq, Prod.mk.injEq] at hDecRun
      rcases hDecRun with ⟨rfl, _, _⟩; exact ⟨_, rfl⟩
    | ok xH kC vC ex =>
      dsimp only at hDecRun
      cases noLogits with
      | true =>
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hDecRun
        rcases hDecRun with ⟨_, hTok0, _⟩
        rcases hNeedWrite with hNLf | hT
        · cases hNLf
        · rw [← hTok0] at hT; exact absurd hT (by decide)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hDecRun
        have hNormSome : ∀ xN ex1,
            (match runLmHeadChunksAux spec ec xN 0 (initTopKAcc spec.topK) ex1 with
             | none => none
             | some (.nanFault st2 off2 ex2) =>
               some ({ initLlmKvSlotState spec with lastTopK := some (.nanReset st2 off2) }, TOKEN_INVALID, ex2)
             | some (.ok es ex2) =>
               let topTok := match es[0]? with | some e => e.tokenId | none => (0 : UInt32)
               some ({ pos := pos + 1, kCache := kC, vCache := vC, lastTopK := some (.ok es) }, topTok, ex2)) =
            some (slot', outTok, stepExecs) → ∃ out, slot'.lastTopK = some out := fun xN ex1 hM => by
          cases hLm : runLmHeadChunksAux spec ec xN 0 (initTopKAcc spec.topK) ex1 with
          | none => rw [hLm] at hM; cases hM
          | some lmR =>
            rw [hLm] at hM
            cases lmR with
            | ok es ex2 =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hM
              rcases hM with ⟨rfl, _, _⟩; exact ⟨_, rfl⟩
            | nanFault st2 off2 ex2 =>
              simp only [Option.some.injEq, Prod.mk.injEq] at hM
              rcases hM with ⟨rfl, _, _⟩; exact ⟨_, rfl⟩
        split at hDecRun
        · cases hDecRun
        · simp only [Option.some.injEq, Prod.mk.injEq] at hDecRun
          rcases hDecRun with ⟨rfl, _, _⟩; exact ⟨_, rfl⟩
        · exact hNormSome _ _ hDecRun

private theorem dec_item_loop_shm_unch_other {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {m m1 : Arm64.Memory} {shmBase : BitVec 64} {slotIdx : Nat} {noLogits : Bool} {outTok : UInt32}
    (h1_shmUnch : if noLogits ∧ outTok ≠ TOKEN_INVALID then
        ∀ shmOff < P.L.bundle.shmLayout.totalSize,
          m1.read8 (shmBase + BitVec.ofNat 64 shmOff) = m.read8 (shmBase + BitVec.ofNat 64 shmOff)
      else
        ∀ shmOff < P.L.bundle.shmLayout.totalSize,
          (∀ k < P.L.bundle.shmLayout.outBytes,
            shmOff ≠ slotIdx * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset + k) →
          m1.read8 (shmBase + BitVec.ofNat 64 shmOff) = m.read8 (shmBase + BitVec.ofNat 64 shmOff))
    {j : Nat} (hj : j < spec.maxSlots) (hne : j ≠ slotIdx)
    {off : Nat} (hoff : off < P.L.bundle.shmLayout.slotStride) :
    m1.read8 (shmBase + BitVec.ofNat 64 (j * P.L.bundle.shmLayout.slotStride + off)) =
      m.read8 (shmBase + BitVec.ofNat 64 (j * P.L.bundle.shmLayout.slotStride + off)) := by
  have hShmWf : shmSlotLayoutWellFormed P.L.bundle.shmLayout := P.L.shmLayout_eq ▸ P.shmWf
  have hTotLe : P.L.bundle.shmLayout.numSlots * P.L.bundle.shmLayout.slotStride ≤ P.L.bundle.shmLayout.totalSize :=
    hShmWf.2.2.2.2.2.2.1
  have hNumSlots : P.L.bundle.shmLayout.numSlots = spec.maxSlots := by rw [← P.L.shmLayout_eq, P.shmEqSpec]; rfl
  rw [hNumSlots] at hTotLe
  have hjFit : j * P.L.bundle.shmLayout.slotStride + off < P.L.bundle.shmLayout.totalSize := by
    have h1 : (j + 1) * P.L.bundle.shmLayout.slotStride ≤ spec.maxSlots * P.L.bundle.shmLayout.slotStride :=
      Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul] at h1; omega
  split at h1_shmUnch
  · exact h1_shmUnch _ hjFit
  · refine h1_shmUnch _ hjFit fun k hk => ?_
    have hOutLe := hShmWf.2.2.2.2.2.1
    by_cases hlt : j < slotIdx
    · have h1 : (j + 1) * P.L.bundle.shmLayout.slotStride ≤ slotIdx * P.L.bundle.shmLayout.slotStride :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega
    · have h1 : (slotIdx + 1) * P.L.bundle.shmLayout.slotStride ≤ j * P.L.bundle.shmLayout.slotStride :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1; omega

private theorem dec_item_loop_run {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σStart : LlmServerState} {sStart : VaneState} {wBase shmBase : BitVec 64}
    {items : List DecodeBatchItem}
    (hLenLe : items.length ≤ spec.maxSlots)
    (hSlotsSz0 : σStart.slots.size = spec.maxSlots)
    (hAllSlotsLt : ∀ i (hi : i < items.length), (items[i]'hi).kvSlot.toNat < spec.maxSlots)
    (hDist : ∀ i j (hi : i < items.length) (hj : j < items.length),
      i < j → (items[i]'hi).kvSlot ≠ (items[j]'hj).kvSlot)
    (hPosOk : decodeBatchItemsPosOk spec σStart items = true)
    (rem : Nat) :
    ∀ {idx : Nat} {σCur : LlmServerState} {toksRev : List UInt32} {execsAcc : Nat}
      {s : VaneState} {tr : List VaneEffect},
      idx + rem = items.length →
      (hTokLen : toksRev.length = idx) →
      (hinv : LlmExecInv P ctx σCur s P.L.bundle.numProgs wBase shmBase) →
      (∀ k (hk : k < items.length), idx ≤ k →
        σCur.slots[(items[k]'hk).kvSlot.toNat]'(hinv.slotsSize.symm ▸ hAllSlotsLt k hk) =
        σStart.slots[(items[k]'hk).kvSlot.toNat]'(hSlotsSz0.symm ▸ hAllSlotsLt k hk)) →
      s.cpu.pc = pcAt 342 →
      s.cpu.readReg64 (.gpr 24#5) = BitVec.ofNat 64 idx →
      s.cpu.readReg64 (.gpr 25#5) = BitVec.ofNat 64 items.length →
      (∀ i (hi : i < items.length),
        s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i)) = (items[i]'hi).kvSlot.toBitVec ∧
        s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 4)) = (items[i]'hi).pos.toBitVec ∧
        s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 8)) = (items[i]'hi).token.toBitVec ∧
        s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 12)) = (items[i]'hi).flags.toBitVec) →
      (∀ k (hk : k < idx),
        s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * k)) =
          (toksRev.reverse[k]'(by simp [hTokLen, hk])).toBitVec) →
      (∀ p ∈ (items.take idx).zip toksRev.reverse,
        ((p.1.flags &&& DECODE_FLAG_NO_LOGITS) == 0 || p.2 == TOKEN_INVALID) = true →
        ∃ slot' out,
          σCur.getSlot? p.1.kvSlot.toNat = some slot' ∧
          slot'.lastTopK = some out ∧
          s.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (p.1.kvSlot.toNat * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset))
            P.L.bundle.shmLayout.outBytes = encodeSlotTopKBytes spec.topK out) →
      (∀ j < spec.maxSlots,
        j ∉ ((items.take idx).zip toksRev.reverse).filterMap (fun (item, tok) =>
              if (item.flags &&& DECODE_FLAG_NO_LOGITS) == 0 || tok == TOKEN_INVALID then some item.kvSlot.toNat else none) →
        ∀ off < P.L.bundle.shmLayout.slotStride,
          s.cpu.mem.read8 (shmBase + BitVec.ofNat 64 (j * P.L.bundle.shmLayout.slotStride + off)) =
            sStart.cpu.mem.read8 (shmBase + BitVec.ofNat 64 (j * P.L.bundle.shmLayout.slotStride + off))) →
      (∀ σFin toksFin execsFin s' tr',
        runDecodeBatchItemsAux spec srv.execCounts σCur toksRev execsAcc (items.drop idx) =
          some (σFin, toksFin, execsFin) →
        (hFinLen : toksFin.length = items.length) →
        LlmExecInv P ctx σFin s' P.L.bundle.numProgs wBase shmBase →
        s'.cpu.pc = pcAt 477 →
        s'.cpu.readReg64 (.gpr 25#5) = BitVec.ofNat 64 items.length →
        (∀ off, P.L.bundle.bss.reqBufOff ≤ off → off < P.L.bundle.bss.respBufOff →
          s'.cpu.mem.read8 (llmBssAddr P.L off) = s.cpu.mem.read8 (llmBssAddr P.L off)) →
        (∀ k (hk : k < items.length),
          s'.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * k)) =
            (toksFin[k]'(hFinLen.symm ▸ hk)).toBitVec) →
        (∀ p ∈ items.zip toksFin,
          ((p.1.flags &&& DECODE_FLAG_NO_LOGITS) == 0 || p.2 == TOKEN_INVALID) = true →
          ∃ slot' out,
            σFin.getSlot? p.1.kvSlot.toNat = some slot' ∧
            slot'.lastTopK = some out ∧
            s'.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (p.1.kvSlot.toNat * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset))
              P.L.bundle.shmLayout.outBytes = encodeSlotTopKBytes spec.topK out) →
        (∀ j < spec.maxSlots,
          j ∉ (items.zip toksFin).filterMap (fun (item, tok) =>
                if (item.flags &&& DECODE_FLAG_NO_LOGITS) == 0 || tok == TOKEN_INVALID then some item.kvSlot.toNat else none) →
          ∀ off < P.L.bundle.shmLayout.slotStride,
            s'.cpu.mem.read8 (shmBase + BitVec.ofNat 64 (j * P.L.bundle.shmLayout.slotStride + off)) =
              sStart.cpu.mem.read8 (shmBase + BitVec.ofNat 64 (j * P.L.bundle.shmLayout.slotStride + off))) →
        s'.cpu.os = s.cpu.os →
        s'.dev = s.dev →
        accelExecCount tr' + execsAcc = accelExecCount tr + execsFin →
        aneOpenCount tr' = aneOpenCount tr →
        aneLoadCount tr' = aneLoadCount tr →
        aneCloseCount tr' = aneCloseCount tr →
        VaneServerStepReachesTrace .h17 done s' tr') →
      VaneServerStepReachesTrace .h17 done s tr := by
  have hOrd := llmBss_chain_order P.L
  have hReqGe := P.L.bssBounds.reqBuf_ge_decode
  have hShmWf : shmSlotLayoutWellFormed P.L.bundle.shmLayout := P.L.shmLayout_eq ▸ P.shmWf
  induction rem with
  | zero =>
    intro idx σCur toksRev execsAcc s tr hEq hTokLen hinv _ hpc hx24 hx25 _ hRespToks hWritten hUntouched hcont
    have hIdxEq : idx = items.length := by omega
    subst hIdxEq
    have hDrop : items.drop items.length = [] := List.drop_eq_nil_iff.mpr (Nat.le_refl _)
    have hTake : items.take items.length = items := List.take_of_length_le (Nat.le_refl _)
    have hCondT : ConditionHolds .CS
        (AddWithCarry64 (BitVec.ofNat 64 items.length) (~~~BitVec.ofNat 64 items.length) true).2 = true := by
      rw [(condHolds_after_cmp64 _ _).2.2.1]; simp
    refine ls_cmpReg 342 (.gpr 24#5) (.gpr 25#5) hinv.running hpc hinv.memOk.codeLoaded ?_
    refine ls_bCond_true 343 477 .CS 0x218#64 (by simp [hinv.running]) rfl hinv.memOk.codeLoaded
      (by simp only [setPC_pstate, setPState_pstate, hx24, hx25]; exact hCondT) ?_
    refine hcont σCur toksRev.reverse execsAcc _ tr
      (by rw [hDrop]; rfl) (by simp [hTokLen])
      (llmExecInv_of_unchanged hinv (by simp [hinv.running]) rfl rfl rfl (fun _ _ => rfl))
      rfl (by simp [hx25]) (fun _ _ _ => rfl)
      hRespToks (by simpa [hTake] using hWritten) (by simpa [hTake] using hUntouched)
      rfl rfl (by omega) rfl rfl rfl
  | succ rem' ih =>
    intro idx σCur toksRev execsAcc s tr hEq hTokLen hinv hRemEq hpc hx24 hx25 hItems hRespToks hWritten hUntouched hcont
    have hIdxLt : idx < items.length := by omega
    let it := items[idx]'hIdxLt
    have hSlotLt : it.kvSlot.toNat < spec.maxSlots := hAllSlotsLt idx hIdxLt
    obtain ⟨sl0, hGetSl0, hPosEq0, hPosLt, hTokLt, hFlagsValid⟩ := decodeBatchItemsPosOk_getElem hPosOk idx hIdxLt
    have hSl0Eq : sl0 = σStart.slots[it.kvSlot.toNat]'(hSlotsSz0.symm ▸ hSlotLt) := by
      unfold LlmServerState.getSlot? at hGetSl0
      rw [Array.getElem?_eq_getElem (hSlotsSz0.symm ▸ hSlotLt), Option.some.injEq] at hGetSl0
      exact hGetSl0.symm
    have hPosEq : it.pos.toNat = (σCur.slots[it.kvSlot.toNat]'(hinv.slotsSize.symm ▸ hSlotLt)).pos := by
      rw [hRemEq idx hIdxLt (Nat.le_refl _), ← hSl0Eq]; exact hPosEq0
    have hItMem := hItems idx hIdxLt
    refine llm_decode_item_spec (P := P) (ctx := ctx) (wBase := wBase) (shmBase := shmBase)
      (itemIdx := idx) (batchCount := items.length) (item := it)
      hIdxLt hLenLe hSlotLt hinv hPosEq hPosLt hTokLt hFlagsValid hpc hx24 hx25
      hItMem.1 hItMem.2.1 hItMem.2.2.1 hItMem.2.2.2 ?_
    intro slot' outTok stepExecs s1 tr1; dsimp only
    intro hDecRun hinv1 hpc1 h1_x24 h1_x25 h1_respAt h1_shmAt h1_shmUnch h1_reqUnch h1_prevResp
      h1os h1dev h1ex h1op h1ld h1cl
    refine ls_addImm 475 (.gpr 24#5) (.gpr 24#5) 1#12 false (BitVec.ofNat 64 (idx + 1))
      hinv1.running hpc1 hinv1.memOk.codeLoaded
      (by simp only [Bool.false_eq_true, ↓reduceIte, h1_x24, show BitVec.zeroExtend 64 1#12 = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat_pack]) ?_
    refine ls_b 476 342 0xfffffffffffffde8#64 (by simp [hinv1.running]) rfl hinv1.memOk.codeLoaded ?_
    apply srv_with_state; intro s2 hs2
    have h2_mem : s2.cpu.mem = s1.cpu.mem := by rw [hs2]; rfl
    have h2_os : s2.cpu.os = s.cpu.os := by rw [hs2]; exact h1os
    have h2_dev : s2.dev = s.dev := by rw [hs2]; exact h1dev
    have hinv2 : LlmExecInv P ctx (σCur.setSlot it.kvSlot.toNat slot') s2 P.L.bundle.numProgs wBase shmBase :=
      llmExecInv_of_unchanged hinv1 (by rw [hs2]; simp [hinv1.running]) h2_mem (by rw [hs2]; rfl) (by rw [hs2])
        (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs2, readReg64_writeReg64_gpr])
    have hItLt : it.kvSlot.toNat < σCur.slots.size := hinv.slotsSize.symm ▸ hSlotLt
    have hSetGet : ∀ k (hk : k < spec.maxSlots), k ≠ it.kvSlot.toNat →
        (σCur.setSlot it.kvSlot.toNat slot').slots[k]'(hinv2.slotsSize.symm ▸ hk) =
        σCur.slots[k]'(hinv.slotsSize.symm ▸ hk) := fun k hk hne => by
      simp only [LlmServerState.setSlot, hItLt, ↓reduceDIte, Array.getElem_set, Ne.symm hne, ↓reduceIte]
    have hSetGetSelf : (σCur.setSlot it.kvSlot.toNat slot').getSlot? it.kvSlot.toNat = some slot' := by
      simp only [LlmServerState.getSlot?, LlmServerState.setSlot, hItLt, ↓reduceDIte]
      rw [Array.getElem?_eq_getElem (by simp [hItLt]), Array.getElem_set_self]
    have hSetGetOther : ∀ k, k ≠ it.kvSlot.toNat →
        (σCur.setSlot it.kvSlot.toNat slot').getSlot? k = σCur.getSlot? k := fun k hne => by
      simp only [LlmServerState.getSlot?, LlmServerState.setSlot, hItLt, ↓reduceDIte]
      by_cases hk : k < σCur.slots.size
      · rw [Array.getElem?_eq_getElem (by simp [hk]), Array.getElem?_eq_getElem hk, Array.getElem_set_ne _ _ (Ne.symm hne)]
      · rw [Array.getElem?_eq_none (by simp; omega), Array.getElem?_eq_none (by omega)]
    have hTakeSucc : (items.take (idx + 1)).zip (outTok :: toksRev).reverse =
        (items.take idx).zip toksRev.reverse ++ [(it, outTok)] := by
      rw [List.take_succ_eq_append_getElem hIdxLt, List.reverse_cons, List.zip_append (by simp [hTokLen]; omega)]; rfl
    have hPrevNeIt : ∀ p ∈ (items.take idx).zip toksRev.reverse, p.1.kvSlot.toNat ≠ it.kvSlot.toNat := by
      intro p hp
      rcases List.getElem_of_mem (List.of_mem_zip hp).1 with ⟨k, hk, hkp⟩
      have hkLt : k < idx := by simp at hk; omega
      have hEqIt : (items[k]'(by omega)) = p.1 := by simpa [List.getElem_take] using hkp
      intro heq; apply hDist k idx (by omega) hIdxLt hkLt
      apply UInt32.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq; rw [hEqIt]; exact heq
    have hDropCons : items.drop idx = it :: items.drop (idx + 1) := List.drop_eq_getElem_cons hIdxLt
    have hGetCurIt : σCur.getSlot? it.kvSlot.toNat = some (σCur.slots[it.kvSlot.toNat]'(hinv.slotsSize.symm ▸ hSlotLt)) := by
      unfold LlmServerState.getSlot?; rw [Array.getElem?_eq_getElem (hinv.slotsSize.symm ▸ hSlotLt)]
    have hStepBatch : runDecodeBatchItemsAux spec srv.execCounts σCur toksRev execsAcc (items.drop idx) =
        runDecodeBatchItemsAux spec srv.execCounts (σCur.setSlot it.kvSlot.toNat slot') (outTok :: toksRev)
          (execsAcc + stepExecs) (items.drop (idx + 1)) := by
      rw [hDropCons, runDecodeBatchItemsAux, hGetCurIt]; dsimp only; rw [hDecRun]
    have h2_items : ∀ i (hi : i < items.length),
        s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i)) = (items[i]'hi).kvSlot.toBitVec ∧
        s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 4)) = (items[i]'hi).pos.toBitVec ∧
        s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 8)) = (items[i]'hi).token.toBitVec ∧
        s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 12)) = (items[i]'hi).flags.toBitVec := by
      have hEq4 : ∀ off, P.L.bundle.bss.reqBufOff ≤ off → off + 4 ≤ P.L.bundle.bss.respBufOff →
          s2.cpu.mem.read32 (llmBssAddr P.L off) = s.cpu.mem.read32 (llmBssAddr P.L off) := fun off h1 h2 =>
        read32_eq_of_read8 fun b hb => by rw [h2_mem, llmBssAddr_add]; exact h1_reqUnch _ (by omega) (by omega)
      intro i hi; have hPrev := hItems i hi
      exact ⟨by rw [hEq4 _ (by omega) (by omega), hPrev.1], by rw [hEq4 _ (by omega) (by omega), hPrev.2.1],
             by rw [hEq4 _ (by omega) (by omega), hPrev.2.2.1], by rw [hEq4 _ (by omega) (by omega), hPrev.2.2.2]⟩
    refine ih (idx := idx + 1) (σCur := σCur.setSlot it.kvSlot.toNat slot') (toksRev := outTok :: toksRev)
      (execsAcc := execsAcc + stepExecs) (s := s2) (tr := tr1) (by omega) (by simp [hTokLen]) hinv2
      (fun k hk hkGe => by
        have hne : (items[k]'hk).kvSlot.toNat ≠ it.kvSlot.toNat := fun heq =>
          hDist idx k hIdxLt hk (by omega) (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq heq.symm))
        rw [hSetGet _ (hAllSlotsLt k hk) hne]; exact hRemEq k hk (by omega))
      (by rw [hs2]; rfl) (by rw [hs2]; simp [readReg64_writeReg64_gpr])
      (by rw [hs2]; simp [readReg64_writeReg64_gpr, h1_x25]) h2_items
      (fun k hk => by
        rw [h2_mem]
        by_cases hki : k = idx
        · subst hki; rw [h1_respAt]; simp [List.reverse_cons, List.getElem_append_right, hTokLen]
        · rw [h1_prevResp k (by omega), hRespToks k (by omega)]
          congr 1; simp only [List.reverse_cons]
          exact (List.getElem_append_left (by simp [hTokLen]; omega)).symm)
      (fun p hp hCond => by
        rw [hTakeSucc, List.mem_append, List.mem_singleton] at hp
        rcases hp with hPrev | rfl
        · rcases hWritten p hPrev hCond with ⟨slP, outP, hGetP, hTopP, hBytesP⟩
          have hne : p.1.kvSlot.toNat ≠ it.kvSlot.toNat := hPrevNeIt p hPrev
          have hOutLe := hShmWf.2.2.2.2.2.1
          have hPLt : p.1.kvSlot.toNat < spec.maxSlots := by
            rcases List.getElem_of_mem (List.of_mem_zip hPrev).1 with ⟨k, hk, hkp⟩
            have : items[k]'(by simp at hk; omega) = p.1 := by simpa [List.getElem_take] using hkp
            rw [← this]; exact hAllSlotsLt k (by simp at hk; omega)
          refine ⟨slP, outP, by rw [hSetGetOther _ hne]; exact hGetP, hTopP, ?_⟩
          rw [h2_mem, ← hBytesP]; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
          intro b hb1 _; have hb : b < P.L.bundle.shmLayout.outBytes := by rw [readBytes_len] at hb1; exact hb1
          rw [readBytes_getElem _ _ _ b hb, readBytes_getElem _ _ _ b hb, bv64_add_ofNat_eq]
          simpa [Nat.add_assoc] using dec_item_loop_shm_unch_other (P := P) h1_shmUnch hPLt hne (by omega : P.L.bundle.shmLayout.outOffset + b < P.L.bundle.shmLayout.slotStride)
        · have hNeedWrite : ((!(it.flags &&& DECODE_FLAG_NO_LOGITS != 0)) = true) ∨ outTok = TOKEN_INVALID := by
            simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true', bne_eq_false_iff_eq] at hCond ⊢; exact hCond
          obtain ⟨out, hOut⟩ := runDecodeOneToken_lastTopK_some hDecRun hNeedWrite
          rw [hOut] at h1_shmAt; simp only [hNeedWrite, ↓reduceIte] at h1_shmAt
          exact ⟨slot', out, hSetGetSelf, hOut, h2_mem ▸ h1_shmAt⟩)
      (fun j hj hNotMem off hoff => by
        rw [hTakeSucc, List.filterMap_append, List.mem_append, not_or] at hNotMem
        have hNotPrev := hNotMem.1; have hNotCur := hNotMem.2
        rw [h2_mem]
        by_cases hjEq : j = it.kvSlot.toNat
        · subst hjEq
          have hNoWrite : (it.flags &&& DECODE_FLAG_NO_LOGITS != 0) = true ∧ outTok ≠ TOKEN_INVALID := by
            refine Classical.byContradiction fun hW => ?_
            have hC : ((it.flags &&& DECODE_FLAG_NO_LOGITS) == 0 || outTok == TOKEN_INVALID) = true := by
              by_cases h1 : (it.flags &&& DECODE_FLAG_NO_LOGITS) == 0
              · simp [h1]
              · have hne0 : (it.flags &&& DECODE_FLAG_NO_LOGITS != 0) = true := by
                  simp only [bne_iff_ne, beq_iff_eq] at h1 ⊢; exact h1
                have h2 : outTok = TOKEN_INVALID := Classical.byContradiction fun hne => hW ⟨hne0, hne⟩
                simp [h2]
            exact hNotCur (by simp only [List.filterMap_cons, hC, ↓reduceIte, List.filterMap_nil, List.mem_singleton])
          rw [ite_eq_left_iff.mpr fun h => absurd hNoWrite h] at h1_shmUnch
          have hTotLe := hShmWf.2.2.2.2.2.2.1
          have hNumSlots : P.L.bundle.shmLayout.numSlots = spec.maxSlots := by rw [← P.L.shmLayout_eq, P.shmEqSpec]; rfl
          rw [hNumSlots] at hTotLe
          have hjFit : it.kvSlot.toNat * P.L.bundle.shmLayout.slotStride + off < P.L.bundle.shmLayout.totalSize := by
            have h1 : (it.kvSlot.toNat + 1) * P.L.bundle.shmLayout.slotStride ≤ spec.maxSlots * P.L.bundle.shmLayout.slotStride :=
              Nat.mul_le_mul_right _ (by omega)
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          exact (h1_shmUnch _ hjFit).trans (hUntouched _ hj hNotPrev off hoff)
        · exact (dec_item_loop_shm_unch_other (P := P) h1_shmUnch hj hjEq hoff).trans (hUntouched j hj hNotPrev off hoff)) ?_
    intro σFin toksFin execsFin s' tr' hRun' hToksFinLen hinv' hpc' hx25' hReqUnch' hRespToks' hWr' hUnt' hos' hdev' hex' hop' hld' hcl'
    exact hcont σFin toksFin execsFin s' tr' (hStepBatch.trans hRun') hToksFinLen hinv' hpc' hx25'
      (fun off h1 h2 => (hReqUnch' off h1 h2).trans (h2_mem ▸ h1_reqUnch off h1 h2))
      hRespToks' hWr' hUnt' (hos'.trans h2_os) (hdev'.trans h2_dev)
      (by omega) (hop'.trans h1op) (hld'.trans h1ld) (hcl'.trans h1cl)

-- ============================================================================
-- 5. Phase Helpers for `llm_handle_decode_body_spec`
-- ============================================================================

private theorem dec_batch_val_slots_phase {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s s0 : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {reqId : UInt64} {items : List DecodeBatchItem}
    (hLenLe : items.length ≤ spec.maxSlots)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (h0r : s0.cpu.status = .Running) (h0pc : s0.cpu.pc = pcAt 295)
    (h0mem : s0.cpu.mem = s.cpu.mem) (h0os : s0.cpu.os = s.cpu.os) (h0dev : s0.dev = s.dev)
    (h0_x9 : s0.cpu.readReg64 .x9 = llmBssAddr P.L P.L.bundle.bss.reqBufOff)
    (h0_x25 : s0.cpu.readReg64 (.gpr 25#5) = BitVec.ofNat 64 items.length)
    (h0_reg : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 → r ≠ 25#5 → s0.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r))
    (hReqId : s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec)
    (hReqItems : ∀ i (hi : i < items.length),
      s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i)) = (items[i]'hi).kvSlot.toBitVec ∧
      s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 4)) = (items[i]'hi).pos.toBitVec ∧
      s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 8)) = (items[i]'hi).token.toBitVec ∧
      s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 12)) = (items[i]'hi).flags.toBitVec)
    (hcont : ∀ s2,
      LlmExecInv P ctx σ s2 P.L.bundle.numProgs wBase shmBase →
      (∀ a, (∀ k < spec.maxSlots, a ≠ llmBssAddr P.L (P.L.bundle.bss.seenSlotsOff + k)) →
        s2.cpu.mem.read8 a = s.cpu.mem.read8 a) →
      shmUnchanged s s2 →
      s2.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec →
      s2.cpu.os = s.cpu.os → s2.dev = s.dev →
      s2.cpu.readReg64 .x9 = llmBssAddr P.L P.L.bundle.bss.reqBufOff →
      s2.cpu.readReg64 (.gpr 25#5) = BitVec.ofNat 64 items.length →
      (∀ i (hi : i < items.length),
        s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i)) = (items[i]'hi).kvSlot.toBitVec ∧
        s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 4)) = (items[i]'hi).pos.toBitVec ∧
        s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 8)) = (items[i]'hi).token.toBitVec ∧
        s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 12)) = (items[i]'hi).flags.toBitVec) →
      (if (items.any fun it => decide (it.kvSlot.toNat ≥ spec.maxSlots)) || !hasDistinctDecodeSlots items then
        s2.cpu.pc = pcAt 489
       else
        s2.cpu.pc = pcAt 318 ∧
        (∀ i (hi : i < items.length), (items[i]'hi).kvSlot.toNat < spec.maxSlots) ∧
        hasDistinctDecodeSlots items = true) →
      VaneServerStepReachesTrace .h17 done s2 tr) :
    VaneServerStepReachesTrace .h17 done s0 tr := by
  have hOrd := llmBss_chain_order P.L
  have hReqGe := P.L.bssBounds.reqBuf_ge_decode
  have hSeenGe := P.L.bssBounds.seenSlots_ge
  have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hmem := hinv.memOk
  have hcode := hmem.codeLoaded
  have hshm := hinv.shmMapped
  have hCfg8 := llmCfg_bss_at hmem 8 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg15 := llmCfg_at hmem 15 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  refine ls_ldr64 295 .x10 (.gpr 19#5) 0x40#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x40#64)
    (llmBssAddr P.L P.L.bundle.bss.seenSlotsOff) h0r h0pc (h0mem ▸ hcode)
    (by rw [h0_reg 19#5 (by decide) (by decide) (by decide), hinv.x19_eq]) (h0mem ▸ hCfg8.1) (h0mem ▸ hCfg8.2.1) ?_
  refine ls_ldr64 296 .x11 (.gpr 19#5) 0x78#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x78#64)
    (BitVec.ofNat 64 spec.maxSlots) (by simp [h0r]) rfl (h0mem ▸ hcode)
    (by simp [readReg64_writeReg64_gpr, h0_reg 19#5 (by decide) (by decide) (by decide), hinv.x19_eq])
    (h0mem ▸ hCfg15.1) (h0mem ▸ hCfg15.2.1) ?_
  apply srv_with_state; intro s0b hs0b
  have h0b_mem : s0b.cpu.mem = s.cpu.mem := (by rw [hs0b]; rfl : s0b.cpu.mem = s0.cpu.mem).trans h0mem
  have h0b_os : s0b.cpu.os = s.cpu.os := (by rw [hs0b]; rfl : s0b.cpu.os = s0.cpu.os).trans h0os
  have h0b_dev : s0b.dev = s.dev := (by rw [hs0b] : s0b.dev = s0.dev).trans h0dev
  refine dec_clear_seen_run (P := P) spec.maxSlots (idx := 0) (s := s0b) (by omega)
    (by rw [hs0b]; simp [h0r]) (by rw [hs0b]; rfl) (h0b_mem ▸ hcode)
    (by rw [h0b_mem]; exact llmBss_canWrite hmem (by omega))
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs0b]; simp [readReg64_writeReg64_gpr])
    (fun k hk => by omega) ?_
  intro s1 h1r h1pc hf1' hSeenZ1 hOut1' h1os' h1dev' h1reg
  have hf1 : MemFramePreserved s.cpu.mem s1.cpu.mem := h0b_mem ▸ hf1'
  have hOut1 : ∀ a, (∀ k < spec.maxSlots, a ≠ llmBssAddr P.L (P.L.bundle.bss.seenSlotsOff + k)) →
      s1.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a ha => (hOut1' a ha).trans (by rw [h0b_mem])
  have h1os : s1.cpu.os = s.cpu.os := h1os'.trans h0b_os
  have h1dev : s1.dev = s.dev := h1dev'.trans h0b_dev
  have h1mem := llmMemOk_of_frame hmem hf1
  have h1code := h1mem.codeLoaded
  have h1_reg_eq : ∀ r : BitVec 5, 19 ≤ r.toNat → r.toNat ≤ 28 →
      r ≠ 25#5 → s1.cpu.readReg64 (.gpr r) = s.cpu.readReg64 (.gpr r) := fun r h1 h2 hr25 => by
    have hne10 : r ≠ 10#5 := by intro h; subst h; simp at h1
    have hne11 : r ≠ 11#5 := by intro h; subst h; simp at h1
    have hne31 : r ≠ 31#5 := by intro h; subst h; simp at h2
    rw [h1reg r hne10 hne11, hs0b]
    simp [readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hne11, beq_false_of_ne hne10]
    exact h0_reg r h1 h2 hr25
  have h1_x9 : s1.cpu.readReg64 .x9 = llmBssAddr P.L P.L.bundle.bss.reqBufOff := by
    rw [h1reg 9#5 (by decide) (by decide), hs0b]; simp [readReg64_writeReg64_gpr, h0_x9]
  have h1_x25 : s1.cpu.readReg64 (.gpr 25#5) = BitVec.ofNat 64 items.length := by
    rw [h1reg 25#5 (by decide) (by decide), hs0b]; simp [readReg64_writeReg64_gpr, h0_x25]
  have hCfg8_1 := llmCfg_bss_at h1mem 8 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg15_1 := llmCfg_at h1mem 15 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  refine ls_addImm 302 .x10 .x9 32#12 false (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32)) h1r h1pc h1code
    (by simp only [Bool.false_eq_true, ↓reduceIte, h1_x9, show BitVec.zeroExtend 64 32#12 = BitVec.ofNat 64 32 from rfl, llmBssAddr_add]) ?_
  refine ls_movReg 303 .x11 (.gpr 25#5) (BitVec.ofNat 64 items.length) (by simp [h1r]) rfl h1code
    (by simp [readReg64_writeReg64_gpr, h1_x25]) ?_
  refine ls_ldr64 304 .x12 (.gpr 19#5) 0x78#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x78#64)
    (BitVec.ofNat 64 spec.maxSlots) (by simp [h1r]) rfl h1code
    (by simp [readReg64_writeReg64_gpr, h1_reg_eq 19#5 (by decide) (by decide) (by decide), hinv.x19_eq])
    hCfg15_1.1 hCfg15_1.2.1 ?_
  refine ls_ldr64 305 .x13 (.gpr 19#5) 0x40#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x40#64)
    (llmBssAddr P.L P.L.bundle.bss.seenSlotsOff) (by simp [h1r]) rfl h1code
    (by simp [readReg64_writeReg64_gpr, h1_reg_eq 19#5 (by decide) (by decide) (by decide), hinv.x19_eq])
    hCfg8_1.1 hCfg8_1.2.1 ?_
  refine ls_movz 306 .x14 1#16 0 1#64 (by simp [h1r]) rfl h1code ?_
  apply srv_with_state; intro s1b hs1b
  have h1b_mem : s1b.cpu.mem = s1.cpu.mem := by rw [hs1b]; rfl
  have h1b_os : s1b.cpu.os = s1.cpu.os := by rw [hs1b]; rfl
  have h1b_dev : s1b.dev = s1.dev := by rw [hs1b]
  refine dec_val_slots_loop_run (P := P) (items := items) hLenLe items.length (idx := 0) (seen := []) (s := s1b)
    (by omega) (fun _ hk => by omega) (fun _ hm => by cases hm) (fun _ hk => by omega) (fun _ _ hi _ _ => by omega)
    (by rw [hs1b]; simp [h1r]) (by rw [hs1b]; rfl) (h1b_mem ▸ h1code)
    (by rw [h1b_mem]; exact llmBss_canRead h1mem (by omega))
    (by rw [h1b_mem]; exact llmBss_canRead h1mem (by omega))
    (by rw [h1b_mem]; exact llmBss_canWrite h1mem (by omega))
    (fun i hi => by
      rw [h1b_mem, ← (hReqItems i hi).1]; refine read32_eq_of_read8 fun b hb => ?_
      rw [llmBssAddr_add]; exact hOut1 _ fun k hk => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
    (fun k hk => by rw [h1b_mem, hSeenZ1 k hk]; rfl)
    (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs1b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs1b]; simp [readReg64_writeReg64_gpr]) ?_
  intro s2 h2r hf2' hOut2' h2os' h2dev' h2reg hPass1
  have hf2 : MemFramePreserved s.cpu.mem s2.cpu.mem := hf1.trans (h1b_mem ▸ hf2')
  have hOut2 : ∀ a, (∀ k < spec.maxSlots, a ≠ llmBssAddr P.L (P.L.bundle.bss.seenSlotsOff + k)) →
      s2.cpu.mem.read8 a = s.cpu.mem.read8 a := fun a ha => (hOut2' a ha).trans (h1b_mem ▸ hOut1 a ha)
  have h2os : s2.cpu.os = s.cpu.os := h2os'.trans (h1b_os.trans h1os)
  have h2dev : s2.dev = s.dev := h2dev'.trans (h1b_dev.trans h1dev)
  have h2_inv : LlmExecInv P ctx σ s2 P.L.bundle.numProgs wBase shmBase := by
    refine llmExecInv_of_frame hinv h2r hf2 (by rw [h2os]) (by rw [h2dev]) ?_ ?_ hinv.slotsSize ?_
    · intro r hr
      have hrRange : 19 ≤ r.toNat ∧ r.toNat ≤ 28 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      have hr25 : r ≠ 25#5 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
      rw [h2reg r (Or.inr hrRange), hs1b]
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
        · simp [readReg64_writeReg64_gpr]; exact h1_reg_eq _ hrRange.1 hrRange.2 hr25
    · intro j hj; rw [← hinv.slotFdsMem j hj]
      refine read64_eq_of_read8 fun k hk => ?_
      rw [llmBssAddr_add]; exact hOut2 _ fun m hm => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
    · intro slotIdx hs
      have hSlotMul : (slotIdx + 1) * P.L.bundle.bss.kvSlotStride ≤ spec.maxSlots * P.L.bundle.bss.kvSlotStride :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at hSlotMul
      refine llmSlotMatchesMem_of_eq (hinv.slotsMatch slotIdx hs)
        (fun k hk => hOut2 _ fun m hm => (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm)
        (fun o ho => hOut2 _ fun m hm => (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm)
  have h2_shmUnch : shmUnchanged s s2 :=
    llmShmUnchanged_of_readBytes hinv h2_inv fun off hoff =>
      hOut2 _ fun k hk => (llmBss_addr_ne_shm hshm (by omega) hoff).symm
  have h2_reqId : s2.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec := by
    rw [← hReqId]; refine read64_eq_of_read8 fun k hk => ?_
    rw [llmBssAddr_add]; exact hOut2 _ fun m hm => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
  have h2_items : ∀ i (hi : i < items.length),
      s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i)) = (items[i]'hi).kvSlot.toBitVec ∧
      s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 4)) = (items[i]'hi).pos.toBitVec ∧
      s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 8)) = (items[i]'hi).token.toBitVec ∧
      s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 12)) = (items[i]'hi).flags.toBitVec := by
    have hEq4 : ∀ off, P.L.bundle.bss.reqBufOff ≤ off → off + 4 ≤ P.L.bundle.bss.respBufOff →
        s2.cpu.mem.read32 (llmBssAddr P.L off) = s.cpu.mem.read32 (llmBssAddr P.L off) := fun off h1 h2 =>
      read32_eq_of_read8 fun b hb => by rw [llmBssAddr_add]; exact hOut2 _ fun m hm => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)
    intro i hi; have hP := hReqItems i hi
    exact ⟨by rw [hEq4 _ (by omega) (by omega), hP.1], by rw [hEq4 _ (by omega) (by omega), hP.2.1],
           by rw [hEq4 _ (by omega) (by omega), hP.2.2.1], by rw [hEq4 _ (by omega) (by omega), hP.2.2.2]⟩
  exact hcont s2 h2_inv hOut2 h2_shmUnch h2_reqId h2os h2dev
    (by rw [h2reg 9#5 (Or.inl rfl), hs1b]; simp [readReg64_writeReg64_gpr, h1_x9])
    (by rw [h2reg 25#5 (Or.inr ⟨by decide, by decide⟩), hs1b]; simp [readReg64_writeReg64_gpr, h1_x25])
    h2_items hPass1

private theorem dec_batch_val_pos_phase {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s2 : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {items : List DecodeBatchItem}
    (hLenLe : items.length ≤ spec.maxSlots)
    (hAllSlotsLt : ∀ i (hi : i < items.length), (items[i]'hi).kvSlot.toNat < spec.maxSlots)
    (h2_inv : LlmExecInv P ctx σ s2 P.L.bundle.numProgs wBase shmBase)
    (h2pc : s2.cpu.pc = pcAt 318)
    (h2_x9 : s2.cpu.readReg64 .x9 = llmBssAddr P.L P.L.bundle.bss.reqBufOff)
    (h2_x25 : s2.cpu.readReg64 (.gpr 25#5) = BitVec.ofNat 64 items.length)
    (h2_items : ∀ i (hi : i < items.length),
      s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i)) = (items[i]'hi).kvSlot.toBitVec ∧
      s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 4)) = (items[i]'hi).pos.toBitVec ∧
      s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 8)) = (items[i]'hi).token.toBitVec ∧
      s2.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 12)) = (items[i]'hi).flags.toBitVec)
    (hcont : ∀ s3,
      LlmExecInv P ctx σ s3 P.L.bundle.numProgs wBase shmBase →
      s3.cpu.mem = s2.cpu.mem →
      s3.cpu.os = s2.cpu.os → s3.dev = s2.dev →
      s3.cpu.readReg64 (.gpr 25#5) = BitVec.ofNat 64 items.length →
      (if decodeBatchItemsPosOk spec σ items then s3.cpu.pc = pcAt 341 else s3.cpu.pc = pcAt 491) →
      VaneServerStepReachesTrace .h17 done s3 tr) :
    VaneServerStepReachesTrace .h17 done s2 tr := by
  have hOrd := llmBss_chain_order P.L
  have hReqGe := P.L.bssBounds.reqBuf_ge_decode
  have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have h2r := h2_inv.running
  have h2mem := h2_inv.memOk
  have h2code := h2mem.codeLoaded
  have hCfg9_2 := llmCfg_bss_at h2mem 9 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg18_2 := llmCfg_at h2mem 18 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg20_2 := llmCfg_at h2mem 20 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  refine ls_addImm 318 .x10 .x9 32#12 false (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32)) h2r h2pc h2code
    (by simp only [Bool.false_eq_true, ↓reduceIte, h2_x9, show BitVec.zeroExtend 64 32#12 = BitVec.ofNat 64 32 from rfl, llmBssAddr_add]) ?_
  refine ls_movReg 319 .x11 (.gpr 25#5) (BitVec.ofNat 64 items.length) (by simp [h2r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr, h2_x25]) ?_
  refine ls_ldr64 320 .x12 (.gpr 19#5) 0x48#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x48#64)
    (llmBssAddr P.L P.L.bundle.bss.slotPosOff) (by simp [h2r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr, h2_inv.x19_eq]) hCfg9_2.1 hCfg9_2.2.1 ?_
  refine ls_ldr64 321 .x13 (.gpr 19#5) 0x90#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x90#64)
    (BitVec.ofNat 64 spec.ctxLen) (by simp [h2r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr, h2_inv.x19_eq]) hCfg18_2.1 hCfg18_2.2.1 ?_
  refine ls_ldr64 322 .x14 (.gpr 19#5) 0xa0#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0xa0#64)
    (BitVec.ofNat 64 spec.vocabSize) (by simp [h2r]) rfl h2code
    (by simp [readReg64_writeReg64_gpr, h2_inv.x19_eq]) hCfg20_2.1 hCfg20_2.2.1 ?_
  apply srv_with_state; intro s2b hs2b
  have h2b_mem : s2b.cpu.mem = s2.cpu.mem := by rw [hs2b]; rfl
  have h2b_os : s2b.cpu.os = s2.cpu.os := by rw [hs2b]; rfl
  have h2b_dev : s2b.dev = s2.dev := by rw [hs2b]
  refine dec_val_pos_loop_run (P := P) (σ := σ) (items := items) hLenLe h2_inv.slotsSize
    (fun k hk => (h2_inv.slotsMatch k hk).posLe) hAllSlotsLt items.length (idx := 0) (s := s2b) (by omega)
    (by rw [hs2b]; simp [h2r]) (by rw [hs2b]; rfl) (h2b_mem ▸ h2code)
    (by rw [h2b_mem]; exact llmBss_canRead h2mem (by omega))
    (fun k hk => by rw [h2b_mem]; exact llmBss_canRead h2mem (by omega))
    (fun k hk => by rw [h2b_mem]; exact (h2_inv.slotsMatch k hk).posEq)
    (fun i hi => by rw [h2b_mem]; exact h2_items i hi)
    (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs2b]; simp [readReg64_writeReg64_gpr])
    (by rw [hs2b]; simp [readReg64_writeReg64_gpr]) ?_
  intro s3 h3r h3mem' h3os' h3dev' h3reg hPass2
  have h3memEq : s3.cpu.mem = s2.cpu.mem := h3mem'.trans h2b_mem
  have h3os : s3.cpu.os = s2.cpu.os := h3os'.trans h2b_os
  have h3dev : s3.dev = s2.dev := h3dev'.trans h2b_dev
  have h3_inv : LlmExecInv P ctx σ s3 P.L.bundle.numProgs wBase shmBase :=
    llmExecInv_of_unchanged h2_inv h3r h3memEq (by rw [h3os]) (by rw [h3dev])
      (fun r hr => by
        have hrRange : 19 ≤ r.toNat ∧ r.toNat ≤ 28 := by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        rw [h3reg r hrRange.1 hrRange.2, hs2b]
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr])
  simp only [List.drop_zero] at hPass2
  exact hcont s3 h3_inv h3memEq h3os h3dev
    (by rw [h3reg 25#5 (by decide) (by decide), hs2b]; simp [readReg64_writeReg64_gpr, h2_x25]) hPass2

private theorem dec_batch_write_resp_phase {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ σFin : LlmServerState} {s s4 : VaneState} {tr tr4 : List VaneEffect}
    {wBase shmBase : BitVec 64} {reqId seed : UInt64} {items : List DecodeBatchItem}
    {toksFin : List UInt32} {execsFin : Nat}
    (hLenLe : items.length ≤ spec.maxSlots)
    (hToksLen : toksFin.length = items.length)
    (hAllSlotsLt : ∀ i (hi : i < items.length), (items[i]'hi).kvSlot.toNat < spec.maxSlots)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (h4_inv : LlmExecInv P ctx σFin s4 P.L.bundle.numProgs wBase shmBase)
    (h4pc : s4.cpu.pc = pcAt 477)
    (h4_x25 : s4.cpu.readReg64 (.gpr 25#5) = BitVec.ofNat 64 items.length)
    (h4_reqId : s4.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec)
    (h4_respToks : ∀ k (hk : k < items.length),
      s4.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.respBufOff + 20 + 4 * k)) =
        (toksFin[k]'(hToksLen.symm ▸ hk)).toBitVec)
    (h4_wr : ∀ p ∈ items.zip toksFin,
      ((p.1.flags &&& DECODE_FLAG_NO_LOGITS) == 0 || p.2 == TOKEN_INVALID) = true →
      ∃ slot' out,
        σFin.getSlot? p.1.kvSlot.toNat = some slot' ∧
        slot'.lastTopK = some out ∧
        s4.cpu.mem.readBytes (shmBase + BitVec.ofNat 64 (p.1.kvSlot.toNat * P.L.bundle.shmLayout.slotStride + P.L.bundle.shmLayout.outOffset))
          P.L.bundle.shmLayout.outBytes = encodeSlotTopKBytes spec.topK out)
    (h4_unt : ∀ j < spec.maxSlots,
      j ∉ (items.zip toksFin).filterMap (fun (item, tok) =>
            if (item.flags &&& DECODE_FLAG_NO_LOGITS) == 0 || tok == TOKEN_INVALID then some item.kvSlot.toNat else none) →
      ∀ off < P.L.bundle.shmLayout.slotStride,
        s4.cpu.mem.read8 (shmBase + BitVec.ofNat 64 (j * P.L.bundle.shmLayout.slotStride + off)) =
          s.cpu.mem.read8 (shmBase + BitVec.ofNat 64 (j * P.L.bundle.shmLayout.slotStride + off)))
    (h4os : s4.cpu.os = s.cpu.os) (h4dev : s4.dev = s.dev)
    (h4ex : accelExecCount tr4 = accelExecCount tr + execsFin)
    (h4op : aneOpenCount tr4 = aneOpenCount tr)
    (h4ld : aneLoadCount tr4 = aneLoadCount tr)
    (h4cl : aneCloseCount tr4 = aneCloseCount tr)
    (hStepEq : llmServerSpecStep spec srv.execCounts σ (.decodeBatch reqId seed items) =
      .ok σFin (.decodeTokens reqId toksFin) execsFin)
    (hcont : ∀ s' tr',
      (match llmServerSpecStep spec srv.execCounts σ (.decodeBatch reqId seed items) with
      | .reject errCode =>
        (errCode = ERR_BAD_SLOT ∧ s'.cpu.pc = pcAt 489 ∨ errCode = ERR_BAD_POS ∧ s'.cpu.pc = pcAt 491) ∧
        LlmExecInv P ctx σ s' P.L.bundle.numProgs wBase shmBase ∧
        s'.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec ∧
        shmUnchanged s s' ∧ s'.cpu.os = s.cpu.os ∧ s'.dev = s.dev ∧ tr' = tr
      | .ok σ' resp expectedExecs =>
        s'.cpu.pc = pcAt 502 ∧
        LlmExecInv P ctx σ' s' P.L.bundle.numProgs wBase shmBase ∧
        s'.cpu.readReg64 .x0 = llmBssAddr P.L P.L.bundle.bss.respBufOff ∧
        s'.cpu.readReg64 .x1 = BitVec.ofNat 64 (20 + 4 * items.length) ∧
        s'.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.respBufOff) (20 + 4 * items.length) = encodeVaneResponse resp ∧
        llmServerShmPost spec srv.execCounts P.L.bundle.shmLayout σ (.decodeBatch reqId seed items) resp s s' ∧
        s'.cpu.os = s.cpu.os ∧ s'.dev = s.dev ∧
        accelExecCount tr' = accelExecCount tr + expectedExecs ∧
        aneOpenCount tr' = aneOpenCount tr ∧
        aneLoadCount tr' = aneLoadCount tr ∧
        aneCloseCount tr' = aneCloseCount tr) →
        VaneServerStepReachesTrace .h17 done s' tr') :
    VaneServerStepReachesTrace .h17 done s4 tr4 := by
  have hOrd := llmBss_chain_order P.L
  have hMaxLt := specValid_maxSlotsLt P.specValid
  have hTIV : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl
  have hReqGe := P.L.bssBounds.reqBuf_ge_decode
  have hRespGe := P.L.bssBounds.respBuf_ge
  have hSlotPosGe := P.L.bssBounds.slotPos_ge
  have hshm := hinv.shmMapped
  have h4mem := h4_inv.memOk
  have h4code := h4mem.codeLoaded
  let respBase := llmBssAddr P.L P.L.bundle.bss.respBufOff
  have hCfg6_4 := llmCfg_bss_at h4mem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCfg7_4 := llmCfg_bss_at h4mem 7 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  have hCntShl2 : (BitVec.ofNat 64 items.length) <<< 2 = BitVec.ofNat 64 (4 * items.length) :=
    bv64_shl_nat (by omega)
  have hCnt32 : (BitVec.ofNat 64 items.length).truncate 32 = toksFin.length.toUInt32.toBitVec := by
    rw [hToksLen, show items.length.toUInt32.toBitVec = BitVec.ofNat 32 items.length from rfl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : items.length < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : items.length < 2 ^ 32)]
  refine ls_ldr64 477 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
    (llmBssAddr P.L P.L.bundle.bss.reqBufOff) h4_inv.running h4pc h4code (by rw [h4_inv.x19_eq]) hCfg6_4.1 hCfg6_4.2.1 ?_
  refine ls_ldr64 478 .x10 (.gpr 19#5) 0x38#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x38#64)
    respBase (by simp [h4_inv.running]) rfl h4code (by simp [readReg64_writeReg64_gpr, h4_inv.x19_eq]) hCfg7_4.1 hCfg7_4.2.1 ?_
  refine ls_movz 479 .x11 0x83#16 0 0x83#64 (by simp [h4_inv.running]) rfl h4code ?_
  have hcw0 : s4.cpu.mem.canWrite respBase 4 = true := llmBss_canWrite h4mem (by omega)
  refine ls_str32 480 .x11 .x10 0#64 respBase TAG_DECODE_TOKENS.toBitVec (by simp [h4_inv.running]) rfl h4code
    (by simp [readReg64_writeReg64_gpr]) (by simp [readReg64_writeReg64_gpr]; rfl) hcw0 ?_
  apply srv_with_state; intro s4a hs4a
  have h4a_mem : s4a.cpu.mem = s4.cpu.mem.write32 respBase TAG_DECODE_TOKENS.toBitVec := by rw [hs4a]; rfl
  have h4a_os : s4a.cpu.os = s4.cpu.os := by rw [hs4a]; rfl
  have h4a_dev : s4a.dev = s4.dev := by rw [hs4a]
  have h4ar : s4a.cpu.status = .Running := by rw [hs4a]; simp [h4_inv.running]
  have h4a_x9 : s4a.cpu.readReg64 .x9 = llmBssAddr P.L P.L.bundle.bss.reqBufOff := by rw [hs4a]; simp [readReg64_writeReg64_gpr]
  have h4a_x10 : s4a.cpu.readReg64 .x10 = respBase := by rw [hs4a]; simp [readReg64_writeReg64_gpr]
  have h4a_x25 : s4a.cpu.readReg64 (.gpr 25#5) = BitVec.ofNat 64 items.length := by rw [hs4a]; simp [readReg64_writeReg64_gpr, h4_x25]
  have h4a_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      s4a.cpu.readReg64 (.gpr r) = s4.cpu.readReg64 (.gpr r) := fun r hr => by
    rw [hs4a]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr]
  have hfw1 := memFramePreserved_write32 TAG_DECODE_TOKENS.toBitVec hcw0
  have hcw4 : (s4.cpu.mem.write32 respBase TAG_DECODE_TOKENS.toBitVec).canWrite (respBase + 4#64) 4 = true := by
    have h := hfw1.canWrite (llmBss_canWrite h4mem (off := P.L.bundle.bss.respBufOff + 4) (len := 4) (by omega))
    rwa [show respBase + 4#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 4) by
      dsimp only [respBase]; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, llmBssAddr_add]]
  refine ls_str32 481 .xzr .x10 4#64 (respBase + 4#64) 0#32 h4ar (by rw [hs4a]; rfl) (h4a_mem ▸ hfw1.codeLoaded h4code)
    (by simp [h4a_x10]) rfl (h4a_mem ▸ hcw4) ?_
  apply srv_with_state; intro s4b hs4b
  have h4b_mem : s4b.cpu.mem = (s4.cpu.mem.write32 respBase TAG_DECODE_TOKENS.toBitVec).write32 (respBase + 4#64) 0#32 := by rw [hs4b, ← h4a_mem]; rfl
  have h4b_os : s4b.cpu.os = s4.cpu.os := by rw [hs4b]; exact h4a_os
  have h4b_dev : s4b.dev = s4.dev := by rw [hs4b]; exact h4a_dev
  have h4br : s4b.cpu.status = .Running := by rw [hs4b]; simp [h4ar]
  have h4b_x9 : s4b.cpu.readReg64 .x9 = llmBssAddr P.L P.L.bundle.bss.reqBufOff := by rw [hs4b]; exact h4a_x9
  have h4b_x10 : s4b.cpu.readReg64 .x10 = respBase := by rw [hs4b]; exact h4a_x10
  have h4b_x25 : s4b.cpu.readReg64 (.gpr 25#5) = BitVec.ofNat 64 items.length := by rw [hs4b]; exact h4a_x25
  have h4b_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      s4b.cpu.readReg64 (.gpr r) = s4.cpu.readReg64 (.gpr r) := fun r hr => by rw [hs4b]; exact h4a_regs r hr
  have hfw2 := hfw1.trans (memFramePreserved_write32 0#32 hcw4)
  have hReqId_w2 : ((s4.cpu.mem.write32 respBase TAG_DECODE_TOKENS.toBitVec).write32 (respBase + 4#64) 0#32).read64
      (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec := by
    rw [← h4_reqId]; refine read64_eq_of_read8 fun k hk => ?_
    have h4p : respBase + 4#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 4) := by
      dsimp only [respBase]; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, llmBssAddr_add]
    rw [h4p, llmBssAddr_add,
        read8_write32_ne _ _ (fun j hj => by rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
        read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
  refine ls_ldr64 482 .x11 .x9 8#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) reqId.toBitVec
    h4br (by rw [hs4b]; rfl) (h4b_mem ▸ hfw2.codeLoaded h4code) (by simp [h4b_x9, llmBssAddr_add])
    (h4b_mem ▸ hfw2.canRead (llmBss_canRead h4mem (by omega))) (h4b_mem ▸ hReqId_w2) ?_
  have hcw8 : ((s4.cpu.mem.write32 respBase TAG_DECODE_TOKENS.toBitVec).write32 (respBase + 4#64) 0#32).canWrite (respBase + 8#64) 8 = true := by
    have h := hfw2.canWrite (llmBss_canWrite h4mem (off := P.L.bundle.bss.respBufOff + 8) (len := 8) (by omega))
    rwa [show respBase + 8#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 8) by
      dsimp only [respBase]; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, llmBssAddr_add]]
  refine ls_str64 483 .x11 .x10 8#64 (respBase + 8#64) reqId.toBitVec
    (by simp [h4br]) rfl (h4b_mem ▸ hfw2.codeLoaded h4code) (by simp [readReg64_writeReg64_gpr, h4b_x10])
    (by simp [readReg64_writeReg64_gpr]) (h4b_mem ▸ hcw8) ?_
  apply srv_with_state; intro s4c hs4c
  have h4c_mem : s4c.cpu.mem = ((s4.cpu.mem.write32 respBase TAG_DECODE_TOKENS.toBitVec).write32 (respBase + 4#64) 0#32).write64 (respBase + 8#64) reqId.toBitVec := by
    rw [hs4c, ← h4b_mem]; rfl
  have h4c_os : s4c.cpu.os = s4.cpu.os := by rw [hs4c]; exact h4b_os
  have h4c_dev : s4c.dev = s4.dev := by rw [hs4c]; exact h4b_dev
  have h4cr : s4c.cpu.status = .Running := by rw [hs4c]; simp [h4br]
  have h4c_x10 : s4c.cpu.readReg64 .x10 = respBase := by rw [hs4c]; simp [readReg64_writeReg64_gpr, h4b_x10]
  have h4c_x25 : s4c.cpu.readReg64 (.gpr 25#5) = BitVec.ofNat 64 items.length := by rw [hs4c]; simp [readReg64_writeReg64_gpr, h4b_x25]
  have h4c_regs : ∀ r : BitVec 5, r = 19#5 ∨ r = 20#5 ∨ r = 21#5 ∨ r = 22#5 ∨ r = 23#5 ∨ r = 28#5 →
      s4c.cpu.readReg64 (.gpr r) = s4.cpu.readReg64 (.gpr r) := fun r hr => by
    rw [hs4c]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
      · simp [readReg64_writeReg64_gpr]; exact h4b_regs _ (by simp)
  have hfw3 := hfw2.trans (memFramePreserved_write64 reqId.toBitVec hcw8)
  have hcw16 : (((s4.cpu.mem.write32 respBase TAG_DECODE_TOKENS.toBitVec).write32 (respBase + 4#64) 0#32).write64 (respBase + 8#64) reqId.toBitVec).canWrite (respBase + 16#64) 4 = true := by
    have h := hfw3.canWrite (llmBss_canWrite h4mem (off := P.L.bundle.bss.respBufOff + 16) (len := 4) (by omega))
    rwa [show respBase + 16#64 = llmBssAddr P.L (P.L.bundle.bss.respBufOff + 16) by
      dsimp only [respBase]; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, llmBssAddr_add]]
  refine ls_str32 484 (.gpr 25#5) .x10 16#64 (respBase + 16#64) toksFin.length.toUInt32.toBitVec
    h4cr (by rw [hs4c]; rfl) (h4c_mem ▸ hfw3.codeLoaded h4code) (by simp [h4c_x10])
    (by simp [h4c_x25, hCnt32]) (h4c_mem ▸ hcw16) ?_
  have hfw4 := hfw3.trans (memFramePreserved_write32 toksFin.length.toUInt32.toBitVec hcw16)
  refine ls_movReg 485 .x0 .x10 respBase (by simp [h4cr]) rfl (h4c_mem ▸ hfw4.codeLoaded h4code)
    (by simp [h4c_x10]) ?_
  refine ls_addRegLsl 486 .x1 .xzr (.gpr 25#5) 2 (BitVec.ofNat 64 (4 * items.length))
    (by simp [h4cr]) rfl (h4c_mem ▸ hfw4.codeLoaded h4code)
    (by simp [readReg64_writeReg64_gpr, h4c_x25, hCntShl2]; rfl) ?_
  refine ls_addImm 487 .x1 .x1 20#12 false (BitVec.ofNat 64 (20 + 4 * items.length))
    (by simp [h4cr]) rfl (h4c_mem ▸ hfw4.codeLoaded h4code)
    (by simp [readReg64_writeReg64_gpr, show BitVec.zeroExtend 64 20#12 = BitVec.ofNat 64 20 from rfl, bv64_add_ofNat_pack, Nat.add_comm]) ?_
  refine ls_b 488 502 0x38#64 (by simp [h4cr]) rfl (h4c_mem ▸ hfw4.codeLoaded h4code) ?_
  apply srv_with_state; intro sEnd hsEnd
  have hEnd_mem : sEnd.cpu.mem =
      ((((s4.cpu.mem.write32 respBase TAG_DECODE_TOKENS.toBitVec).write32 (respBase + 4#64) 0#32).write64
        (respBase + 8#64) reqId.toBitVec).write32 (respBase + 16#64) toksFin.length.toUInt32.toBitVec) := by
    rw [hsEnd, ← h4c_mem]; rfl
  have hEnd_unch : ∀ a, (∀ k < 20, a ≠ llmBssAddr P.L (P.L.bundle.bss.respBufOff + k)) →
      sEnd.cpu.mem.read8 a = s4.cpu.mem.read8 a := fun a ha => by
    rw [hEnd_mem,
        read8_write32_ne _ _ (fun j hj => by
          dsimp only [respBase]; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, llmBssAddr_add, llmBssAddr_add, Nat.add_assoc]
          exact ha (16 + j) (by omega)),
        read8_write64_ne _ _ (fun j hj => by
          dsimp only [respBase]; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, llmBssAddr_add, llmBssAddr_add, Nat.add_assoc]
          exact ha (8 + j) (by omega)),
        read8_write32_ne _ _ (fun j hj => by
          dsimp only [respBase]; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, llmBssAddr_add, llmBssAddr_add, Nat.add_assoc]
          exact ha (4 + j) (by omega)),
        read8_write32_ne _ _ (fun j hj => by
          dsimp only [respBase]; rw [llmBssAddr_add]; exact ha j (by omega))]
  have hEnd_inv : LlmExecInv P ctx σFin sEnd P.L.bundle.numProgs wBase shmBase := by
    refine llmExecInv_of_frame h4_inv (by rw [hsEnd]; simp [h4cr]) (hEnd_mem ▸ hfw4)
      (by rw [hsEnd]; exact congrArg (·.fs) h4c_os)
      (by rw [hsEnd]; exact congrArg VaneDeviceState.ane h4c_dev)
      (fun r hr => by
        rw [hsEnd]; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          · simp [readReg64_writeReg64_gpr]; exact h4c_regs _ (by simp))
      (fun j hj => by
        rw [← h4_inv.slotFdsMem j hj]; refine read64_eq_of_read8 fun k hk => ?_
        rw [llmBssAddr_add]; exact hEnd_unch _ fun m hm => llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
      h4_inv.slotsSize
      (fun slotIdx hs => by
        have hSlotMul : (slotIdx + 1) * P.L.bundle.bss.kvSlotStride ≤ spec.maxSlots * P.L.bundle.bss.kvSlotStride :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, Nat.one_mul] at hSlotMul
        exact llmSlotMatchesMem_of_eq (h4_inv.slotsMatch slotIdx hs)
          (fun k hk => hEnd_unch _ fun m hm => (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm)
          (fun o ho => hEnd_unch _ fun m hm => (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm))
  have hEnd_respBytes : sEnd.cpu.mem.readBytes respBase (20 + 4 * items.length) =
      encodeVaneResponse (.decodeTokens reqId toksFin) := by
    rw [← hToksLen]
    refine readBytes_decodeTokens_eq ?_ ?_ ?_ ?_ ?_
    · rw [hEnd_mem]
      refine (read32_eq_of_read8 (m2 := s4.cpu.mem.write32 respBase TAG_DECODE_TOKENS.toBitVec) fun k hk => ?_).trans (read32_write32_self _ _ _)
      rw [read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
          read8_write64_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
          read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
    · rw [hEnd_mem]
      refine (read32_eq_of_read8 (m2 := (s4.cpu.mem.write32 respBase TAG_DECODE_TOKENS.toBitVec).write32 (respBase + 4#64) 0#32) fun k hk => ?_).trans (read32_write32_self _ _ _)
      rw [read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)),
          read8_write64_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))]
    · rw [hEnd_mem]
      refine (read64_eq_of_read8 (m2 := ((s4.cpu.mem.write32 respBase TAG_DECODE_TOKENS.toBitVec).write32 (respBase + 4#64) 0#32).write64 (respBase + 8#64) reqId.toBitVec) fun k hk => ?_).trans (read64_write64_self _ _ _)
      exact read8_write32_ne _ _ (fun j hj => by dsimp only [respBase]; rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add, llmBssAddr_add]; exact llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega))
    · rw [hEnd_mem, read32_write32_self]
    · intro k hk
      dsimp only [respBase]
      rw [llmBssAddr_add, ← Nat.add_assoc, ← h4_respToks k (by omega)]
      refine read32_eq_of_read8 fun b hb => ?_
      rw [llmBssAddr_add]; exact hEnd_unch _ fun m hm => (llmBss_addr_ne_of_lt P.L (by omega) (by omega) (by omega)).symm
  have hShmPost : llmServerShmPost spec srv.execCounts P.L.bundle.shmLayout σ (.decodeBatch reqId seed items)
      (.decodeTokens reqId toksFin) s sEnd := by
    unfold llmServerShmPost; dsimp only; rw [hStepEq]; dsimp only
    have hShmWf : shmSlotLayoutWellFormed P.L.bundle.shmLayout := P.L.shmLayout_eq ▸ P.shmWf
    have hNumSlots : P.L.bundle.shmLayout.numSlots = spec.maxSlots := by rw [← P.L.shmLayout_eq, P.shmEqSpec]; rfl
    have hEndShmEq : ∀ off < P.L.bundle.shmLayout.totalSize,
        sEnd.cpu.mem.read8 (shmBase + BitVec.ofNat 64 off) = s4.cpu.mem.read8 (shmBase + BitVec.ofNat 64 off) := fun off hoff =>
      hEnd_unch _ fun m hm => (llmBss_addr_ne_shm hshm (by omega) hoff).symm
    refine ⟨fun p hp hCond => ?_, fun j hj hNotMem => ?_⟩
    · rcases h4_wr p hp hCond with ⟨slP, outP, hGetP, hTopP, hBytesP⟩
      have hPLt : p.1.kvSlot.toNat < P.L.bundle.shmLayout.numSlots := by
        rw [hNumSlots]
        rcases List.getElem_of_mem (List.of_mem_zip hp).1 with ⟨k, hk, hkp⟩
        rw [← hkp]; exact hAllSlotsLt k hk
      refine ⟨slP, outP, hGetP, hTopP, ?_⟩
      rw [llmReadShmSlice_mapped hEnd_inv hPLt hShmWf.2.2.2.2.2.1, ← hBytesP]
      congr 1; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
      intro b hb1 _; have hb : b < P.L.bundle.shmLayout.outBytes := by rw [readBytes_len] at hb1; exact hb1
      rw [readBytes_getElem _ _ _ b hb, readBytes_getElem _ _ _ b hb, bv64_add_ofNat_eq]
      have hTotLe := hShmWf.2.2.2.2.2.2.1; have hOutLe := hShmWf.2.2.2.2.2.1
      have h1 : (p.1.kvSlot.toNat + 1) * P.L.bundle.shmLayout.slotStride ≤ P.L.bundle.shmLayout.numSlots * P.L.bundle.shmLayout.slotStride :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact hEndShmEq _ (by omega)
    · rw [llmReadShmSlice_mapped hEnd_inv hj (by omega), llmReadShmSlice_mapped hinv hj (by omega)]
      congr 1; apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
      intro off hoff1 _; have hoff : off < P.L.bundle.shmLayout.slotStride := by rw [readBytes_len] at hoff1; exact hoff1
      rw [readBytes_getElem _ _ _ off hoff, readBytes_getElem _ _ _ off hoff, Nat.add_zero, bv64_add_ofNat_eq]
      have hTotLe := hShmWf.2.2.2.2.2.2.1
      have h1 : (j + 1) * P.L.bundle.shmLayout.slotStride ≤ P.L.bundle.shmLayout.numSlots * P.L.bundle.shmLayout.slotStride :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, Nat.one_mul] at h1
      exact (hEndShmEq _ (by omega)).trans (h4_unt j (hNumSlots ▸ hj) hNotMem off hoff)
  refine hcont sEnd tr4 (by
    rw [hStepEq]
    exact ⟨by rw [hsEnd]; rfl, hEnd_inv,
      by rw [hsEnd]; simp [readReg64_writeReg64_gpr]; rfl,
      by rw [hsEnd]; simp [readReg64_writeReg64_gpr],
      hEnd_respBytes, hShmPost,
      by rw [hsEnd]; exact h4c_os.trans h4os, by rw [hsEnd]; exact h4c_dev.trans h4dev,
      h4ex, h4op, h4ld, h4cl⟩)

-- ============================================================================
-- 6. Complete `TAG_DECODE_BATCH` Body (`pcAt 292..488` → `489` / `491` / `502`)
-- ============================================================================

/-- Exact specification of the `TAG_DECODE_BATCH` body from `pcAt 292` (immediately after reading
    the 16 B batch header and `16 * items.length` item bytes into `reqBuf`):
    - On `.reject ERR_BAD_SLOT`: reaches `pcAt 489` with `LlmExecInv`, `shmUnchanged`, `os/dev/tr` unchanged.
    - On `.reject ERR_BAD_POS`: reaches `pcAt 491` with `LlmExecInv`, `shmUnchanged`, `os/dev/tr` unchanged.
    - On `.ok σ' (.decodeTokens reqId toks) expectedExecs`: reaches `pcAt 502` with
      `LlmExecInv P ctx σ' s' ...`, `x0 = respBuf`, `x1 = 20 + 4 * items.length`,
      exact `TAG_DECODE_TOKENS` bytes in `respBuf`, `llmServerShmPost`, and exact `execDelta`. -/
theorem llm_handle_decode_body_spec {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L} {done : VaneState → List VaneEffect → Prop}
    {σ : LlmServerState} {s : VaneState} {tr : List VaneEffect}
    {wBase shmBase : BitVec 64} {reqId seed : UInt64} {items : List DecodeBatchItem}
    (hLenLe : items.length ≤ spec.maxSlots)
    (hinv : LlmExecInv P ctx σ s P.L.bundle.numProgs wBase shmBase)
    (hpc : s.cpu.pc = pcAt 292)
    (hReqId : s.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec)
    (hReqCnt : s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16)) = BitVec.ofNat 32 items.length)
    (hReqItems : ∀ i (hi : i < items.length),
      s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i)) = (items[i]'hi).kvSlot.toBitVec ∧
      s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 4)) = (items[i]'hi).pos.toBitVec ∧
      s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 8)) = (items[i]'hi).token.toBitVec ∧
      s.cpu.mem.read32 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 32 + 16 * i + 12)) = (items[i]'hi).flags.toBitVec)
    (hcont : ∀ s' tr',
      (match llmServerSpecStep spec srv.execCounts σ (.decodeBatch reqId seed items) with
      | .reject errCode =>
        (errCode = ERR_BAD_SLOT ∧ s'.cpu.pc = pcAt 489 ∨ errCode = ERR_BAD_POS ∧ s'.cpu.pc = pcAt 491) ∧
        LlmExecInv P ctx σ s' P.L.bundle.numProgs wBase shmBase ∧
        s'.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec ∧
        shmUnchanged s s' ∧ s'.cpu.os = s.cpu.os ∧ s'.dev = s.dev ∧ tr' = tr
      | .ok σ' resp expectedExecs =>
        s'.cpu.pc = pcAt 502 ∧
        LlmExecInv P ctx σ' s' P.L.bundle.numProgs wBase shmBase ∧
        s'.cpu.readReg64 .x0 = llmBssAddr P.L P.L.bundle.bss.respBufOff ∧
        s'.cpu.readReg64 .x1 = BitVec.ofNat 64 (20 + 4 * items.length) ∧
        s'.cpu.mem.readBytes (llmBssAddr P.L P.L.bundle.bss.respBufOff) (20 + 4 * items.length) = encodeVaneResponse resp ∧
        llmServerShmPost spec srv.execCounts P.L.bundle.shmLayout σ (.decodeBatch reqId seed items) resp s s' ∧
        s'.cpu.os = s.cpu.os ∧ s'.dev = s.dev ∧
        accelExecCount tr' = accelExecCount tr + expectedExecs ∧
        aneOpenCount tr' = aneOpenCount tr ∧
        aneLoadCount tr' = aneLoadCount tr ∧
        aneCloseCount tr' = aneCloseCount tr) →
        VaneServerStepReachesTrace .h17 done s' tr') :
    VaneServerStepReachesTrace .h17 done s tr := by
  have hOrd := llmBss_chain_order P.L
  have hMaxLt := specValid_maxSlotsLt P.specValid
  have hTIV : TOKEN_INVALID.toNat = 2 ^ 32 - 1 := rfl
  have hReqGe := P.L.bssBounds.reqBuf_ge_decode
  have hSeenGe := P.L.bssBounds.seenSlots_ge
  have hrun := hinv.running
  have hmem := hinv.memOk
  have hcode := hmem.codeLoaded
  have hshm := hinv.shmMapped
  have hCntZE : (BitVec.ofNat 32 items.length).zeroExtend 64 = BitVec.ofNat 64 items.length := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : items.length < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : items.length < 2 ^ 64)]
  have hCfg6 := llmCfg_bss_at hmem 6 (by decide) (by rw [P.L.cfg_fields_eq]; rfl)
  -- Steps 292..294: load `reqBufAddr` and `count`, `cbz count -> err_bad_slot (489)`
  refine ls_ldr64 292 .x9 (.gpr 19#5) 0x30#64 (BitVec.ofNat 64 LLM_CFG_VADDR + 0x30#64)
    (llmBssAddr P.L P.L.bundle.bss.reqBufOff) hrun hpc hcode (by rw [hinv.x19_eq]) hCfg6.1 hCfg6.2.1 ?_
  refine ls_ldr32 293 (.gpr 25#5) .x9 0x10#64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 16))
    (BitVec.ofNat 32 items.length) (by simp [hrun]) rfl hcode
    (by simp [readReg64_writeReg64_gpr, llmBssAddr_add]) (llmBss_canRead hmem (by omega)) hReqCnt ?_
  by_cases hEmpty : items.length = 0
  · have hNil : items = [] := List.eq_nil_of_length_eq_zero hEmpty
    have hStepEq : llmServerSpecStep spec srv.execCounts σ (.decodeBatch reqId seed items) = .reject ERR_BAD_SLOT := by
      rw [hNil]; rfl
    refine ls_cbz_true 294 489 (.gpr 25#5) 0x30c#64 (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hEmpty]) ?_
    refine hcont _ tr (by
      rw [hStepEq]
      refine ⟨Or.inl ⟨rfl, rfl⟩, llmExecInv_of_unchanged hinv (by simp [hrun]) rfl rfl rfl (fun r hr => by
        rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr]),
        hReqId, llmShmUnchanged_of_readBytes hinv (llmExecInv_of_unchanged hinv (by simp [hrun]) rfl rfl rfl (fun r hr => by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [readReg64_writeReg64_gpr])) (fun _ _ => rfl),
        rfl, rfl, rfl⟩)
  · have hCntNe0 : BitVec.ofNat 64 items.length ≠ 0#64 := by
      intro h; apply hEmpty; have h1 := congrArg BitVec.toNat h
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h1; exact h1
    have hIsEmptyF : items.isEmpty = false := by
      cases items with
      | nil => simp at hEmpty
      | cons _ _ => rfl
    refine ls_cbz_false 294 (.gpr 25#5) 0x30c#64 (by simp [hrun]) rfl hcode
      (by simp [readReg64_writeReg64_gpr, hCntZE, hCntNe0]) ?_
    apply srv_with_state; intro s0 hs0
    -- Phase 1: clear seenSlots & validate slots/distinctness (295..318)
    refine dec_batch_val_slots_phase hLenLe hinv (by rw [hs0]; simp [hrun]) (by rw [hs0]; rfl)
      (by rw [hs0]; rfl) (by rw [hs0]; rfl) (by rw [hs0])
      (by rw [hs0]; simp [readReg64_writeReg64_gpr])
      (by rw [hs0]; simp [readReg64_writeReg64_gpr, hCntZE])
      (fun r hr1 hr2 hr25 => by
        have hne9 : r ≠ 9#5 := by intro h; subst h; simp at hr1
        have hne31 : r ≠ 31#5 := by intro h; subst h; simp at hr2
        rw [hs0]; simp [readReg64_writeReg64_gpr, beq_false_of_ne hne31, beq_false_of_ne hr25, beq_false_of_ne hne9])
      hReqId hReqItems ?_
    intro s2 h2_inv hOut2 h2_shmUnch h2_reqId h2os h2dev h2_x9 h2_x25 h2_items hPass1
    have hAnyEq : items.any (fun it => decide (it.kvSlot.toNat ≥ spec.maxSlots) || (σ.getSlot? it.kvSlot.toNat).isNone) =
        items.any (fun it => decide (it.kvSlot.toNat ≥ spec.maxSlots)) := by
      congr 1; funext it
      by_cases hge : it.kvSlot.toNat ≥ spec.maxSlots
      · simp [hge]
      · have hlt : it.kvSlot.toNat < spec.maxSlots := by omega
        have hget : (σ.getSlot? it.kvSlot.toNat).isNone = false := by
          unfold LlmServerState.getSlot?; rw [Array.getElem?_eq_getElem (hinv.slotsSize.symm ▸ hlt)]; rfl
        simp [hge, hget]
    cases hP1 : (items.any (fun it => decide (it.kvSlot.toNat ≥ spec.maxSlots))) || !hasDistinctDecodeSlots items with
    | true =>
      rw [hP1] at hPass1; simp only [↓reduceIte] at hPass1
      have hStepEq : llmServerSpecStep spec srv.execCounts σ (.decodeBatch reqId seed items) = .reject ERR_BAD_SLOT := by
        unfold llmServerSpecStep; dsimp only; rw [hIsEmptyF, hAnyEq]; simp only [Bool.false_or, hP1, ↓reduceIte]
      exact hcont s2 tr (by rw [hStepEq]; exact ⟨Or.inl ⟨rfl, hPass1⟩, h2_inv, h2_reqId, h2_shmUnch, h2os, h2dev, rfl⟩)
    | false =>
      rw [hP1] at hPass1; simp only [Bool.false_eq_true, ↓reduceIte] at hPass1
      rcases hPass1 with ⟨h2pc, hAllSlotsLt, hDistTrue⟩
      have hDistIdx := (hasDistinctDecodeSlots_iff items).mp hDistTrue
      -- Phase 2: validate positions/tokens/flags (318..341)
      refine dec_batch_val_pos_phase hLenLe hAllSlotsLt h2_inv h2pc h2_x9 h2_x25 h2_items ?_
      intro s3 h3_inv h3memEq h3os' h3dev' h3_x25 hPass2
      have h3os : s3.cpu.os = s.cpu.os := h3os'.trans h2os
      have h3dev : s3.dev = s.dev := h3dev'.trans h2dev
      cases hP2 : decodeBatchItemsPosOk spec σ items with
      | false =>
        rw [hP2] at hPass2; simp only [Bool.false_eq_true, ↓reduceIte] at hPass2
        have hStepEq : llmServerSpecStep spec srv.execCounts σ (.decodeBatch reqId seed items) = .reject ERR_BAD_POS := by
          unfold llmServerSpecStep; dsimp only; rw [hIsEmptyF, hAnyEq]
          simp only [Bool.false_or, hP1, Bool.false_eq_true, ↓reduceIte, hP2, Bool.not_false]
        exact hcont s3 tr (by
          rw [hStepEq]
          exact ⟨Or.inr ⟨rfl, hPass2⟩, h3_inv, h3memEq ▸ h2_reqId,
            llmShmUnchanged_of_readBytes hinv h3_inv (fun off hoff => by
              rw [h3memEq]; exact hOut2 _ fun k hk => (llmBss_addr_ne_shm hshm (by omega) hoff).symm),
            h3os, h3dev, rfl⟩)
      | true =>
        rw [hP2] at hPass2; simp only [↓reduceIte] at hPass2
        -- Phase 3: run `dec_item_loop` (341..477)
        refine ls_movz 341 (.gpr 24#5) 0#16 0 0#64 h3_inv.running hPass2 h3_inv.memOk.codeLoaded ?_
        apply srv_with_state; intro s3b hs3b
        have h3b_mem : s3b.cpu.mem = s2.cpu.mem := (by rw [hs3b]; rfl : s3b.cpu.mem = s3.cpu.mem).trans h3memEq
        have h3b_os : s3b.cpu.os = s.cpu.os := (by rw [hs3b]; rfl : s3b.cpu.os = s3.cpu.os).trans h3os
        have h3b_dev : s3b.dev = s.dev := (by rw [hs3b] : s3b.dev = s3.dev).trans h3dev
        have h3b_inv : LlmExecInv P ctx σ s3b P.L.bundle.numProgs wBase shmBase :=
          llmExecInv_of_unchanged h3_inv (by rw [hs3b]; simp [h3_inv.running]) (by rw [hs3b]; rfl) (by rw [hs3b]; rfl) (by rw [hs3b])
            (fun r hr => by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hs3b, readReg64_writeReg64_gpr])
        refine dec_item_loop_run (P := P) (ctx := ctx) (σStart := σ) (sStart := s) (wBase := wBase) (shmBase := shmBase)
          (items := items) hLenLe hinv.slotsSize hAllSlotsLt hDistIdx hP2 items.length
          (idx := 0) (σCur := σ) (toksRev := []) (execsAcc := 0) (s := s3b) (tr := tr)
          (by omega) rfl h3b_inv (fun _ _ _ => rfl) (by rw [hs3b]; rfl)
          (by rw [hs3b]; simp [readReg64_writeReg64_gpr])
          (by rw [hs3b]; simp [readReg64_writeReg64_gpr, h3_x25])
          (fun i hi => by rw [h3b_mem]; exact h2_items i hi) (fun _ hk => by omega)
          (fun _ hp => by simp at hp)
          (fun j hj _ off hoff => by
            rw [h3b_mem]
            have hTotLe := (P.L.shmLayout_eq ▸ P.shmWf).2.2.2.2.2.2.1
            have hNumSlots : P.L.bundle.shmLayout.numSlots = spec.maxSlots := by rw [← P.L.shmLayout_eq, P.shmEqSpec]; rfl
            rw [hNumSlots] at hTotLe
            have hjFit : j * P.L.bundle.shmLayout.slotStride + off < P.L.bundle.shmLayout.totalSize := by
              have h1 : (j + 1) * P.L.bundle.shmLayout.slotStride ≤ spec.maxSlots * P.L.bundle.shmLayout.slotStride :=
                Nat.mul_le_mul_right _ (by omega)
              rw [Nat.add_mul, Nat.one_mul] at h1; omega
            exact hOut2 _ fun k hk => (llmBss_addr_ne_shm hshm (by omega) hjFit).symm) ?_
        intro σFin toksFin execsFin s4 tr4 hRunBatch hToksLen h4_inv h4pc h4_x25 h4_reqUnch h4_respToks
          h4_wr h4_unt h4os' h4dev' h4ex h4op h4ld h4cl
        simp only [List.drop_zero, Nat.add_zero] at hRunBatch h4ex
        have h4_reqId : s4.cpu.mem.read64 (llmBssAddr P.L (P.L.bundle.bss.reqBufOff + 8)) = reqId.toBitVec := by
          rw [← h2_reqId, ← h3b_mem]
          refine read64_eq_of_read8 fun k hk => ?_
          rw [llmBssAddr_add]; exact h4_reqUnch _ (by omega) (by omega)
        have hStepEq : llmServerSpecStep spec srv.execCounts σ (.decodeBatch reqId seed items) =
            .ok σFin (.decodeTokens reqId toksFin) execsFin := by
          unfold llmServerSpecStep; dsimp only; rw [hIsEmptyF, hAnyEq]
          simp only [Bool.false_or, hP1, Bool.false_eq_true, ↓reduceIte, hP2, Bool.not_true, hRunBatch]
        -- Phase 4: write 20 B `TAG_DECODE_TOKENS` header & finish (477..488 → 502)
        exact dec_batch_write_resp_phase hLenLe hToksLen hAllSlotsLt hinv h4_inv h4pc h4_x25 h4_reqId
          h4_respToks h4_wr h4_unt (h4os'.trans h3b_os) (h4dev'.trans h3b_dev) h4ex h4op h4ld h4cl hStepEq hcont

end Vane.Proofs.Elf.LlmDecodeBatch
