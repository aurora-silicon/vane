module

public import Vane.Elf.LlmServerEmit
import Vane.Proofs.Elf.Llm.TopK.Props
import Vane.Proofs.E2E
import Vane.Proofs.E2E.Surface
import Vane.Proofs.VerifyChain
import Vane.Proofs.ConcurrentSync.Core
import Vane.Proofs.Elf.Server.ExecBridge
import all Vane.Elf.LlmBundle
import all Vane.Elf.LlmServerEmit
import all Vane.Proofs.E2E.Surface
import Vane.Proofs.Elf.Llm.SpecPropsHelpers

public section

/-!
# Pure Spec Properties for Persistent Multi-Slot LLM Servers (`Vane.Proofs.Elf.LlmSpecProps`)

Proves the pure specification properties required by `Vane.Spec.S_compileLlmToServerElf_e2e_sound`:
1. `llmShmSlotLayout_wellFormed`: `shmSlotLayoutWellFormed (llmShmSlotLayout maxSlots topK)`.
2. `llmDecodeBatch_batchNonInterference`: complete proof of `Vane.Spec.BatchNonInterference`
   across `(pos, kCache, vCache, lastTopK)`.
3. `validateLlmModelSpec_ok_valid`, `compileOneLlmChunk_chunkTotal`, and
   `compileLlmToServerElf_chunksTotal` (including `LlmModelChunksTotal spec` lifted from
   `Vane.Proofs.E2E.compileOnnxBytes_e2e_sound`).
-/

namespace Vane.Proofs.Elf.LlmSpecProps

open Vane.Float16
open Vane.Pe
open Vane.Ane
open Vane.Hwx
open Vane.IR
open Vane.Verify
open Vane.Backend.Partition
open Vane.VerifyChain
open Vane.UnifiedChain
open Vane.Frontend.Lower
open Vane.Elf
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Spec.Drivers.AneH17
open Vane.Proofs
open Vane.Proofs.E2E
open Vane.Proofs.Elf.LlmTopKProps
open Vane.Proofs.Elf.ServerExecBridge

/-- `llmShmSlotLayout maxSlots topK` is unconditionally well-formed for `2 ≤ maxSlots` and `1 ≤ topK`. -/
theorem llmShmSlotLayout_wellFormed {maxSlots topK : Nat}
    (hSlots : 2 ≤ maxSlots) (_hTopK : 1 ≤ topK) :
    shmSlotLayoutWellFormed (llmShmSlotLayout maxSlots topK) := by
  unfold shmSlotLayoutWellFormed llmShmSlotLayout
  dsimp only
  have hOutGe : LLM_SHM_HEADER_BYTES + LLM_TOPK_ENTRY_BYTES * topK ≤
      alignUp64 (LLM_SHM_HEADER_BYTES + LLM_TOPK_ENTRY_BYTES * topK) := alignUp64_ge _
  have hHdr : LLM_SHM_HEADER_BYTES = 16 := rfl
  have hEnt : LLM_TOPK_ENTRY_BYTES = 8 := rfl
  have hRes : LLM_SHM_RESERVED_IN_BYTES = 64 := rfl
  refine ⟨hSlots, by omega, by omega, Or.inl (by omega), by omega, by omega,
    alignUp16K_ge _, alignUp16K_mod _⟩

-- ============================================================================
-- 2. Full Proof of `BatchNonInterference` (`llmDecodeBatch_batchNonInterference`)
-- ============================================================================

/-- Complete multi-slot `DECODE_BATCH` non-interference proof across `(pos, kCache, vCache, lastTopK)`
    matching `Vane.Spec.S_compileLlmToServerElf_e2e_sound`. -/
theorem llmDecodeBatch_batchNonInterference (spec : LlmModelSpec) (counts : LlmExecPlanCounts) :
    BatchNonInterference
      (slotView := fun σ slot => σ.getSlot? slot.toNat)
      (validState := fun σ => σ.slots.size = spec.maxSlots)
      (llmDecodeBatchForNonInterference spec counts) := by
  intro σ seed items σ' toks hVal hPw hOk
  unfold llmDecodeBatchForNonInterference at hOk
  cases hStep : llmServerSpecStep spec counts σ (.decodeBatch 0 seed items) with
  | reject e => rw [hStep] at hOk; cases hOk
  | ok σ1 resp execs =>
    rw [hStep] at hOk
    cases resp with
    | slotDone _ _ | prefillOk _ _ _ | freeOk _ _ | err _ _ => cases hOk
    | decodeTokens _ toks1 =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at hOk
      rcases hOk with ⟨rfl, rfl⟩
      dsimp only [llmServerSpecStep] at hStep
      split at hStep
      · cases hStep
      · split at hStep
        · cases hStep
        · rename_i hNotBadSlot hNotBadPos
          cases hRun : runDecodeBatchItemsAux spec counts σ [] 0 items with
          | none => rw [hRun] at hStep; cases hStep
          | some res =>
            rcases res with ⟨σ2, toks2, execs2⟩
            rw [hRun] at hStep
            simp only [ServerStepOutcome.ok.injEq, VaneResponse.decodeTokens.injEq] at hStep
            rcases hStep with ⟨rfl, ⟨_, rfl⟩, rfl⟩
            obtain ⟨hLen, _, hPres, hItems⟩ :=
              runDecodeBatchItemsAux_props spec counts items σ σ2 [] toks2 0 execs2 hPw hRun
            have hPosOk : decodeBatchItemsPosOk spec σ items = true := by
              cases hp : decodeBatchItemsPosOk spec σ items with
              | true => rfl
              | false => simp [hp] at hNotBadPos
            have hSlotsOk :
                items.any (fun it => it.kvSlot.toNat ≥ spec.maxSlots || (σ.getSlot? it.kvSlot.toNat).isNone) = false := by
              cases ha : items.any (fun it => it.kvSlot.toNat ≥ spec.maxSlots || (σ.getSlot? it.kvSlot.toNat).isNone) with
              | false => rfl
              | true => simp [ha] at hNotBadSlot
            refine ⟨by simpa using hLen, hPres, fun i σSingle hValS hViewEq => ?_⟩
            obtain ⟨slot, slot', outTok, stepExecs, hGet, hOne, hTok, hFin⟩ := hItems i
            have hGetS : σSingle.getSlot? (items[i.val]'i.isLt).kvSlot.toNat = some slot := hViewEq.trans hGet
            have hItemLt : (items[i.val]'i.isLt).kvSlot.toNat < spec.maxSlots := by
              have h1 := List.any_eq_false.mp hSlotsOk (items[i.val]'i.isLt) (List.getElem_mem i.isLt)
              cases hge : decide ((items[i.val]'i.isLt).kvSlot.toNat ≥ spec.maxSlots) with
              | false => exact Nat.lt_of_not_ge (of_decide_eq_false hge)
              | true => simp [hge] at h1
            have hItemPos := (decodeBatchItemsPosOk_forall spec σ items).mp hPosOk (items[i.val]'i.isLt) (List.getElem_mem i.isLt)
            rcases hItemPos with ⟨slot0, hGet0, hPosEq, hPosLt, hTokLt, hFlags0⟩
            have hSlotEq : slot0 = slot := Option.some.inj (hGet0.symm.trans hGet)
            subst hSlotEq
            have hSlotLtS : (items[i.val]'i.isLt).kvSlot.toNat < σSingle.slots.size := by omega
            refine ⟨σSingle.setSlot (items[i.val]'i.isLt).kvSlot.toNat slot', outTok, ?_, by simpa using hTok, ?_⟩
            · unfold llmDecodeBatchForNonInterference llmServerSpecStep
              dsimp only
              have hCheck1 :
                  ([items[i.val]'i.isLt].isEmpty ||
                   [items[i.val]'i.isLt].any (fun it => it.kvSlot.toNat ≥ spec.maxSlots || (σSingle.getSlot? it.kvSlot.toNat).isNone) ||
                   !hasDistinctDecodeSlots [items[i.val]'i.isLt]) = false := by
                have hgt : ¬ (items[i.val]'i.isLt).kvSlot.toNat ≥ spec.maxSlots := by omega
                simp [hgt, hGetS, hasDistinctDecodeSlots, hasDistinctU32Aux]
              have hCheck2 : (!decodeBatchItemsPosOk spec σSingle [items[i.val]'i.isLt]) = false := by
                simp only [Bool.not_eq_false']
                rw [decodeBatchItemsPosOk_forall]
                intro it hit
                simp only [List.mem_singleton] at hit; subst hit
                exact ⟨slot0, hGetS, hPosEq, hPosLt, hTokLt, hFlags0⟩
              change (match (if ([items[i.val]'i.isLt].isEmpty ||
                   [items[i.val]'i.isLt].any (fun it => it.kvSlot.toNat ≥ spec.maxSlots || (σSingle.getSlot? it.kvSlot.toNat).isNone) ||
                   !hasDistinctDecodeSlots [items[i.val]'i.isLt]) = true then
                ServerStepOutcome.reject ERR_BAD_SLOT
              else if (!decodeBatchItemsPosOk spec σSingle [items[i.val]'i.isLt]) = true then
                ServerStepOutcome.reject ERR_BAD_POS
              else match runDecodeBatchItemsAux spec counts σSingle [] 0 [items[i.val]'i.isLt] with
                | some (σ', toks, execs) => ServerStepOutcome.ok σ' (VaneResponse.decodeTokens 0 toks) execs
                | none => ServerStepOutcome.reject ERR_BAD_POS) with
              | ServerStepOutcome.ok σ' (VaneResponse.decodeTokens _ toks) _ => Except.ok (σ', toks)
              | ServerStepOutcome.ok _ _ _ => Except.error ERR_BAD_TAG
              | ServerStepOutcome.reject errCode => Except.error errCode) = _
              rw [hCheck1, hCheck2]
              simp only [Bool.false_eq_true, ↓reduceIte]
              unfold runDecodeBatchItemsAux
              have hOne' : runDecodeOneToken spec counts slot0
                  (items[i.val]'i.isLt).pos.toNat (items[i.val]'i.isLt).token.toNat
                  ((items[i.val]'i.isLt).flags &&& DECODE_FLAG_NO_LOGITS != 0) =
                  some (slot', outTok, stepExecs) := hOne
              rw [hGetS]; dsimp only
              rw [hOne']; dsimp only
              simp [runDecodeBatchItemsAux]
            · dsimp only
              rw [hFin]
              exact (getSlot_setSlot_self σSingle hSlotLtS slot').symm

-- ============================================================================
-- 3. `validateLlmModelSpec`, `compileOneLlmChunk`, & `compileLlmToServerElf_chunksTotal`
-- ============================================================================

/-- Soundness of computable `validateLlmModelSpec` against `Vane.Spec.LlmModelSpec.Valid`. -/
theorem validateLlmModelSpec_ok_valid {spec : LlmModelSpec}
    (h : validateLlmModelSpec spec = .ok ()) : spec.Valid := by
  unfold validateLlmModelSpec at h
  obtain ⟨h1, h⟩ := ite_err_ok h
  obtain ⟨h2, h⟩ := ite_err_ok h
  obtain ⟨h3, h⟩ := ite_err_ok h
  obtain ⟨h4, h⟩ := ite_err_ok h
  obtain ⟨h5, h⟩ := ite_err_ok h
  obtain ⟨h6, h⟩ := ite_err_ok h
  obtain ⟨h7, h⟩ := ite_err_ok h
  obtain ⟨h8, h⟩ := ite_err_ok h
  obtain ⟨h9, h⟩ := ite_err_ok h
  obtain ⟨h10, h⟩ := ite_err_ok h
  obtain ⟨h11, h⟩ := ite_err_ok h
  obtain ⟨h12, h⟩ := ite_err_ok h
  obtain ⟨h13, h⟩ := ite_err_ok h
  obtain ⟨h14, h⟩ := ite_err_ok h
  obtain ⟨h15, h⟩ := ite_err_ok h
  obtain ⟨h16, h⟩ := ite_err_ok h
  obtain ⟨h17, h⟩ := ite_err_ok h
  obtain ⟨h18, h⟩ := ite_err_ok h
  obtain ⟨h19, h⟩ := ite_err_ok h
  obtain ⟨h20, _⟩ := ite_err_ok h
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false',
    beq_eq_false_iff_ne, bne_eq_false_iff_eq, decide_eq_false_iff_not] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h12 h13 h14 h15 h16 h17 h18 h19 h20
  have hClean : ∀ ba, fp16TableCleanBool ba = true → fp16TableClean ba := by
    intro ba hb
    unfold fp16TableCleanBool at hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hb
    exact ⟨hb.1, fun i hi => fp16TableCleanBoolAux_sound ba 0 hb.2 i (Nat.zero_le _) hi⟩
  have hEmb : fp16TableClean spec.embedTable := hClean _ h17
  have hCos : fp16TableClean spec.cosTable := hClean _ h18
  have hSin : fp16TableClean spec.sinTable := hClean _ h19
  have hMask : isF16NaN spec.maskFP16 = false ∧ neNorm spec.maskFP16 = spec.maskFP16 := by
    unfold isCleanFp16Word at h20
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at h20
    exact h20
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_, h12.2, ?_, h13.2,
    h14, h15, h16, hEmb, hCos, hSin, hMask.1, hMask.2⟩
  · by_cases hpe : spec.prefillChunks.isEmpty = true
    · simp only [hpe, ↓reduceIte]
      simp only [hpe, Bool.true_and, bne_eq_false_iff_eq] at h10
      exact h10
    · have hpeF : spec.prefillChunks.isEmpty = false := Bool.eq_false_iff.mpr hpe
      simp only [hpeF, Bool.false_eq_true, ↓reduceIte]
      simp only [hpeF, Bool.not_false, Bool.true_and, Bool.or_eq_false_iff,
        decide_eq_false_iff_not, Bool.not_eq_false'] at h11
      exact ⟨by omega, by omega, by omega, h11.2⟩
  · simp [h12.1]
  · simp [h13.1]

private theorem checkExpectedDimsAux_eq {kind : String} {a e : List (Nat × Nat × Nat)} {idx : Nat}
    (h : checkExpectedDimsAux kind a e idx = .ok ()) : a = e := by
  induction a generalizing e idx with
  | nil => cases e with | nil => rfl | cons _ _ => simp [checkExpectedDimsAux] at h
  | cons x xr ih =>
    cases e with
    | nil => simp [checkExpectedDimsAux] at h
    | cons y yr =>
      unfold checkExpectedDimsAux at h
      split at h
      · cases h
      · rename_i hne
        have hxy : x = y := by simpa [bne_iff_ne] using hne
        rw [hxy, ih h]

private theorem collectInputMetaAux_dims (inputs : List ChainInputInfo) (idx : Nat)
    (accDims : List (Nat × Nat × Nat)) (accBytes : List Nat)
    (outDims : Array (Nat × Nat × Nat)) (outBytes : Array Nat)
    (h : collectInputMetaAux inputs idx accDims accBytes = .ok (outDims, outBytes)) :
    outDims.toList = accDims.reverse ++ inputs.map (fun inp => (inp.shape.c, inp.shape.h, inp.shape.w)) ∧
    (∀ inp ∈ inputs, inp.shape.n = 1) := by
  induction inputs generalizing idx accDims accBytes with
  | nil =>
    simp only [collectInputMetaAux, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; simp
  | cons inp rest ih =>
    unfold collectInputMetaAux at h
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · rename_i hn1 _
        obtain ⟨hdims, hrest⟩ := ih (idx + 1) _ _ h
        have hn : inp.shape.n = 1 := by simpa [bne_iff_ne] using hn1
        refine ⟨by simpa [List.reverse_cons, List.append_assoc] using hdims, fun x hx => ?_⟩
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact hn
        · exact hrest x hx'

private theorem collectOutputRefsAux_eq (stages : Array CompiledStage)
    (stagePlans : Array CompiledStagePlan) (outs : List ChainOutputRef) (idx : Nat)
    (accDims : List (Nat × Nat × Nat)) (accRefs : List (Nat × Nat × Nat × Nat))
    (outDims : Array (Nat × Nat × Nat)) (outRefs : Array (Nat × Nat × Nat × Nat))
    (h : collectOutputRefsAux stages stagePlans outs idx accDims accRefs = .ok (outDims, outRefs)) :
    ∃ (hSz : outDims.size = accDims.length + outs.length),
      ∀ k (hk : k < outs.length),
        ∃ (hs : (outs[k]'hk).stageIdx < stages.size)
          (ho : (outs[k]'hk).outputIdx < (stages[(outs[k]'hk).stageIdx]'hs).outputs.size),
          let sh := ((stages[(outs[k]'hk).stageIdx]'hs).outputs[(outs[k]'hk).outputIdx]'ho).shape
          sh.n = 1 ∧
          outDims[accDims.length + k]'(by omega) = (sh.c, sh.h, sh.w) := by
  have hpref : ∀ (os : List ChainOutputRef) (ix : Nat) (ad : List (Nat × Nat × Nat))
      (ar : List (Nat × Nat × Nat × Nat)),
      collectOutputRefsAux stages stagePlans os ix ad ar = .ok (outDims, outRefs) →
      outDims.size = ad.length + os.length ∧
      outDims.toList.take ad.length = ad.reverse := by
    intro os
    induction os with
    | nil =>
      intro ix ad ar h0
      simp only [collectOutputRefsAux, Except.ok.injEq, Prod.mk.injEq] at h0
      rw [← h0.1]
      refine ⟨by simp, ?_⟩
      rw [List.toList_toArray]
      have hlen : ad.length = ad.reverse.length := (List.length_reverse).symm
      rw [hlen, List.take_length]
    | cons x xr ihx =>
      intro ix ad ar h0
      unfold collectOutputRefsAux at h0
      cases h1 : stages[x.stageIdx]? with
      | none => rw [h1] at h0; cases h0
      | some st1 =>
        cases h2 : stagePlans[x.stageIdx]? with
        | none => rw [h1, h2] at h0; cases h0
        | some sp1 =>
          rw [h1, h2] at h0; dsimp only at h0
          cases h3 : st1.outputs[x.outputIdx]? with
          | none => rw [h3] at h0; cases h0
          | some oi1 =>
            cases h4 : sp1.outputSlices[x.outputIdx]? with
            | none => rw [h3, h4] at h0; cases h0
            | some sl1 =>
              rcases sl1 with ⟨r1, s1⟩
              rw [h3, h4] at h0; dsimp only at h0
              split at h0
              · cases h0
              · split at h0
                · cases h0
                · obtain ⟨hsz, ht⟩ := ihx (ix + 1) _ _ h0
                  have htk := congrArg (List.take ad.length) ht
                  simp only [List.length_cons, List.take_take,
                    Nat.min_eq_left (Nat.le_succ ad.length),
                    List.reverse_cons] at htk
                  rw [List.take_append_of_le_length (by simp)] at htk
                  have htr : ad.reverse.take ad.length = ad.reverse := by
                    rw [show ad.length = ad.reverse.length from (List.length_reverse).symm, List.take_length]
                  rw [htr] at htk
                  exact ⟨by simp only [List.length_cons] at hsz ⊢; omega, htk⟩
  induction outs generalizing idx accDims accRefs with
  | nil =>
    simp only [collectOutputRefsAux, Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact ⟨by simp, fun k hk => by simp at hk⟩
  | cons o rest ih =>
    unfold collectOutputRefsAux at h
    cases hs : stages[o.stageIdx]? with
    | none => rw [hs] at h; cases h
    | some st =>
      cases hsp : stagePlans[o.stageIdx]? with
      | none => rw [hs, hsp] at h; cases h
      | some sp =>
        rw [hs, hsp] at h; dsimp only at h
        cases ho : st.outputs[o.outputIdx]? with
        | none => rw [ho] at h; cases h
        | some outInfo =>
          cases hsl : sp.outputSlices[o.outputIdx]? with
          | none => rw [ho, hsl] at h; cases h
          | some sl =>
            rcases sl with ⟨relOff, sz⟩
            rw [ho, hsl] at h; dsimp only at h
            split at h
            · cases h
            · split at h
              · cases h
              · rename_i hn1 _
                have hn : outInfo.shape.n = 1 := by simpa [bne_iff_ne] using hn1
                obtain ⟨hsz, hrest⟩ := ih (idx + 1) _ _ h
                have hsz' : outDims.size = accDims.length + (o :: rest).length := by
                  simp only [List.length_cons] at hsz ⊢; omega
                refine ⟨hsz', fun k hk => ?_⟩
                cases k with
                | zero =>
                  obtain ⟨hsLt, hsEq⟩ := Array.getElem?_eq_some_iff.mp hs
                  obtain ⟨hoLt, hoEq⟩ := Array.getElem?_eq_some_iff.mp ho
                  have hoLt' : o.outputIdx < (stages[o.stageIdx]'hsLt).outputs.size := by rw [hsEq]; exact hoLt
                  have hoEq' : (stages[o.stageIdx]'hsLt).outputs[o.outputIdx]'hoLt' = outInfo := by
                    have hc : ∀ {a b : CompiledStage} (he : a = b) (j : Nat) (h1 : j < a.outputs.size) (h2 : j < b.outputs.size),
                        a.outputs[j]'h1 = b.outputs[j]'h2 := by intro a b he; subst he; intros; rfl
                    exact (hc hsEq o.outputIdx hoLt' hoLt).trans hoEq
                  have ht := (hpref rest (idx + 1) ((outInfo.shape.c, outInfo.shape.h, outInfo.shape.w) :: accDims) _ h).2
                  simp only [List.length_cons] at ht
                  have hget : outDims[accDims.length]'(by omega) = (outInfo.shape.c, outInfo.shape.h, outInfo.shape.w) := by
                    have h1 : (outDims.toList.take (accDims.length + 1))[accDims.length]? =
                        some (outInfo.shape.c, outInfo.shape.h, outInfo.shape.w) := by
                      rw [ht, List.reverse_cons, List.getElem?_append_right (by simp)]
                      simp
                    rw [List.getElem?_take_of_lt (by omega), Array.getElem?_toList,
                        Array.getElem?_eq_getElem (by omega), Option.some.injEq] at h1
                    exact h1
                  dsimp only [List.getElem_cons_zero]
                  refine ⟨hsLt, hoLt', by rw [hoEq']; exact hn, by rw [hoEq']; simpa using hget⟩
                | succ k' =>
                  have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
                  obtain ⟨hsLt, hoLt, hn', hd'⟩ := hrest k' hk'
                  refine ⟨hsLt, hoLt, hn', ?_⟩
                  simpa [List.length_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hd'

private theorem verifiedChain_inputs_dims (vc : VerifiedChain) (fullDesc : MultiDagAneDesc)
    (hFullExt : extractMultiDagAne? vc.prog = some fullDesc) :
    ∃ hInSz : vc.part.inputs.size = fullDesc.runtimeInputs.size,
      ∀ gi (hgi : gi < fullDesc.runtimeInputs.size),
        shape4DToDims (vc.part.inputs[gi]'(hInSz.symm ▸ hgi)).shape =
          (fullDesc.runtimeInputs[gi]'hgi).dims := by
  have hVal := vc.valid
  unfold validatePartitionedChain at hVal
  refine eb_guard hVal fun _ h0 => eb_guard h0 fun _ h1 => ?_
  by_cases hNE : vc.part.stages.size ≥ 1
  · simp only [hNE, ↓reduceDIte] at h1
    refine eb_guard_beq h1 fun hSzEq h2 => eb_ok h2 fun ⟨⟩ hInAux _ => ?_
    have hInElim : ∀ (rem k : Nat), rem = (runtimeGraphInputs vc.prog).size - k →
        validateChainInputsAux (runtimeGraphInputs vc.prog) vc.part k = .ok () →
        ∀ j (hj : j < (runtimeGraphInputs vc.prog).size), k ≤ j →
          ∃ sh, tensorTypeToShape4D ((runtimeGraphInputs vc.prog)[j]'hj).2.2
            s!"verifyChain: input[{j}] '{((runtimeGraphInputs vc.prog)[j]'hj).2.1}'" = .ok sh ∧
            (vc.part.inputs[j]'(hSzEq.symm ▸ hj)).shape = sh := by
      intro rem; induction rem with
      | zero => intro k hr _ j hj hk; omega
      | succ r ih =>
        intro k hr hk j hj hkj
        have hkLt : k < (runtimeGraphInputs vc.prog).size := by omega
        unfold validateChainInputsAux at hk
        simp only [hkLt, ↓reduceDIte] at hk
        refine eb_ok hk fun sh hSh hk1 => eb_guard_beq hk1 fun _ hk2 => ?_
        have hpk : k < vc.part.inputs.size := hSzEq.symm ▸ hkLt
        simp only [hpk, ↓reduceDIte] at hk2
        refine eb_guard hk2 fun hShapeBool hk3 => eb_guard hk3 fun _ hkNext => ?_
        by_cases hjk : j = k
        · subst hjk; exact ⟨sh, hSh, shape4D_beq_eq hShapeBool⟩
        · exact ih (k + 1) (by omega) hkNext j hj (by omega)
    obtain ⟨fullInps, _, _, _, hInps, _, _, hInpsArr, _, _⟩ := extractMultiDagAne_components hFullExt
    obtain ⟨hRtLen, hRtAt⟩ := extractDagInputsWithStatic_runtime_getElem hInps
    have hRtArr : fullDesc.runtimeInputs.toList = fullInps.filter (!·.isStatic) := by
      unfold MultiDagAneDesc.runtimeInputs runtimeDagInputs
      rw [hInpsArr, Array.toList_filter]
    have hRtRaw : (runtimeGraphInputs vc.prog).toList =
        vc.prog.graph.inputs.toList.filter (fun e => !vc.prog.staticConsts.toList.any (fun p => p.1 == e.1)) := by
      unfold runtimeGraphInputs isStaticInputVid; simp
    have hRtSzEq : fullDesc.runtimeInputs.size = (runtimeGraphInputs vc.prog).size := by
      have h1 := congrArg List.length hRtArr
      have h2 := congrArg List.length hRtRaw
      simp only [Array.length_toList] at h1 h2; omega
    refine ⟨hSzEq.trans hRtSzEq.symm, fun gi hgi => ?_⟩
    have hgiRt : gi < (runtimeGraphInputs vc.prog).size := hRtSzEq ▸ hgi
    obtain ⟨sh, hSh, hShapeEq⟩ := hInElim (runtimeGraphInputs vc.prog).size 0 (Nat.sub_zero _) hInAux gi hgiRt (Nat.zero_le _)
    have hgiRaw : gi < (vc.prog.graph.inputs.toList.filter (fun e => !vc.prog.staticConsts.toList.any (fun p => p.1 == e.1))).length := by
      rw [← hRtRaw, Array.length_toList]; exact hgiRt
    have hParse := (hRtAt gi hgiRaw).2
    have hRtElemEq : (fullInps.filter (!·.isStatic))[gi]'(hRtLen.symm ▸ hgiRaw) = fullDesc.runtimeInputs[gi]'hgi := by
      have hcongr : ∀ {l1 l2 : List DagAneInput} (he : l1 = l2) (idx : Nat) (h1 : idx < l1.length) (h2 : idx < l2.length),
          l1[idx]'h1 = l2[idx]'h2 := by intro l1 l2 he; subst he; intros; rfl
      exact (hcongr hRtArr gi (by simp [hgi]) (hRtLen.symm ▸ hgiRaw)).symm
    have hRawElemEq : (vc.prog.graph.inputs.toList.filter (fun e => !vc.prog.staticConsts.toList.any (fun p => p.1 == e.1)))[gi]'hgiRaw =
        (runtimeGraphInputs vc.prog)[gi]'hgiRt := by
      have hcongr : ∀ {l1 l2 : List (ValueId × String × TensorType)} (he : l1 = l2) (idx : Nat) (h1 : idx < l1.length) (h2 : idx < l2.length),
          l1[idx]'h1 = l2[idx]'h2 := by intro l1 l2 he; subst he; intros; rfl
      exact (hcongr hRtRaw gi (by simp [hgiRt]) hgiRaw).symm
    rw [hRtElemEq, hRawElemEq] at hParse
    rw [hShapeEq]
    exact shape4DToDims_eq_of_parseDims4D hSh hParse
  · simp only [hNE, ↓reduceDIte] at h1; cases h1

/-- Lift `compileOneLlmChunk rawOnnx opts expectedInDims expectedOutDims = .ok plan` to
    `Vane.Spec.LlmChunkTotal` via `Vane.Proofs.E2E.compileOnnxBytes_e2e_sound`. -/
theorem compileOneLlmChunk_chunkTotal {rawOnnx : ByteArray} {opts : CompileOnnxOpts}
    {expectedInDims expectedOutDims : Array (Nat × Nat × Nat)} {plan : CompiledChunkPlan}
    (hCompChunk : compileOneLlmChunk rawOnnx opts expectedInDims expectedOutDims = .ok plan) :
    LlmChunkTotal rawOnnx opts
      (expectedInDims.toList.map fun t => { c := t.1, h := t.2.1, w := t.2.2 })
      (expectedOutDims.toList.map fun t => { c := t.1, h := t.2.1, w := t.2.2 }) := by
  have ⟨d, hRaw, hInCheck, hOutCheck⟩ :
      ∃ d, compileOneLlmChunkRaw rawOnnx opts = .ok d ∧
        checkExpectedDimsAux "input" d.inputDims.toList expectedInDims.toList 0 = .ok () ∧
        checkExpectedDimsAux "output" d.outputDims.toList expectedOutDims.toList 0 = .ok () := by
    unfold compileOneLlmChunk at hCompChunk
    split at hCompChunk
    · cases hCompChunk
    · rename_i d hR
      split at hCompChunk
      · cases hCompChunk
      · split at hCompChunk
        · cases hCompChunk
        · rename_i hIC
          split at hCompChunk
          · cases hCompChunk
          · split at hCompChunk
            · cases hCompChunk
            · rename_i hOC
              exact ⟨d, hR, hIC, hOC⟩
  unfold compileOneLlmChunkRaw at hRaw
  split at hRaw
  · cases hRaw
  · split at hRaw
    · cases hRaw
    · obtain ⟨chain, hComp, h1⟩ := except_bind_ok hRaw
      cases hKind : chain.kind with
      | spatialTile _ => rw [hKind] at h1; cases h1
      | dag vc =>
        rw [hKind] at h1; dsimp only at h1
        split at h1
        · cases h1
        · split at h1
          · cases h1
          · obtain ⟨⟨inDims, inBytes⟩, hInMeta, h2⟩ := except_bind_ok h1
            obtain ⟨stagePlans, _, h4⟩ := except_bind_ok h2
            obtain ⟨⟨outDims, outRefs⟩, hOutMeta, h5⟩ := except_bind_ok h4
            have hdEq := (Except.ok.inj h5).symm
            subst hdEq
            have hInEq : inDims.toList = expectedInDims.toList := checkExpectedDimsAux_eq hInCheck
            have hOutEq : outDims.toList = expectedOutDims.toList := checkExpectedDimsAux_eq hOutCheck
            obtain ⟨hInList, _⟩ := collectInputMetaAux_dims vc.part.inputs.toList 0 [] [] inDims inBytes hInMeta
            obtain ⟨hOutSz, hOutAt⟩ := collectOutputRefsAux_eq vc.part.stages stagePlans vc.part.outputs.toList 0 [] [] outDims outRefs hOutMeta
            obtain ⟨model, inSpecs, fullDesc, hParse, hInSpecs, hFullExt, hRtInSz, hRtInDims⟩ :=
              compileOnnxBytes_dag_desc_inputs hComp hKind
            obtain ⟨hVcInSz, hVcInDims⟩ := verifiedChain_inputs_dims vc fullDesc hFullExt
            have hInSpecsSz : inSpecs.size = expectedInDims.size := by
              have hlen := congrArg List.length hInEq
              rw [hInList] at hlen
              simp only [List.reverse_nil, List.nil_append, List.length_map, Array.length_toList] at hlen
              omega
            intro inputs hSurfsIn hNN hNorm
            rcases hSurfsIn with ⟨hInSz, hSurfAt⟩
            have hValid : ValidOnnxInputs rawOnnx opts inputs := by
              refine ⟨model, inSpecs, hParse, hInSpecs, by simpa [hInSpecsSz] using hInSz, fun i => ?_⟩
              have hiExp : i.val < expectedInDims.size := hInSpecsSz ▸ i.isLt
              have hiRt : i.val < fullDesc.runtimeInputs.size := hRtInSz.symm ▸ i.isLt
              have hiPart : i.val < vc.part.inputs.size := hVcInSz.symm ▸ hiRt
              have hDimRt : (inSpecs[i]'i.isLt).dims = shape4DToDims (vc.part.inputs[i.val]'hiPart).shape :=
                (hRtInDims i.val hiRt).symm.trans (hVcInDims i.val hiRt).symm
              have hTrip : ((vc.part.inputs[i.val]'hiPart).shape.c,
                  (vc.part.inputs[i.val]'hiPart).shape.h,
                  (vc.part.inputs[i.val]'hiPart).shape.w) = expectedInDims[i.val]'hiExp := by
                have hcongr : ∀ {l1 l2 : List (Nat × Nat × Nat)} (he : l1 = l2) (j : Nat) (h1 : j < l1.length) (h2 : j < l2.length),
                    l1[j]'h1 = l2[j]'h2 := by intro l1 l2 he; subst he; intros; rfl
                have hcomb : vc.part.inputs.toList.map (fun inp => (inp.shape.c, inp.shape.h, inp.shape.w)) = expectedInDims.toList := by
                  simpa [List.reverse_nil] using hInList.symm.trans hInEq
                have h1 := hcongr hcomb i.val (by simp [hiPart]) (by simp [hiExp])
                simpa using h1
              have hDimEq : (inSpecs[i]'i.isLt).dims =
                  { c := (expectedInDims[i.val]'hiExp).1, h := (expectedInDims[i.val]'hiExp).2.1,
                    w := (expectedInDims[i.val]'hiExp).2.2 } := by
                rw [hDimRt]; exact dimsTriple_to_tensorDims_eq _ _ hTrip
              have hSurf := hSurfAt ⟨i.val, by simp [hiExp]⟩
              unfold SurfaceHasDims at hSurf
              have hDimAt : (expectedInDims.toList.map fun p => ({ c := p.1, h := p.2.1, w := p.2.2 } : TensorDims))[i.val]'(by simp [hiExp]) =
                  { c := (expectedInDims[i.val]'hiExp).1, h := (expectedInDims[i.val]'hiExp).2.1,
                    w := (expectedInDims[i.val]'hiExp).2.2 } := by
                simp [List.getElem_map, Array.getElem_toList]
              rw [hDimEq, ← hDimAt]
              exact hSurf
            refine ⟨hValid, ?_⟩
            obtain ⟨fullDesc2, hFullExt2, xs, hFrameEq, hLiftNN, hLiftNorm, _, _⟩ :=
              compileOnnxBytes_dag_input_bridge hComp hKind hValid
            rw [hFullExt] at hFullExt2; cases hFullExt2
            have hDag : MultiDagAneProgram vc.prog := by simp [MultiDagAneProgram, hFullExt]
            have hFullEq : multiDagAneDesc vc.prog hDag = fullDesc :=
              Option.some.inj ((extractMultiDagAne_eq_some_desc hDag).symm.trans hFullExt)
            obtain ⟨stageSummaries, stageFps, _, _, _, _, _, _, _, hStageOk⟩ :=
              verifiedChain_stages_exec_plan vc fullDesc hFullExt xs
                (fun _ => hLiftNN hNN) (fun _ => hLiftNorm hNorm)
            have hExSched : ∀ s : Fin vc.part.stages.size,
                ∃ (tr : List MicroOp) (stEnd : ConcState),
                  ConcTrace (stageFps s) initConcState tr stEnd ∧ allDone (stageFps s).size stEnd := fun s =>
              exists_complete_concTrace (verifyHwxTasksWithFootprints_props _ _ _ _ (hStageOk s).2.2.1).2.1
            let stageTraces : Array (List MicroOp) := Array.ofFn fun s => Classical.choose (hExSched s)
            have hStepCnt : unifiedChainStepCount chain = vc.part.stages.size := by
              unfold unifiedChainStepCount; rw [hKind]
            have hValidSched : ValidCompleteSchedule chain stageTraces := by
              refine ⟨by simp [stageTraces, hStepCnt], fun s => ?_⟩
              have hs : s.val < vc.part.stages.size := hStepCnt ▸ s.isLt
              let sFin : Fin vc.part.stages.size := ⟨s.val, hs⟩
              obtain ⟨stEnd, hTr, hDone⟩ := Classical.choose_spec (hExSched sFin)
              refine ⟨(vc.part.stages[s.val]'hs).compiled.hwx, (vc.part.stages[s.val]'hs).compiled.info,
                stageSummaries sFin, stageFps sFin, stEnd,
                by unfold unifiedChainStepHwx?; rw [hKind]; simp [hs],
                (hStageOk sFin).2.1, (hStageOk sFin).2.2.1,
                by simpa [stageTraces, sFin] using hTr, hDone⟩
            obtain ⟨outSurfs, hRunUc, hEvalOk⟩ :=
              (compileOnnxBytes_e2e_sound rawOnnx opts chain hComp).2 inputs stageTraces hValid
                (fun _ => hNN) (fun _ => hNorm) hValidSched
            have hRunChain : runChainConcurrent vc.part inputs stageTraces = .ok outSurfs := by
              unfold runUnifiedChainConcurrentOnnx at hRunUc
              have hProgEq : unifiedChainProg chain = vc.prog := by unfold unifiedChainProg; rw [hKind]
              rw [hProgEq, hFullExt] at hRunUc
              unfold runUnifiedChainConcurrent at hRunUc
              rw [hKind] at hRunUc; exact hRunUc
            obtain ⟨hPadSz, hPadAt⟩ :=
              runChainConcurrent_canonicalPadding_verified vc hDag inputs stageTraces outSurfs hRunChain
            obtain ⟨_, stageFps2, hStageVer2, hChainRun⟩ := verifyChain_e2e_concurrent_sound vc hDag
            have hFpsEq : ∀ s : Fin vc.part.stages.size, stageFps2 s = stageFps s := by
              intro s
              have h1 := (hStageVer2 s).2.1
              have h2 := (hStageOk s).2.2.1
              change verifyHwxTasksWithFootprints (vc.part.stages[s.val]'s.isLt).compiled.hwx
                (vc.part.stages[s.val]'s.isLt).compiled.info = .ok (_, stageFps2 s) at h1
              rw [h1] at h2
              exact (Prod.mk.inj (Except.ok.inj h2)).2
            let xsDag : MultiDagAneInputs vc.prog hDag := fun ii ch r col =>
              xs ⟨ii.val, hFullEq ▸ ii.isLt⟩
                ⟨ch.val, by cases hFullEq; exact ch.isLt⟩
                ⟨r.val, by cases hFullEq; exact r.isLt⟩
                ⟨col.val, by cases hFullEq; exact col.isLt⟩
            have hInSurfsEq : multiDagAneInputSurfaces vc.prog hDag xsDag = inputs := by
              rw [hFrameEq]; cases hFullEq; rfl
            obtain ⟨outSurfs2, hRunAll2, hOutSz2, hElems2⟩ :=
              hChainRun xsDag
                (fun _ ii ch r col => by
                  have := hLiftNN hNN ⟨ii.val, hFullEq ▸ ii.isLt⟩
                    ⟨ch.val, by cases hFullEq; exact ch.isLt⟩
                    ⟨r.val, by cases hFullEq; exact r.isLt⟩
                    ⟨col.val, by cases hFullEq; exact col.isLt⟩
                  exact this)
                (fun _ ii ch r col => by
                  have := hLiftNorm hNorm ⟨ii.val, hFullEq ▸ ii.isLt⟩
                    ⟨ch.val, by cases hFullEq; exact ch.isLt⟩
                    ⟨r.val, by cases hFullEq; exact r.isLt⟩
                    ⟨col.val, by cases hFullEq; exact col.isLt⟩
                  exact this)
            have hOutEq2 : outSurfs2 = outSurfs := by
              have h2 := hRunAll2 stageTraces (by simp [stageTraces]) (fun s => by
                obtain ⟨stEnd, hTr, hDone⟩ := Classical.choose_spec (hExSched s)
                rw [hFpsEq s]
                exact ⟨stEnd, by simpa [stageTraces] using hTr, hDone⟩)
              rw [hInSurfsEq, hRunChain] at h2
              exact (Except.ok.inj h2).symm
            subst hOutEq2
            have hFacts := validatePartitionedChain_elim vc.valid (extractMultiDagAne_eq_some_desc hDag)
            obtain ⟨_, fullDNodes, _, fullOuts, _, hFullNds, hFullOuts, _, hFullNdsArr, hFullOutsArr⟩ :=
              extractMultiDagAne_components (extractMultiDagAne_eq_some_desc hDag)
            obtain ⟨hFullOutLen, hFullOutAt⟩ := extractDagOutputs_getElem hFullOuts
            have hFullOutsSz : (multiDagAneOuts vc.prog hDag).size = vc.prog.graph.outputs.size := by
              unfold multiDagAneOuts; rw [hFullOutsArr, List.size_toArray, hFullOutLen, Array.length_toList]
            have hOutSzEq : outDims.size = expectedOutDims.size := by
              have h1 := congrArg List.length hOutEq
              simpa [Array.length_toList] using h1
            have hOutLenEq : outSurfs2.size = expectedOutDims.size := by
              simp only [List.length_nil, Nat.zero_add, Array.length_toList] at hOutSz
              have hPartFull : vc.part.outputs.size = (multiDagAneOuts vc.prog hDag).size :=
                hFacts.outSizeEq.trans hFullOutsSz.symm
              omega
            refine ⟨outSurfs2, hEvalOk, by simp [hOutLenEq], fun i => ?_⟩
            have hiExp : i.val < expectedOutDims.size := by simpa using i.isLt
            have hiFull : i.val < (multiDagAneOuts vc.prog hDag).size := by omega
            have hiPart : i.val < vc.part.outputs.size := by
              simp only [List.length_nil, Nat.zero_add, Array.length_toList] at hOutSz
              omega
            have hiRaw : i.val < vc.prog.graph.outputs.size := hFullOutsSz ▸ hiFull
            obtain ⟨hsLt, hoLt, _, hOutDimTrip⟩ := hOutAt i.val (by simpa using hiPart)
            have hTripExp :
                (((vc.part.stages[(vc.part.outputs[i.val]'hiPart).stageIdx]'hsLt).outputs[(vc.part.outputs[i.val]'hiPart).outputIdx]'hoLt).shape.c,
                 ((vc.part.stages[(vc.part.outputs[i.val]'hiPart).stageIdx]'hsLt).outputs[(vc.part.outputs[i.val]'hiPart).outputIdx]'hoLt).shape.h,
                 ((vc.part.stages[(vc.part.outputs[i.val]'hiPart).stageIdx]'hsLt).outputs[(vc.part.outputs[i.val]'hiPart).outputIdx]'hoLt).shape.w) =
                expectedOutDims[i.val]'hiExp := by
              have hcongr : ∀ {l1 l2 : List (Nat × Nat × Nat)} (he : l1 = l2) (j : Nat) (h1 : j < l1.length) (h2 : j < l2.length),
                  l1[j]'h1 = l2[j]'h2 := by intro l1 l2 he; subst he; intros; rfl
              have h1 := hcongr hOutEq i.val (by simp [hOutSzEq, hiExp]) (by simp [hiExp])
              simpa using hOutDimTrip.symm.trans (by simpa using h1)
            obtain ⟨_, _, hVidEq⟩ := hFacts.chainOutsOk i.val hiRaw hiPart
            let o := vc.part.outputs[i.val]'hiPart
            let st := vc.part.stages[o.stageIdx]'hsLt
            have hStFacts := hFacts.stagesOk o.stageIdx hsLt
            have hFindO := validateStageOutputsAux_elim hStFacts.outsOk o.outputIdx hoLt
            obtain ⟨ni, hNiLt, _, _, oty, hMemOty, hShOty⟩ := findNodeOutputShape_elim hFindO
            have hNiRaw : ni < vc.prog.graph.nodes.toList.length := by simpa using hNiLt
            obtain ⟨hFullNdLen, hFullNdAt⟩ := extractDagNodes_getElem hFullNds
            obtain ⟨outId, outTy, outDimsNd, hNdOuts, hParseNd, hFullId, hFullDim⟩ := hFullNdAt ni hNiRaw
            rw [Array.getElem_toList] at hNdOuts
            rw [hNdOuts, List.mem_singleton, Prod.mk.injEq] at hMemOty
            rcases hMemOty with ⟨hVidM, hTyM⟩; subst hTyM
            have hShMatch : shape4DToDims (st.outputs[o.outputIdx]'hoLt).shape = outDimsNd :=
              shape4DToDims_eq_of_parseDims4D hShOty hParseNd
            obtain ⟨_, _, _, _, _, _, fullEnvF', hFullNodesV, hFullOutProps⟩ :=
              extractMultiDagAne_valid (extractMultiDagAne_eq_some_desc hDag)
            have hOutSpec := (hFullOutProps ((multiDagAneOuts vc.prog hDag)[i.val]'hiFull)
              (by unfold multiDagAneOuts; exact Array.getElem_mem_toList hiFull)).2
            have hFullOutEq : (multiDagAneOuts vc.prog hDag)[i.val]'hiFull =
                fullOuts[i.val]'(by rw [hFullOutLen]; simpa using hiRaw) := by
              unfold multiDagAneOuts; simp only [hFullOutsArr]; rfl
            have hOutIdEq : ((multiDagAneOuts vc.prog hDag)[i.val]'hiFull).id = outId := by
              rw [hFullOutEq, hFullOutAt i.val (by simpa using hiRaw), Array.getElem_toList]
              exact hVidEq.symm.trans hVidM
            have hNiD : ni < (multiDagAneDesc vc.prog hDag).nodes.toList.length := by
              rw [hFullNdsArr, Array.length_toList, List.size_toArray, hFullNdLen]; exact hNiRaw
            have hLu := dagNodesValid_lookup_at hFullNodesV hNiD
            have hFullNdEq : (multiDagAneDesc vc.prog hDag).nodes.toList[ni]'hNiD =
                fullDNodes[ni]'(hFullNdLen ▸ hNiRaw) := by simp only [hFullNdsArr]
            rw [hFullNdEq, hFullId, hFullDim] at hLu
            rw [hOutIdEq, hLu, Option.some.injEq] at hOutSpec
            have hDimEq : ((multiDagAneOuts vc.prog hDag)[i.val]'hiFull).dims =
                { c := (expectedOutDims[i.val]'hiExp).1, h := (expectedOutDims[i.val]'hiExp).2.1,
                  w := (expectedOutDims[i.val]'hiExp).2.2 } := by
              rw [← hOutSpec, ← hShMatch]
              exact dimsTriple_to_tensorDims_eq _ _ hTripExp
            have hSurfEq := surface_eq_surfaceOf_of_canonical
              ((multiDagAneOuts vc.prog hDag)[i.val]'hiFull).dims
              (outSurfs2[i.val]'(by omega))
              (multiDagAneSem vc.prog hDag xsDag ⟨i.val, hiFull⟩)
              (hPadAt ⟨i.val, hiFull⟩)
              (hElems2 ⟨i.val, hiFull⟩)
            have hDimAt : (expectedOutDims.toList.map fun p => ({ c := p.1, h := p.2.1, w := p.2.2 } : TensorDims))[i.val]'(by simp [hiExp]) =
                { c := (expectedOutDims[i.val]'hiExp).1, h := (expectedOutDims[i.val]'hiExp).2.1,
                  w := (expectedOutDims[i.val]'hiExp).2.2 } := by
              simp only [List.getElem_map, Array.getElem_toList]
            have hCast : ∀ {d1 d2 : TensorDims} {s : Machine.Surface UInt16},
                d1 = d2 → SurfaceHasDims d1 s → SurfaceHasDims d2 s := by
              intro d1 d2 s he h; cases he; exact h
            exact hCast (hDimEq.trans hDimAt.symm)
              ⟨multiDagAneSem vc.prog hDag xsDag ⟨i.val, hiFull⟩, hSurfEq⟩

private theorem replicatePairsAux_eq {α : Type} (a b : α) (n : Nat) (acc : List α) :
    replicatePairsAux a b n acc = acc.reverse ++ (List.replicate n [a, b]).flatten := by
  induction n generalizing acc with
  | zero => simp [replicatePairsAux]
  | succ n ih =>
    simp only [replicatePairsAux, ih, List.reverse_cons, List.replicate_succ, List.flatten_cons,
      List.append_assoc, List.cons_append, List.nil_append]

private theorem llmLayerChunkExpectedInDims_map (spec : LlmModelSpec) (wLen layerCount : Nat) :
    (llmLayerChunkExpectedInDims spec wLen layerCount).toList.map
      (fun t => ({ c := t.1, h := t.2.1, w := t.2.2 } : TensorDims)) =
    llmLayerChunkInDims spec wLen layerCount := by
  unfold llmLayerChunkExpectedInDims llmLayerChunkInDims
  dsimp only
  rw [replicatePairsAux_eq]
  simp only [List.reverse_nil, List.nil_append, List.map_append, List.map_cons, List.map_nil]
  congr 1
  induction layerCount with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, List.flatten_cons, ih]

private theorem llmLayerChunkExpectedOutDims_map (spec : LlmModelSpec) (wLen layerCount : Nat) :
    (llmLayerChunkExpectedOutDims spec wLen layerCount).toList.map
      (fun t => ({ c := t.1, h := t.2.1, w := t.2.2 } : TensorDims)) =
    llmLayerChunkOutDims spec wLen layerCount := by
  unfold llmLayerChunkExpectedOutDims llmLayerChunkOutDims
  dsimp only
  rw [replicatePairsAux_eq]
  simp only [List.reverse_nil, List.nil_append, List.map_cons]
  congr 1
  induction layerCount with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, List.flatten_cons, ih]

private theorem compileLayerChunksAux_total {spec : LlmModelSpec} {wLen : Nat}
    {chunks : List LlmLayerChunkSpec} {acc : List CompiledChunkPlan} {out : Array CompiledChunkPlan}
    (h : compileLayerChunksAux spec wLen chunks acc = .ok out) :
    ∀ c ∈ chunks,
      LlmChunkTotal c.rawOnnx spec.compileOpts
        (llmLayerChunkInDims spec wLen c.layerCount)
        (llmLayerChunkOutDims spec wLen c.layerCount) := by
  induction chunks generalizing acc with
  | nil => intro c hc; simp at hc
  | cons c rest ih =>
    unfold compileLayerChunksAux at h
    obtain ⟨plan, hOne, hRest⟩ := except_bind_ok h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · have ht := compileOneLlmChunk_chunkTotal hOne
      rwa [llmLayerChunkExpectedInDims_map, llmLayerChunkExpectedOutDims_map] at ht
    · exact ih hRest x hx'

private theorem compileLmHeadChunksAux_total {spec : LlmModelSpec}
    {chunks : List LlmLmHeadChunkSpec} {acc : List CompiledChunkPlan} {out : Array CompiledChunkPlan}
    (h : compileLmHeadChunksAux spec chunks acc = .ok out) :
    ∀ c ∈ chunks,
      LlmChunkTotal c.rawOnnx spec.compileOpts
        [{ c := spec.hiddenSize, h := 1, w := 1 }]
        [{ c := c.vocabCount, h := 1, w := 1 }] := by
  induction chunks generalizing acc with
  | nil => intro c hc; simp at hc
  | cons c rest ih =>
    unfold compileLmHeadChunksAux at h
    obtain ⟨plan, hOne, hRest⟩ := except_bind_ok h
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx'
    · simpa [llmLmHeadChunkExpectedInDims, llmLmHeadChunkExpectedOutDims] using
        compileOneLlmChunk_chunkTotal hOne
    · exact ih hRest x hx'

private theorem validateChunkPlanListAux_props {label : String}
    {plans : List CompiledChunkPlan}
    {expected : List (ByteArray × CompileOnnxOpts × Array (Nat × Nat × Nat) × Array (Nat × Nat × Nat))} {idx : Nat}
    (h : validateChunkPlanListAux label plans expected idx = .ok ()) :
    plans.length = expected.length ∧ ∀ p ∈ plans, 0 < p.stages.size := by
  induction plans generalizing expected idx with
  | nil =>
    cases expected with
    | nil => exact ⟨rfl, fun _ hp => by simp at hp⟩
    | cons _ _ => simp [validateChunkPlanListAux] at h
  | cons p pr ih =>
    cases expected with
    | nil => simp [validateChunkPlanListAux] at h
    | cons e er =>
      unfold validateChunkPlanListAux at h
      split at h
      · cases h
      · split at h
        · cases h
        · split at h
          · cases h
          · split at h
            · cases h
            · split at h
              · cases h
              · rename_i _ _ hne _ _
                obtain ⟨⟨⟩, _, h1⟩ := except_bind_ok h
                obtain ⟨⟨⟩, _, h2⟩ := except_bind_ok h1
                obtain ⟨hlen, hrest⟩ := ih h2
                have hpos : 0 < p.stages.size := by
                  cases hsz : p.stages.size with
                  | zero => simp [Array.isEmpty, hsz] at hne
                  | succ _ => exact Nat.succ_pos _
                refine ⟨by simp [hlen], fun x hx => ?_⟩
                simp only [List.mem_cons] at hx
                rcases hx with rfl | hx'
                · exact hpos
                · exact hrest x hx'

private theorem pushZeroBytes_size (buf : ByteArray) (n : Nat) :
    (pushZeroBytes buf n).size = buf.size + n := by
  induction n generalizing buf with
  | zero => simp [pushZeroBytes]
  | succ k ih =>
    simp only [pushZeroBytes, ih, ByteArray.size_push]; omega

private theorem assembleLlmBundle_props
    {spec : LlmModelSpec} {prePlans decPlans lmPlans : Array CompiledChunkPlan}
    {fnPlan : Option CompiledChunkPlan} {bundle : AssembledLlmBundle}
    (hBun : assembleLlmBundle spec prePlans decPlans fnPlan lmPlans = .ok bundle) :
    0 < bundle.bundleBytes.size ∧
    bundle.bundleBytes.size % ANE_PAGE_SIZE_16K = 0 ∧
    bundle.shmLayout = llmShmSlotLayout spec.maxSlots spec.topK ∧
    bundle.execCounts.ValidFor spec ∧
    bundle.numProgs = bundle.execCounts.totalProgs ∧
    0 < bundle.numProgs ∧
    bundle.numProgs ≤ LLM_MAX_PROGRAM_SLOTS := by
  unfold assembleLlmBundle at hBun
  obtain ⟨⟨⟩, _, hb1⟩ := except_bind_ok hBun
  obtain ⟨⟨⟩, hPreV, hb2⟩ := except_bind_ok hb1
  obtain ⟨⟨⟩, hDecV, hb3⟩ := except_bind_ok hb2
  obtain ⟨⟨⟩, hLmV, hb4⟩ := except_bind_ok hb3
  obtain ⟨hPreLen, hPrePos⟩ := validateChunkPlanListAux_props hPreV
  obtain ⟨hDecLen, hDecPos⟩ := validateChunkPlanListAux_props hDecV
  obtain ⟨hLmLen, hLmPos⟩ := validateChunkPlanListAux_props hLmV
  clear hBun hb1 hb2 hb3 hPreV hDecV hLmV
  have hTail : ∀ (fnPlan' : Option CompiledChunkPlan),
      let ec : LlmExecPlanCounts := {
        prefillSteps := prePlans.map (fun p => p.stages.size)
        decodeSteps := decPlans.map (fun p => p.stages.size)
        finalNormSteps := match fnPlan' with | some p => p.stages.size | none => 0
        lmHeadSteps := lmPlans.map (fun p => p.stages.size)
      }
      (match spec.finalNorm with
       | some _ => 0 < (match fnPlan' with | some p => p.stages.size | none => 0)
       | none => (match fnPlan' with | some p => p.stages.size | none => 0) = 0) →
      (ec.totalProgs == 0 || decide (ec.totalProgs > LLM_MAX_PROGRAM_SLOTS)) = false →
      ∀ (rawBun : ByteArray) (embOff cosOff sinOff xNormBssOff : Nat)
        (progs : List LlmProgBundleLayout) (preEp decEp lmEp : List LlmChunkExecPlan)
        (fnEp : Option LlmChunkExecPlan) (bss : LlmBssLayout),
      (if (llmShmSlotLayout spec.maxSlots spec.topK).totalSize == 0 ||
          (llmShmSlotLayout spec.maxSlots spec.topK).totalSize > 256 * 1024 * 1024 then
        Except.error ""
      else
        Except.ok ({
          bundleBytes := pushZeroBytes rawBun (alignUp16K (Nat.max 1 rawBun.size) - rawBun.size),
          embedRelOff := embOff, cosRelOff := cosOff, sinRelOff := sinOff,
          progs := progs, prefillPlans := preEp, decodePlans := decEp,
          finalNormPlan := fnEp, finalNormOutBssOff := xNormBssOff,
          lmHeadPlans := lmEp, bss := bss,
          shmLayout := llmShmSlotLayout spec.maxSlots spec.topK,
          execCounts := ec, numProgs := ec.totalProgs
        } : AssembledLlmBundle)) = .ok bundle →
      0 < bundle.bundleBytes.size ∧
      bundle.bundleBytes.size % ANE_PAGE_SIZE_16K = 0 ∧
      bundle.shmLayout = llmShmSlotLayout spec.maxSlots spec.topK ∧
      bundle.execCounts.ValidFor spec ∧
      bundle.numProgs = bundle.execCounts.totalProgs ∧
      0 < bundle.numProgs ∧
      bundle.numProgs ≤ LLM_MAX_PROGRAM_SLOTS := by
    intro fnPlan' ec hFnPos hnum rawBun embOff cosOff sinOff xNormBssOff progs preEp decEp lmEp fnEp bss hEnd
    obtain ⟨_, hEnd⟩ := ite_err_ok hEnd
    have hBunEq := (Except.ok.inj hEnd).symm
    have hExecValid : ec.ValidFor spec := by
      refine ⟨by simpa [ec, Array.length_toList] using hPreLen,
        fun i => by
          dsimp only [ec]
          have hi : i.val < prePlans.size := by simpa [ec] using i.isLt
          change 0 < (prePlans.map (fun p => p.stages.size))[i.val]'(by simpa using hi)
          rw [Array.getElem_map]
          exact hPrePos _ (Array.getElem_mem_toList hi),
        by simpa [ec, Array.length_toList] using hDecLen,
        fun i => by
          dsimp only [ec]
          have hi : i.val < decPlans.size := by simpa [ec] using i.isLt
          change 0 < (decPlans.map (fun p => p.stages.size))[i.val]'(by simpa using hi)
          rw [Array.getElem_map]
          exact hDecPos _ (Array.getElem_mem_toList hi),
        hFnPos,
        by simpa [ec, Array.length_toList] using hLmLen,
        fun i => by
          dsimp only [ec]
          have hi : i.val < lmPlans.size := by simpa [ec] using i.isLt
          change 0 < (lmPlans.map (fun p => p.stages.size))[i.val]'(by simpa using hi)
          rw [Array.getElem_map]
          exact hLmPos _ (Array.getElem_mem_toList hi)⟩
    simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, decide_eq_false_iff_not] at hnum
    have hTargetGe : Nat.max 1 rawBun.size ≤ alignUp16K (Nat.max 1 rawBun.size) := alignUp16K_ge _
    have hMax1 : 1 ≤ Nat.max 1 rawBun.size := Nat.le_max_left 1 rawBun.size
    have hBunSzEq : (pushZeroBytes rawBun (alignUp16K (Nat.max 1 rawBun.size) - rawBun.size)).size =
        alignUp16K (Nat.max 1 rawBun.size) := by
      rw [pushZeroBytes_size]
      have hle : rawBun.size ≤ Nat.max 1 rawBun.size := Nat.le_max_right 1 _
      omega
    rw [hBunEq]
    refine ⟨by dsimp only; rw [hBunSzEq]; omega,
      by dsimp only; rw [hBunSzEq]; exact alignUp16K_mod _,
      rfl, hExecValid, rfl, by dsimp only; omega, by dsimp only; omega⟩
  have hStep2 : ∀ (fnPlan' : Option CompiledChunkPlan),
      let ec : LlmExecPlanCounts := {
        prefillSteps := prePlans.map (fun p => p.stages.size)
        decodeSteps := decPlans.map (fun p => p.stages.size)
        finalNormSteps := match fnPlan' with | some p => p.stages.size | none => 0
        lmHeadSteps := lmPlans.map (fun p => p.stages.size)
      }
      (match spec.finalNorm with
       | some _ => 0 < (match fnPlan' with | some p => p.stages.size | none => 0)
       | none => (match fnPlan' with | some p => p.stages.size | none => 0) = 0) →
      (if (ec.totalProgs == 0 || decide (ec.totalProgs > LLM_MAX_PROGRAM_SLOTS)) = true then
        Except.error s!"llm-bundle: total resident stages {ec.totalProgs} out of range (1..{LLM_MAX_PROGRAM_SLOTS})"
      else
        let buf1 := padToAlign (ByteArray.empty ++ spec.embedTable) 64
        let buf2 := padToAlign (buf1 ++ spec.cosTable) 64
        let buf3 := padToAlign (buf2 ++ spec.sinTable) 64
        let r1 := packChunkListAux prePlans.toList 0 buf3 [] []
        let r2 := packChunkListAux decPlans.toList r1.2.2.2 r1.1 r1.2.1 []
        let r3 := match fnPlan' with
          | none => (r2.1, r2.2.1, none, r2.2.2.2)
          | some fp => let r := packOneChunkBundle fp r2.2.2.2 r2.1 r2.2.1; (r.1, r.2.1, some r.2.2.1, r.2.2.2)
        let r4 := packChunkListAux lmPlans.toList r3.2.2.2 r3.1 r3.2.1 []
        if (r4.2.2.2 != ec.totalProgs) = true then
          Except.error s!"llm-bundle: internal prog count mismatch ({r4.2.2.2} != {ec.totalProgs})"
        else
          let targetBundleSize := alignUp16K (Nat.max 1 r4.1.size)
          let bundleBytes := pushZeroBytes r4.1 (targetBundleSize - r4.1.size)
          let hasPrefill := !spec.prefillChunks.isEmpty
          let kvRowBytes := llmSurfRow spec.headDim
          let kvPersistBytes := llmSurfSpan spec.numKVHeads (spec.ctxLen - 1) spec.headDim
          let kvPrefillCacheBytes := if hasPrefill then llmSurfSpan spec.numKVHeads (spec.ctxLen - spec.prefillLen) spec.headDim else 0
          let kvNewDecBytes := llmSurfSpan spec.numKVHeads 1 spec.headDim
          let kvNewPreBytes := if hasPrefill then llmSurfSpan spec.numKVHeads spec.prefillLen spec.headDim else 0
          let xDecBytes := llmSurfSpan spec.hiddenSize 1 1
          let xPreBytes := if hasPrefill then llmSurfSpan spec.hiddenSize 1 spec.prefillLen else 0
          let ropeDecBytes := llmSurfSpan 1 (spec.headDim / 2) 1
          let ropePreBytes := if hasPrefill then llmSurfSpan 1 (spec.headDim / 2) spec.prefillLen else 0
          let maskDecBytes := llmSurfSpan 1 1 spec.ctxLen
          let maskPreBytes := if hasPrefill then llmSurfSpan 1 spec.prefillLen spec.ctxLen else 0
          let maxDecLayerCount := maxNatList (spec.decodeChunks.toList.map (·.layerCount)) 0
          let maxPreLayerCount := maxNatList (spec.prefillChunks.toList.map (·.layerCount)) 0
          let maxLmVocab := maxNatList (spec.lmHeadChunks.toList.map (·.vocabCount)) 0
          let xBufBytes := Nat.max xDecBytes xPreBytes
          let ropeBufBytes := Nat.max ropeDecBytes ropePreBytes
          let maskBufBytes := Nat.max maskDecBytes maskPreBytes
          let kvNewScratchBytes := Nat.max (2 * maxDecLayerCount * kvNewDecBytes) (2 * maxPreLayerCount * kvNewPreBytes)
          let prefillKvScratchBytes := if hasPrefill then 2 * maxPreLayerCount * kvPrefillCacheBytes else 0
          let lmOutScratchBytes := llmSurfSpan maxLmVocab 1 1
          let allStageScratches :=
            (r1.2.2.1.map (·.scratchBytes)) ++ (r2.2.2.1.map (·.scratchBytes)) ++
            (match r3.2.2.1 with | some l => [l.scratchBytes] | none => []) ++ (r4.2.2.1.map (·.scratchBytes))
          let stageScratchBytes := alignUpNat (Nat.max 64 (maxNatList allStageScratches 0)) 64
          let reqBufBytes := alignUpNat (Nat.max 64 (Nat.max (28 + 4 * spec.maxPrefillTokens) (32 + 16 * spec.maxSlots))) 64
          let respBufBytes := alignUpNat (Nat.max 64 (20 + 4 * spec.maxSlots)) 64
          let seenSlotsBytes := alignUpNat spec.maxSlots 64
          let slotPosBytes := alignUpNat (spec.maxSlots * 8) 64
          let topKBufBytes := alignUpNat (spec.topK * 8) 64
          let loadArgsOff := alignUpNat (ec.totalProgs * 8) 64
          let reqBufOff := alignUpNat (loadArgsOff + 448) 64
          let respBufOff := alignUpNat (reqBufOff + reqBufBytes) 64
          let seenSlotsOff := alignUpNat (respBufOff + respBufBytes) 64
          let slotPosOff := alignUpNat (seenSlotsOff + seenSlotsBytes) 64
          let topKBufOff := alignUpNat (slotPosOff + slotPosBytes) 64
          let xBufAOff := alignUpNat (topKBufOff + topKBufBytes) 64
          let xBufBOff := alignUpNat (xBufAOff + xBufBytes) 64
          let cosScratchOff := alignUpNat (xBufBOff + xBufBytes) 64
          let sinScratchOff := alignUpNat (cosScratchOff + ropeBufBytes) 64
          let maskScratchOff := alignUpNat (sinScratchOff + ropeBufBytes) 64
          let kvNewScratchOff := alignUpNat (maskScratchOff + maskBufBytes) 64
          let prefillKvScratchOff := alignUpNat (kvNewScratchOff + kvNewScratchBytes) 64
          let lmOutScratchOff := alignUpNat (prefillKvScratchOff + prefillKvScratchBytes) 64
          let stageScratchOff := alignUpNat (lmOutScratchOff + lmOutScratchBytes) 64
          let kvBaseOff := alignUpNat (stageScratchOff + stageScratchBytes) 64
          let kvSlotStride := spec.numLayers * 2 * kvPersistBytes
          let bss : LlmBssLayout := {
            slotFdsOff := 0, loadArgsOff := loadArgsOff, reqBufOff := reqBufOff,
            respBufOff := respBufOff, seenSlotsOff := seenSlotsOff, slotPosOff := slotPosOff,
            topKBufOff := topKBufOff, xBufAOff := xBufAOff, xBufBOff := xBufBOff,
            cosScratchOff := cosScratchOff, sinScratchOff := sinScratchOff, maskScratchOff := maskScratchOff,
            kvNewScratchOff := kvNewScratchOff, prefillKvScratchOff := prefillKvScratchOff,
            lmOutScratchOff := lmOutScratchOff, stageScratchOff := stageScratchOff,
            kvBaseOff := kvBaseOff, kvSlotStride := kvSlotStride, kvPersistBytes := kvPersistBytes,
            kvPrefillCacheBytes := kvPrefillCacheBytes, kvNewDecBytes := kvNewDecBytes,
            kvNewPreBytes := kvNewPreBytes, kvRowBytes := kvRowBytes, xDecBytes := xDecBytes,
            xPreBytes := xPreBytes, ropeDecBytes := ropeDecBytes, ropePreBytes := ropePreBytes,
            maskDecBytes := maskDecBytes, maskPreBytes := maskPreBytes,
            totalBssUsed := kvBaseOff + spec.maxSlots * kvSlotStride
          }
          do
            let prefillExecPlans ← buildPrefillChunkExecPlansAux bss spec.prefillChunks.toList prePlans.toList r1.2.2.1 0 []
            let decodeExecPlans ← buildDecodeChunkExecPlansAux bss spec.decodeChunks.toList decPlans.toList r2.2.2.1 0 []
            let xAfterDecodeOff := if spec.decodeChunks.size % 2 == 0 then bss.xBufAOff else bss.xBufBOff
            let (fnExecPlan?, xNormBssOff) ←
              match fnPlan', r3.2.2.1 with
              | none, none => pure (none, xAfterDecodeOff)
              | some fp, some fl => do
                let xOutOff := if xAfterDecodeOff == bss.xBufAOff then bss.xBufBOff else bss.xBufAOff
                let graphInLocs : Array (Nat × Nat × Nat) := #[(LLM_BASE_BSS, xAfterDecodeOff, bss.xDecBytes)]
                let steps ← buildChunkStepsAux fp fl graphInLocs bss.stageScratchOff 0 []
                let outCopies ← buildChunkOutCopiesAux fp.outputRefs.toList [(xOutOff, bss.xDecBytes)] fl.stageOutLocs bss.stageScratchOff []
                pure (some ({ steps := steps, outCopies := outCopies, xOutBssOff := xOutOff, startIdx := 0, count := 0 } : LlmChunkExecPlan), xOutOff)
              | _, _ => .error "llm-bundle: internal finalNorm plan mismatch"
            let lmHeadExecPlans ← buildLmHeadChunkExecPlansAux bss xNormBssOff spec.lmHeadChunks.toList lmPlans.toList r4.2.2.1 []
            let shmLayout := llmShmSlotLayout spec.maxSlots spec.topK
            if (shmLayout.totalSize == 0 || decide (shmLayout.totalSize > 256 * 1024 * 1024)) = true then
              .error s!"llm-bundle: shmTotalSize {shmLayout.totalSize} out of bounds (1..256 MiB)"
            else
              .ok {
                bundleBytes := bundleBytes, embedRelOff := 0, cosRelOff := buf1.size, sinRelOff := buf2.size,
                progs := r4.2.1.reverse, prefillPlans := prefillExecPlans, decodePlans := decodeExecPlans,
                finalNormPlan := fnExecPlan?, finalNormOutBssOff := xNormBssOff,
                lmHeadPlans := lmHeadExecPlans, bss := bss, shmLayout := shmLayout,
                execCounts := ec, numProgs := ec.totalProgs
              }) = .ok bundle →
      0 < bundle.bundleBytes.size ∧
      bundle.bundleBytes.size % ANE_PAGE_SIZE_16K = 0 ∧
      bundle.shmLayout = llmShmSlotLayout spec.maxSlots spec.topK ∧
      bundle.execCounts.ValidFor spec ∧
      bundle.numProgs = bundle.execCounts.totalProgs ∧
      0 < bundle.numProgs ∧
      bundle.numProgs ≤ LLM_MAX_PROGRAM_SLOTS := by
    intro fnPlan' ec hFnPos hb5
    obtain ⟨hnum, hb5⟩ := ite_err_ok hb5
    let buf1 := padToAlign (ByteArray.empty ++ spec.embedTable) 64
    let buf2 := padToAlign (buf1 ++ spec.cosTable) 64
    let buf3 := padToAlign (buf2 ++ spec.sinTable) 64
    let r1 := packChunkListAux prePlans.toList 0 buf3 [] []
    let r2 := packChunkListAux decPlans.toList r1.2.2.2 r1.1 r1.2.1 []
    let r3 := match fnPlan' with
      | none => (r2.1, r2.2.1, none, r2.2.2.2)
      | some fp => let r := packOneChunkBundle fp r2.2.2.2 r2.1 r2.2.1; (r.1, r.2.1, some r.2.2.1, r.2.2.2)
    let r4 := packChunkListAux lmPlans.toList r3.2.2.2 r3.1 r3.2.1 []
    let hasPrefill := !spec.prefillChunks.isEmpty
    let kvRowBytes := llmSurfRow spec.headDim
    let kvPersistBytes := llmSurfSpan spec.numKVHeads (spec.ctxLen - 1) spec.headDim
    let kvPrefillCacheBytes := if hasPrefill then llmSurfSpan spec.numKVHeads (spec.ctxLen - spec.prefillLen) spec.headDim else 0
    let kvNewDecBytes := llmSurfSpan spec.numKVHeads 1 spec.headDim
    let kvNewPreBytes := if hasPrefill then llmSurfSpan spec.numKVHeads spec.prefillLen spec.headDim else 0
    let xDecBytes := llmSurfSpan spec.hiddenSize 1 1
    let xPreBytes := if hasPrefill then llmSurfSpan spec.hiddenSize 1 spec.prefillLen else 0
    let ropeDecBytes := llmSurfSpan 1 (spec.headDim / 2) 1
    let ropePreBytes := if hasPrefill then llmSurfSpan 1 (spec.headDim / 2) spec.prefillLen else 0
    let maskDecBytes := llmSurfSpan 1 1 spec.ctxLen
    let maskPreBytes := if hasPrefill then llmSurfSpan 1 spec.prefillLen spec.ctxLen else 0
    let maxDecLayerCount := maxNatList (spec.decodeChunks.toList.map (·.layerCount)) 0
    let maxPreLayerCount := maxNatList (spec.prefillChunks.toList.map (·.layerCount)) 0
    let maxLmVocab := maxNatList (spec.lmHeadChunks.toList.map (·.vocabCount)) 0
    let xBufBytes := Nat.max xDecBytes xPreBytes
    let ropeBufBytes := Nat.max ropeDecBytes ropePreBytes
    let maskBufBytes := Nat.max maskDecBytes maskPreBytes
    let kvNewScratchBytes := Nat.max (2 * maxDecLayerCount * kvNewDecBytes) (2 * maxPreLayerCount * kvNewPreBytes)
    let prefillKvScratchBytes := if hasPrefill then 2 * maxPreLayerCount * kvPrefillCacheBytes else 0
    let lmOutScratchBytes := llmSurfSpan maxLmVocab 1 1
    let allStageScratches :=
      (r1.2.2.1.map (·.scratchBytes)) ++ (r2.2.2.1.map (·.scratchBytes)) ++
      (match r3.2.2.1 with | some l => [l.scratchBytes] | none => []) ++ (r4.2.2.1.map (·.scratchBytes))
    let stageScratchBytes := alignUpNat (Nat.max 64 (maxNatList allStageScratches 0)) 64
    let reqBufBytes := alignUpNat (Nat.max 64 (Nat.max (28 + 4 * spec.maxPrefillTokens) (32 + 16 * spec.maxSlots))) 64
    let respBufBytes := alignUpNat (Nat.max 64 (20 + 4 * spec.maxSlots)) 64
    let seenSlotsBytes := alignUpNat spec.maxSlots 64
    let slotPosBytes := alignUpNat (spec.maxSlots * 8) 64
    let topKBufBytes := alignUpNat (spec.topK * 8) 64
    let loadArgsOff := alignUpNat (ec.totalProgs * 8) 64
    let reqBufOff := alignUpNat (loadArgsOff + 448) 64
    let respBufOff := alignUpNat (reqBufOff + reqBufBytes) 64
    let seenSlotsOff := alignUpNat (respBufOff + respBufBytes) 64
    let slotPosOff := alignUpNat (seenSlotsOff + seenSlotsBytes) 64
    let topKBufOff := alignUpNat (slotPosOff + slotPosBytes) 64
    let xBufAOff := alignUpNat (topKBufOff + topKBufBytes) 64
    let xBufBOff := alignUpNat (xBufAOff + xBufBytes) 64
    let cosScratchOff := alignUpNat (xBufBOff + xBufBytes) 64
    let sinScratchOff := alignUpNat (cosScratchOff + ropeBufBytes) 64
    let maskScratchOff := alignUpNat (sinScratchOff + ropeBufBytes) 64
    let kvNewScratchOff := alignUpNat (maskScratchOff + maskBufBytes) 64
    let prefillKvScratchOff := alignUpNat (kvNewScratchOff + kvNewScratchBytes) 64
    let lmOutScratchOff := alignUpNat (prefillKvScratchOff + prefillKvScratchBytes) 64
    let stageScratchOff := alignUpNat (lmOutScratchOff + lmOutScratchBytes) 64
    let kvBaseOff := alignUpNat (stageScratchOff + stageScratchBytes) 64
    let kvSlotStride := spec.numLayers * 2 * kvPersistBytes
    let bssVal : LlmBssLayout := {
      slotFdsOff := 0, loadArgsOff := loadArgsOff, reqBufOff := reqBufOff,
      respBufOff := respBufOff, seenSlotsOff := seenSlotsOff, slotPosOff := slotPosOff,
      topKBufOff := topKBufOff, xBufAOff := xBufAOff, xBufBOff := xBufBOff,
      cosScratchOff := cosScratchOff, sinScratchOff := sinScratchOff, maskScratchOff := maskScratchOff,
      kvNewScratchOff := kvNewScratchOff, prefillKvScratchOff := prefillKvScratchOff,
      lmOutScratchOff := lmOutScratchOff, stageScratchOff := stageScratchOff,
      kvBaseOff := kvBaseOff, kvSlotStride := kvSlotStride, kvPersistBytes := kvPersistBytes,
      kvPrefillCacheBytes := kvPrefillCacheBytes, kvNewDecBytes := kvNewDecBytes,
      kvNewPreBytes := kvNewPreBytes, kvRowBytes := kvRowBytes, xDecBytes := xDecBytes,
      xPreBytes := xPreBytes, ropeDecBytes := ropeDecBytes, ropePreBytes := ropePreBytes,
      maskDecBytes := maskDecBytes, maskPreBytes := maskPreBytes,
      totalBssUsed := kvBaseOff + spec.maxSlots * kvSlotStride
    }
    obtain ⟨_, hb5⟩ := ite_err_ok hb5
    obtain ⟨preEp, _, hb6⟩ := except_bind_ok hb5
    obtain ⟨decEp, _, hb7⟩ := except_bind_ok hb6
    have hSub : ∃ (fnEp : Option LlmChunkExecPlan) (xNorm : Nat),
        (do
          let lmHeadExecPlans ← buildLmHeadChunkExecPlansAux bssVal xNorm spec.lmHeadChunks.toList lmPlans.toList r4.2.2.1 []
          let shmLayout := llmShmSlotLayout spec.maxSlots spec.topK
          if (shmLayout.totalSize == 0 || decide (shmLayout.totalSize > 256 * 1024 * 1024)) = true then
            .error s!"llm-bundle: shmTotalSize {shmLayout.totalSize} out of bounds (1..256 MiB)"
          else
            .ok ({
              bundleBytes := pushZeroBytes r4.1 (alignUp16K (Nat.max 1 r4.1.size) - r4.1.size),
              embedRelOff := 0, cosRelOff := buf1.size, sinRelOff := buf2.size,
              progs := r4.2.1.reverse, prefillPlans := preEp, decodePlans := decEp,
              finalNormPlan := fnEp, finalNormOutBssOff := xNorm,
              lmHeadPlans := lmHeadExecPlans, bss := bssVal, shmLayout := shmLayout,
              execCounts := ec, numProgs := ec.totalProgs
            } : AssembledLlmBundle)) = .ok bundle := by
      cases fnPlan' with
      | none =>
        dsimp only [bind, Except.bind, pure, Except.pure] at hb7
        exact ⟨none, _, hb7⟩
      | some fp =>
        dsimp only [bind, Except.bind, pure, Except.pure] at hb7
        obtain ⟨steps, _, hb7a⟩ := except_bind_ok hb7
        obtain ⟨outCopies, _, hb7b⟩ := except_bind_ok hb7a
        exact ⟨some _, _, hb7b⟩
    obtain ⟨fnEp, xNorm, hb8⟩ := hSub
    obtain ⟨lmEp, _, hb9⟩ := except_bind_ok hb8
    obtain ⟨hShmOk, hb9⟩ := ite_err_ok hb9
    exact hTail fnPlan' hFnPos hnum r4.1 0 buf1.size buf2.size xNorm r4.2.1.reverse preEp decEp lmEp fnEp bssVal
      (by simp only [hShmOk, Bool.false_eq_true, ↓reduceIte]; exact hb9)
  cases hs : spec.finalNorm with
  | none =>
    cases hf : fnPlan with
    | none =>
      rw [hs, hf] at hb4; dsimp only at hb4
      exact hStep2 none (by rw [hs]) hb4
    | some _ =>
      rw [hs, hf] at hb4; simp [bind, Except.bind] at hb4
  | some fnOnnx =>
    cases hf : fnPlan with
    | none =>
      rw [hs, hf] at hb4; simp [bind, Except.bind] at hb4
    | some fp =>
      rw [hs, hf] at hb4; dsimp only at hb4
      obtain ⟨⟨⟩, hFnV, hb5⟩ := except_bind_ok hb4
      exact hStep2 (some fp) (by rw [hs]; exact (validateChunkPlanListAux_props hFnV).2 _ (by simp)) hb5

/-- Top-level static + chunk-totality soundness properties of `Vane.Elf.compileLlmToServerElf`,
    discharging clauses 1–12 and 14 of `Vane.Spec.S_compileLlmToServerElf_e2e_sound`. -/
theorem compileLlmToServerElf_chunksTotal {spec : LlmModelSpec} {srv : CompiledLlmServer}
    (h : compileLlmToServerElf spec = .ok srv) :
    spec.Valid ∧
    LlmModelChunksTotal spec ∧
    0 < srv.bundleBytes.size ∧
    srv.bundleBytes.size % ANE_PAGE_SIZE_16K = 0 ∧
    shmSlotLayoutWellFormed srv.shmSlotLayout ∧
    srv.shmSlotLayout = llmShmSlotLayout spec.maxSlots spec.topK ∧
    srv.maxSlots = spec.maxSlots ∧
    srv.topK = spec.topK ∧
    srv.execCounts.ValidFor spec ∧
    srv.numProgs = srv.execCounts.totalProgs ∧
    0 < srv.numProgs ∧
    srv.numProgs ≤ LLM_MAX_PROGRAM_SLOTS := by
  unfold compileLlmToServerElf at h
  obtain ⟨⟨⟩, hVal, h1⟩ := except_bind_ok h
  obtain ⟨prePlans, hPre, h2⟩ := except_bind_ok h1
  obtain ⟨decPlans, hDec, h3⟩ := except_bind_ok h2
  have hFnExtract : ∃ (fnPlan : Option CompiledChunkPlan),
      (match spec.finalNorm with
       | none => True
       | some fnOnnx => LlmChunkTotal fnOnnx spec.compileOpts
           [{ c := spec.hiddenSize, h := 1, w := 1 }] [{ c := spec.hiddenSize, h := 1, w := 1 }]) ∧
      (do
        let lmHeadPlans ← compileLmHeadChunksAux spec spec.lmHeadChunks.toList []
        let (_, compiled) ← assembleLlmServerRaw spec prePlans decPlans fnPlan lmHeadPlans
        pure compiled) = .ok srv := by
    cases hspecFn : spec.finalNorm with
    | none =>
      rw [hspecFn] at h3; dsimp only at h3
      exact ⟨none, trivial, h3⟩
    | some fnOnnx =>
      rw [hspecFn] at h3; dsimp only at h3
      obtain ⟨p, hOne, hNext⟩ := except_bind_ok h3
      exact ⟨some p, by simpa [llmFinalNormExpectedDims] using compileOneLlmChunk_chunkTotal hOne, hNext⟩
  obtain ⟨fnPlan, hFnTotal, h4⟩ := hFnExtract
  obtain ⟨lmPlans, hLm, h5⟩ := except_bind_ok h4
  obtain ⟨⟨buf, srv'⟩, hRaw, h6⟩ := except_bind_ok h5
  have hSrvEq : srv' = srv := Except.ok.inj h6
  subst hSrvEq
  have hSpecValid : spec.Valid := validateLlmModelSpec_ok_valid hVal
  have hTotal : LlmModelChunksTotal spec :=
    ⟨fun i => compileLayerChunksAux_total hPre _ (Array.getElem_mem_toList i.isLt),
     fun i => compileLayerChunksAux_total hDec _ (Array.getElem_mem_toList i.isLt),
     hFnTotal,
     fun i => compileLmHeadChunksAux_total hLm _ (Array.getElem_mem_toList i.isLt)⟩
  obtain ⟨bundle, hBun, hB, hL, hMS, hTK, hNP, hEC⟩ := assembleLlmServerRaw_fields hRaw
  obtain ⟨hPos, hMod, hLayEq, hExecV, hNumEq, hNumPos, hNumLe⟩ := assembleLlmBundle_props hBun
  have hSlotsGe2 : 2 ≤ spec.maxSlots := hSpecValid.2.2.2.2.2.2.2.2.2.1
  have hTopKGe1 : 1 ≤ spec.topK := hSpecValid.2.2.2.2.2.2.2.2.2.2.2.1
  rw [hB, hL, hMS, hTK, hNP, hEC]
  exact ⟨hSpecValid, hTotal, hPos, hMod, hLayEq ▸ llmShmSlotLayout_wellFormed hSlotsGe2 hTopKGe1,
    hLayEq, rfl, rfl, hExecV, hNumEq, hNumPos, hNumLe⟩

end Vane.Proofs.Elf.LlmSpecProps
