module


import all Vane.Elf.LlmBundle
public import Vane.Elf.LlmBundle
import Vane.Proofs.Elf.Llm.Plan.Chunk


public section

/-! Single-chunk / bundle / rodata / extraction sub-module of `Vane.Proofs.Elf.LlmPlan` (`LlmPlanMatch`). -/

namespace Vane.Proofs.Elf.LlmPlan

open Vane.Hwx
open Vane.Verify
open Vane.VerifiedHwx
open Vane.Sections
open Vane.Backend.Partition
open Vane.VerifyChain
open Vane.UnifiedChain
open Vane.Frontend.Lower
open Vane.Elf
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Plan

-- ============================================================================
-- 2. Public Semantic Matching Predicates for Stages, Copies, and Outputs
-- ============================================================================

/-- Public semantic resolution of a `StageInputLeafRef` into `(baseKind, offset, byteSize)`. -/
@[expose]
def LlmLeafResolved (graphInLocs : Array (Nat × Nat × Nat))
    (stagePlans : Array CompiledStagePlan) (stageOutLocs : Array (Nat × Nat))
    (stageScratchOff curStage : Nat) : StageInputLeafRef → Nat → Nat → Nat → Prop
  | .graphInput gi, bk, off, sz =>
    ∃ hgi : gi < graphInLocs.size, graphInLocs[gi]'hgi = (bk, off, sz)
  | .stageOutput srcStage srcOut, bk, off, sz =>
    srcStage < curStage ∧
    ∃ (hs : srcStage < stagePlans.size) (hl : srcStage < stageOutLocs.size)
      (ho : srcOut < (stagePlans[srcStage]'hs).outputSlices.size),
      let (outLocOff, outSpan) := stageOutLocs[srcStage]'hl
      let (relOff, sliceSz) := (stagePlans[srcStage]'hs).outputSlices[srcOut]'ho
      relOff + sliceSz ≤ outSpan ∧
      bk = LLM_BASE_BSS ∧ off = stageScratchOff + outLocOff + relOff ∧ sz = sliceSz

/-- Exact semantic match of `resolveChunkPackedSlotsAux`, including every `LLM_BASE_ZERO`
    inter-slot gap and trailing padding zero-fill. -/
@[expose]
def LlmPackedSlotsMatched (graphInLocs : Array (Nat × Nat × Nat))
    (stagePlans : Array CompiledStagePlan) (stageOutLocs : Array (Nat × Nat))
    (stageScratchOff curStage packBssOff physBytes : Nat) :
    Nat → List StageInputSlot → List LlmCopyOp → Prop
  | prevEnd, [], cps =>
    cps = (if prevEnd < physBytes then
      [{ dstBssOff := packBssOff + prevEnd, srcBaseKind := LLM_BASE_ZERO, srcOffset := 0, byteLen := physBytes - prevEnd }]
    else [])
  | prevEnd, sl :: rest, cps =>
    sl.offsetBytes % 64 = 0 ∧ 0 < sl.byteSize ∧ sl.byteSize % 8 = 0 ∧
    prevEnd ≤ sl.offsetBytes ∧ sl.offsetBytes + sl.byteSize ≤ physBytes ∧
    ∃ bk off restCps,
      LlmLeafResolved graphInLocs stagePlans stageOutLocs stageScratchOff curStage sl.src bk off sl.byteSize ∧
      let gap : List LlmCopyOp := if prevEnd < sl.offsetBytes then
        [{ dstBssOff := packBssOff + prevEnd, srcBaseKind := LLM_BASE_ZERO, srcOffset := 0, byteLen := sl.offsetBytes - prevEnd }]
      else []
      let op : LlmCopyOp := { dstBssOff := packBssOff + sl.offsetBytes, srcBaseKind := bk, srcOffset := off, byteLen := sl.byteSize }
      cps = gap ++ (op :: restCps) ∧
      LlmPackedSlotsMatched graphInLocs stagePlans stageOutLocs stageScratchOff curStage packBssOff physBytes
        (sl.offsetBytes + sl.byteSize) rest restCps

/-- Exact semantic match of `resolveChunkStageSurfacesAux` for one stage's HWX surfaces. -/
@[expose]
def LlmStageSurfacesMatched (constRelOff constBlobSize : Nat)
    (graphInLocs : Array (Nat × Nat × Nat)) (stagePlans : Array CompiledStagePlan)
    (stageOutLocs : Array (Nat × Nat)) (packLocs : Array Nat)
    (stageScratchOff curStage stageOutBssOff stageOutSpan : Nat)
    (inRefs : Array StageInputRef) :
    List (Bool × Nat) → Nat → Nat → List LlmBufDesc → List LlmCopyOp → Prop
  | [], inIdx, outCount, bufs, copies =>
    inIdx = inRefs.size ∧ outCount = 1 ∧ bufs = [] ∧ copies = []
  | (isOut, span) :: rest, inIdx, outCount, bufs, copies =>
    0 < span ∧ span % 64 = 0 ∧
    if isOut then
      outCount = 0 ∧ span = stageOutSpan ∧
      ∃ restBufs,
        bufs = { baseKind := LLM_BASE_BSS, offset := stageOutBssOff, size := span } :: restBufs ∧
        LlmStageSurfacesMatched constRelOff constBlobSize graphInLocs stagePlans stageOutLocs packLocs
          stageScratchOff curStage stageOutBssOff stageOutSpan inRefs rest inIdx 1 restBufs copies
    else
      ∃ hin : inIdx < inRefs.size,
        match inRefs[inIdx]'hin with
        | .graphInput gi =>
          ∃ bk off restBufs,
            LlmLeafResolved graphInLocs stagePlans stageOutLocs stageScratchOff curStage (.graphInput gi) bk off span ∧
            bufs = { baseKind := bk, offset := off, size := span } :: restBufs ∧
            LlmStageSurfacesMatched constRelOff constBlobSize graphInLocs stagePlans stageOutLocs packLocs
              stageScratchOff curStage stageOutBssOff stageOutSpan inRefs rest (inIdx + 1) outCount restBufs copies
        | .stageOutput srcStage srcOut =>
          ∃ bk off restBufs,
            LlmLeafResolved graphInLocs stagePlans stageOutLocs stageScratchOff curStage (.stageOutput srcStage srcOut) bk off span ∧
            bufs = { baseKind := bk, offset := off, size := span } :: restBufs ∧
            LlmStageSurfacesMatched constRelOff constBlobSize graphInLocs stagePlans stageOutLocs packLocs
              stageScratchOff curStage stageOutBssOff stageOutSpan inRefs rest (inIdx + 1) outCount restBufs copies
        | .staticConst off bytes =>
          off % 64 = 0 ∧ bytes = span ∧ off + bytes ≤ constBlobSize ∧
          ∃ restBufs,
            bufs = { baseKind := LLM_BASE_WEIGHTS, offset := constRelOff + off, size := span } :: restBufs ∧
            LlmStageSurfacesMatched constRelOff constBlobSize graphInLocs stagePlans stageOutLocs packLocs
              stageScratchOff curStage stageOutBssOff stageOutSpan inRefs rest (inIdx + 1) outCount restBufs copies
        | .packed physBytes slots =>
          physBytes = span ∧ !slots.isEmpty ∧
          let packBssOff := stageScratchOff + packLocs.getD inIdx 0
          ∃ slotCopies restBufs restCopies,
            LlmPackedSlotsMatched graphInLocs stagePlans stageOutLocs stageScratchOff curStage packBssOff physBytes 0 slots.toList slotCopies ∧
            bufs = { baseKind := LLM_BASE_BSS, offset := packBssOff, size := span } :: restBufs ∧
            copies = slotCopies ++ restCopies ∧
            LlmStageSurfacesMatched constRelOff constBlobSize graphInLocs stagePlans stageOutLocs packLocs
              stageScratchOff curStage stageOutBssOff stageOutSpan inRefs rest (inIdx + 1) outCount restBufs restCopies

/-- Exact semantic match of `buildChunkOutCopiesAux`. -/
@[expose]
def LlmOutCopiesMatched (stageOutLocs : Array (Nat × Nat)) (stageScratchOff : Nat) :
    List (Nat × Nat × Nat × Nat) → List (Nat × Nat) → List LlmCopyOp → Prop
  | [], [], [] => True
  | (stIdx, _, relOff, sz) :: rRest, (dstOff, expSz) :: dRest, cp :: cpRest =>
    sz = expSz ∧
    ∃ (hst : stIdx < stageOutLocs.size),
      cp = { dstBssOff := dstOff, srcBaseKind := LLM_BASE_BSS,
             srcOffset := stageScratchOff + (stageOutLocs[stIdx]'hst).1 + relOff, byteLen := sz } ∧
      LlmOutCopiesMatched stageOutLocs stageScratchOff rRest dRest cpRest
  | _, _, _ => False

private theorem resolveChunkLeaf_elim {graphInLocs : Array (Nat × Nat × Nat)}
    {stagePlans : Array CompiledStagePlan} {stageOutLocs : Array (Nat × Nat)}
    {stageScratchOff curStage : Nat} {leaf : StageInputLeafRef} {bk off sz : Nat}
    (h : resolveChunkLeaf graphInLocs stagePlans stageOutLocs stageScratchOff curStage leaf = .ok (bk, off, sz)) :
    LlmLeafResolved graphInLocs stagePlans stageOutLocs stageScratchOff curStage leaf bk off sz := by
  cases leaf with
  | graphInput gi =>
    unfold resolveChunkLeaf at h
    cases hg : graphInLocs[gi]? with
    | none => simp [hg] at h
    | some loc =>
      simp only [hg, Except.ok.injEq] at h
      rcases Array.getElem?_eq_some_iff.mp hg with ⟨hgi, hEq⟩
      exact ⟨hgi, hEq.trans h⟩
  | stageOutput srcStage srcOut =>
    unfold resolveChunkLeaf at h
    by_cases hge : srcStage ≥ curStage
    · simp [hge] at h
    · simp only [hge, ↓reduceIte] at h
      cases hsp : stagePlans[srcStage]? with
      | none => simp [hsp] at h
      | some sp =>
        cases hsl : stageOutLocs[srcStage]? with
        | none => simp [hsp, hsl] at h
        | some loc =>
          rcases loc with ⟨outLocOff, outSpan⟩
          simp only [hsp, hsl] at h
          cases ho : sp.outputSlices[srcOut]? with
          | none => simp [ho] at h
          | some sl =>
            rcases sl with ⟨relOff, sliceSz⟩
            simp only [ho] at h
            by_cases hgt : relOff + sliceSz > outSpan
            · simp [hgt] at h
            · simp only [hgt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h
              rcases Array.getElem?_eq_some_iff.mp hsp with ⟨hs, hSpEq⟩
              rcases Array.getElem?_eq_some_iff.mp hsl with ⟨hl, hLocEq⟩
              rcases Array.getElem?_eq_some_iff.mp ho with ⟨hoLt, hSlEq⟩
              have hoLt' : srcOut < (stagePlans[srcStage]'hs).outputSlices.size := by rw [hSpEq]; exact hoLt
              refine ⟨by omega, hs, hl, hoLt', ?_⟩
              have hSlEq' : (stagePlans[srcStage]'hs).outputSlices[srcOut]'hoLt' = (relOff, sliceSz) := by
                subst hSpEq; exact hSlEq
              simp only [hLocEq, hSlEq']
              exact ⟨by omega, h.1.symm, h.2.1.symm, h.2.2.symm⟩

private theorem resolveChunkPackedSlotsAux_elim
    {graphInLocs : Array (Nat × Nat × Nat)} {stagePlans : Array CompiledStagePlan}
    {stageOutLocs : Array (Nat × Nat)} {stageScratchOff curStage packBssOff physBytes prevEnd : Nat}
    {slots : List StageInputSlot} {acc res : List LlmCopyOp}
    (h : resolveChunkPackedSlotsAux graphInLocs stagePlans stageOutLocs stageScratchOff curStage packBssOff physBytes prevEnd slots acc = .ok res) :
    ∃ tail, res = acc.reverse ++ tail ∧
      LlmPackedSlotsMatched graphInLocs stagePlans stageOutLocs stageScratchOff curStage packBssOff physBytes prevEnd slots tail := by
  induction slots generalizing prevEnd acc with
  | nil =>
    unfold resolveChunkPackedSlotsAux at h; dsimp only at h
    have hEq := (Except.ok.inj h).symm
    by_cases hlt : prevEnd < physBytes
    · simp only [hlt, ↓reduceIte, List.reverse_cons] at hEq
      exact ⟨[{ dstBssOff := packBssOff + prevEnd, srcBaseKind := LLM_BASE_ZERO, srcOffset := 0, byteLen := physBytes - prevEnd }],
        hEq, by simp [LlmPackedSlotsMatched, hlt]⟩
    · simp only [hlt, ↓reduceIte] at hEq
      exact ⟨[], by simpa using hEq, by simp [LlmPackedSlotsMatched, hlt]⟩
  | cons sl rest ih =>
    unfold resolveChunkPackedSlotsAux at h
    split at h
    · cases h
    · rename_i hbad
      simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hbad
      obtain ⟨⟨bk, off, sz⟩, hLeaf, h1⟩ := eb_ok h
      by_cases hszNe : (sz != sl.byteSize) = true
      · simp [hszNe] at h1
      · simp only [hszNe, Bool.false_eq_true, ↓reduceIte] at h1
        simp only [bne_iff_ne, Decidable.not_not] at hszNe
        obtain ⟨tail, hRes, hRest⟩ := ih h1
        let gap : List LlmCopyOp := if prevEnd < sl.offsetBytes then
          [{ dstBssOff := packBssOff + prevEnd, srcBaseKind := LLM_BASE_ZERO, srcOffset := 0, byteLen := sl.offsetBytes - prevEnd }]
        else []
        let op : LlmCopyOp := { dstBssOff := packBssOff + sl.offsetBytes, srcBaseKind := bk, srcOffset := off, byteLen := sl.byteSize }
        have hRev : (op :: (if prevEnd < sl.offsetBytes then
            { dstBssOff := packBssOff + prevEnd, srcBaseKind := LLM_BASE_ZERO, srcOffset := 0, byteLen := sl.offsetBytes - prevEnd } :: acc
            else acc)).reverse = acc.reverse ++ (gap ++ [op]) := by
          by_cases hlt : prevEnd < sl.offsetBytes <;> simp [gap, hlt, List.append_assoc]
        refine ⟨gap ++ (op :: tail), ?_, ?_⟩
        · rw [hRes, hRev]; simp [List.append_assoc]
        · exact ⟨by omega, by omega, by omega, by omega, by omega, bk, off, tail,
            hszNe ▸ resolveChunkLeaf_elim hLeaf, rfl, hRest⟩

private theorem resolveChunkStageSurfacesAux_elim
    {constRelOff constBlobSize : Nat} {graphInLocs : Array (Nat × Nat × Nat)}
    {stagePlans : Array CompiledStagePlan} {stageOutLocs : Array (Nat × Nat)} {packLocs : Array Nat}
    {stageScratchOff curStage stageOutBssOff stageOutSpan : Nat}
    {inRefs : Array StageInputRef} {surfs : List (Bool × Nat)}
    {inIdx outCount finalIn finalOut : Nat}
    {accBufs resBufs : List LlmBufDesc} {accCopies resCopies : List LlmCopyOp}
    (h : resolveChunkStageSurfacesAux constRelOff constBlobSize graphInLocs stagePlans stageOutLocs packLocs
          stageScratchOff curStage stageOutBssOff stageOutSpan inRefs surfs inIdx outCount accBufs accCopies =
          .ok (resBufs, resCopies, finalIn, finalOut))
    (hFinIn : finalIn = inRefs.size) (hFinOut : finalOut = 1) :
    ∃ tailBufs tailCopies,
      resBufs = accBufs.reverse ++ tailBufs ∧
      resCopies = accCopies.reverse ++ tailCopies ∧
      LlmStageSurfacesMatched constRelOff constBlobSize graphInLocs stagePlans stageOutLocs packLocs
        stageScratchOff curStage stageOutBssOff stageOutSpan inRefs surfs inIdx outCount tailBufs tailCopies := by
  induction surfs generalizing inIdx outCount accBufs accCopies with
  | nil =>
    simp only [resolveChunkStageSurfacesAux, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨[], [], by simp, by simp, hFinIn, hFinOut, rfl, rfl⟩
  | cons sf rest ih =>
    rcases sf with ⟨isOut, span⟩
    unfold resolveChunkStageSurfacesAux at h
    split at h
    · cases h
    · rename_i hSpanBad
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hSpanBad
      cases isOut with
      | true =>
        simp only [↓reduceIte] at h
        split at h
        · cases h
        · split at h
          · cases h
          · rename_i hOut0 hSpEq
            simp only [bne_iff_ne, Decidable.not_not] at hOut0 hSpEq
            obtain ⟨tb, tc, hrb, hrc, hrm⟩ := ih h
            refine ⟨{ baseKind := LLM_BASE_BSS, offset := stageOutBssOff, size := span } :: tb, tc,
              by simpa [List.reverse_cons, List.append_assoc] using hrb, hrc,
              by omega, by omega, ?_⟩
            simp only [↓reduceIte]
            exact ⟨hOut0, hSpEq, tb, rfl, by simpa [hOut0] using hrm⟩
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        cases href : inRefs[inIdx]? with
        | none => simp [href] at h
        | some ref =>
          rcases Array.getElem?_eq_some_iff.mp href with ⟨hin, hRefEq⟩
          simp only [href] at h
          cases ref with
          | graphInput gi =>
            obtain ⟨⟨bk, off, sz⟩, hLeaf, h1⟩ := eb_ok h
            split at h1
            · cases h1
            · rename_i hszNe; simp only [bne_iff_ne, Decidable.not_not] at hszNe
              obtain ⟨tb, tc, hrb, hrc, hrm⟩ := ih h1
              refine ⟨{ baseKind := bk, offset := off, size := span } :: tb, tc,
                by simpa [List.reverse_cons, List.append_assoc] using hrb, hrc,
                by omega, by omega, ?_⟩
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨hin, ?_⟩
              rw [hRefEq]; exact ⟨bk, off, tb, hszNe ▸ resolveChunkLeaf_elim hLeaf, rfl, hrm⟩
          | stageOutput srcStage srcOut =>
            obtain ⟨⟨bk, off, sz⟩, hLeaf, h1⟩ := eb_ok h
            split at h1
            · cases h1
            · rename_i hszNe; simp only [bne_iff_ne, Decidable.not_not] at hszNe
              obtain ⟨tb, tc, hrb, hrc, hrm⟩ := ih h1
              refine ⟨{ baseKind := bk, offset := off, size := span } :: tb, tc,
                by simpa [List.reverse_cons, List.append_assoc] using hrb, hrc,
                by omega, by omega, ?_⟩
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨hin, ?_⟩
              rw [hRefEq]; exact ⟨bk, off, tb, hszNe ▸ resolveChunkLeaf_elim hLeaf, rfl, hrm⟩
          | staticConst off bytes =>
            by_cases hcb : (off % 64 != 0 || bytes != span || decide (off + bytes > constBlobSize)) = true
            · simp [hcb] at h
            · simp only [hcb, Bool.false_eq_true, ↓reduceIte] at h
              simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hcb
              obtain ⟨tb, tc, hrb, hrc, hrm⟩ := ih h
              refine ⟨{ baseKind := LLM_BASE_WEIGHTS, offset := constRelOff + off, size := span } :: tb, tc,
                by simpa [List.reverse_cons, List.append_assoc] using hrb, hrc,
                by omega, by omega, ?_⟩
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨hin, ?_⟩
              rw [hRefEq]; exact ⟨by omega, by omega, by omega, tb, rfl, hrm⟩
          | packed physBytes slots =>
            by_cases hpb : (physBytes != span || slots.isEmpty) = true
            · simp [hpb] at h
            · simp only [hpb, Bool.false_eq_true, ↓reduceIte] at h
              simp only [Bool.or_eq_true, bne_iff_ne] at hpb
              obtain ⟨slotCopies, hSl, h1⟩ := eb_ok h
              obtain ⟨scTail, hScEq, hScM⟩ := resolveChunkPackedSlotsAux_elim hSl
              simp only [List.reverse_nil, List.nil_append] at hScEq
              rw [hScEq] at h1
              obtain ⟨tb, tc, hrb, hrc, hrm⟩ := ih h1
              refine ⟨{ baseKind := LLM_BASE_BSS, offset := stageScratchOff + packLocs.getD inIdx 0, size := span } :: tb,
                scTail ++ tc,
                by simpa [List.reverse_cons, List.append_assoc] using hrb,
                by simpa [List.reverse_append, List.reverse_reverse, List.append_assoc] using hrc,
                by omega, by omega, ?_⟩
              simp only [Bool.false_eq_true, ↓reduceIte]
              refine ⟨hin, ?_⟩
              rw [hRefEq]
              have hneSlots : (!slots.isEmpty) = true := by
                cases he : slots.isEmpty with
                | false => rfl
                | true => simp [he] at hpb
              exact ⟨by omega, hneSlots, scTail, tb, tc, hScM, rfl, rfl, hrm⟩

private theorem buildChunkStepsAux_elim
    {plan : CompiledChunkPlan} {localLay : ChunkStageLocalLayout}
    {graphInLocs : Array (Nat × Nat × Nat)} {stageScratchOff idx : Nat}
    {acc res : List LlmStepPlan}
    (h : buildChunkStepsAux plan localLay graphInLocs stageScratchOff idx acc = .ok res) :
    ∃ (hResLen : res.length = acc.length + (plan.stages.size - idx)),
      res.take acc.length = acc.reverse ∧
      ∀ s (hs : s < plan.stages.size) (hle : idx ≤ s),
        let sp := plan.stages[s]'hs
        let (outLocOff, outSpan) := localLay.stageOutLocs.getD s (0, 0)
        let packLocs := localLay.stagePackLocs.getD s #[]
        let st := res[acc.length + (s - idx)]'(by omega)
        st.progIdx = localLay.progStartIdx + s ∧
        LlmStageSurfacesMatched localLay.constRelOff plan.constantsBlob.size graphInLocs plan.stages
          localLay.stageOutLocs packLocs stageScratchOff s (stageScratchOff + outLocOff) outSpan
          sp.inputRefs sp.surfaces.toList 0 0 st.bufs st.copies := by
  suffices ∀ r idx acc (h : buildChunkStepsAux plan localLay graphInLocs stageScratchOff idx acc = .ok res)
      (hrem : plan.stages.size - idx = r),
      ∃ (hResLen : res.length = acc.length + (plan.stages.size - idx)),
        res.take acc.length = acc.reverse ∧
        ∀ s (hs : s < plan.stages.size) (hle : idx ≤ s),
          let sp := plan.stages[s]'hs
          let (outLocOff, outSpan) := localLay.stageOutLocs.getD s (0, 0)
          let packLocs := localLay.stagePackLocs.getD s #[]
          let st := res[acc.length + (s - idx)]'(by omega)
          st.progIdx = localLay.progStartIdx + s ∧
          LlmStageSurfacesMatched localLay.constRelOff plan.constantsBlob.size graphInLocs plan.stages
            localLay.stageOutLocs packLocs stageScratchOff s (stageScratchOff + outLocOff) outSpan
            sp.inputRefs sp.surfaces.toList 0 0 st.bufs st.copies from
    this (plan.stages.size - idx) idx acc h rfl
  intro r
  induction r with
  | zero =>
    intro idx acc h hrem
    unfold buildChunkStepsAux at h
    have hge : ¬ (idx < plan.stages.size) := by omega
    simp only [hge, ↓reduceDIte, Except.ok.injEq] at h
    subst h
    exact ⟨by simp; omega, by rw [show acc.length = acc.reverse.length from List.length_reverse.symm, List.take_length],
      fun s hs hle => by omega⟩
  | succ r ih =>
    intro idx acc h hrem
    have hlt : idx < plan.stages.size := by omega
    unfold buildChunkStepsAux at h
    simp only [hlt, ↓reduceDIte] at h
    obtain ⟨⟨bufs, copies, inIdx, outCount⟩, hSurfs, h1⟩ := eb_ok h
    split at h1
    · cases h1
    · split at h1
      · cases h1
      · rename_i houtNe hinNe
        simp only [bne_iff_ne, Decidable.not_not] at houtNe hinNe
        let st0 : LlmStepPlan := { progIdx := localLay.progStartIdx + idx, bufs := bufs, copies := copies }
        obtain ⟨hLen, hTake, hRest⟩ := ih (idx + 1) (st0 :: acc) h1 (by omega)
        have hLen' : res.length = acc.length + (plan.stages.size - idx) := by simp only [List.length_cons] at hLen; omega
        have hTk' : res.take acc.length = acc.reverse := by
          have hh := congrArg (List.take acc.length) hTake
          simp only [List.length_cons, List.take_take, Nat.min_eq_left (Nat.le_succ _), List.reverse_cons] at hh
          rw [List.take_append_of_le_length (by simp)] at hh
          exact hh.trans (by rw [show acc.length = acc.reverse.length from List.length_reverse.symm, List.take_length])
        obtain ⟨tb, tc, hrb, hrc, hrm⟩ := resolveChunkStageSurfacesAux_elim hSurfs hinNe houtNe
        simp only [List.reverse_nil, List.nil_append] at hrb hrc
        refine ⟨hLen', hTk', fun s hs hle => ?_⟩
        by_cases heq : s = idx
        · subst heq
          have hAt0 : res[acc.length]'(by omega) = st0 := by
            have hTakeLen : acc.length < (res.take (acc.length + 1)).length := by
              rw [show acc.length + 1 = (st0 :: acc).length from rfl, hTake]; simp
            have hh : (res.take (acc.length + 1))[acc.length]'hTakeLen = st0 := by
              have hEq1 : (st0 :: acc).length = acc.length + 1 := rfl
              simp only [← hEq1, hTake, List.reverse_cons]; rw [List.getElem_append_right (by simp)]; simp
            rwa [List.getElem_take] at hh
          simp only [Nat.sub_self, Nat.add_zero, hAt0]
          exact ⟨rfl, by simpa [st0, ← hrb, ← hrc] using hrm⟩
        · have hidx : acc.length + (s - idx) = (st0 :: acc).length + (s - (idx + 1)) := by simp; omega
          simpa [hidx] using hRest s hs (by omega)

private theorem buildChunkOutCopiesAux_elim
    {outRefs : List (Nat × Nat × Nat × Nat)} {dstBssOffs : List (Nat × Nat)}
    {stageOutLocs : Array (Nat × Nat)} {stageScratchOff : Nat} {acc res : List LlmCopyOp}
    (h : buildChunkOutCopiesAux outRefs dstBssOffs stageOutLocs stageScratchOff acc = .ok res) :
    ∃ tail, res = acc.reverse ++ tail ∧ LlmOutCopiesMatched stageOutLocs stageScratchOff outRefs dstBssOffs tail := by
  induction outRefs generalizing dstBssOffs acc with
  | nil =>
    cases dstBssOffs with
    | nil =>
      simp only [buildChunkOutCopiesAux, Except.ok.injEq] at h
      exact ⟨[], by simpa using h.symm, trivial⟩
    | cons _ _ => simp [buildChunkOutCopiesAux] at h
  | cons r rRest ih =>
    cases dstBssOffs with
    | nil => simp [buildChunkOutCopiesAux] at h
    | cons d dRest =>
      rcases r with ⟨stIdx, oIdx, relOff, sz⟩
      rcases d with ⟨dstOff, expSz⟩
      unfold buildChunkOutCopiesAux at h
      split at h
      · cases h
      · rename_i hszNe; simp only [bne_iff_ne, Decidable.not_not] at hszNe
        cases hloc : stageOutLocs[stIdx]? with
        | none => simp [hloc] at h
        | some loc =>
          rcases loc with ⟨outLocOff, outSpan⟩
          simp only [hloc] at h
          rcases Array.getElem?_eq_some_iff.mp hloc with ⟨hst, hLocEq⟩
          let cp0 : LlmCopyOp := {
            dstBssOff := dstOff, srcBaseKind := LLM_BASE_BSS,
            srcOffset := stageScratchOff + outLocOff + relOff, byteLen := sz
          }
          obtain ⟨tail, hRes, hM⟩ := ih h
          refine ⟨cp0 :: tail, by simpa [List.reverse_cons, List.append_assoc] using hRes, ?_⟩
          exact ⟨hszNe, hst, by simp [cp0, hLocEq], hM⟩

end Vane.Proofs.Elf.LlmPlan
