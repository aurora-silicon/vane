module

import all Vane.Proofs.Elf.Core.Layout
public import Vane.Proofs.Elf.Core.Layout
public import Vane.Spec.VaneMachine

public section

/-!
# Shared Compiled ELF64 Semantic DAG Plan Specs (`Vane.Proofs.Elf.Plan`)

Defines `pcAt`, `rodataAddr`, `accelExecCount_append`, and the semantic DAG planning predicates
and extraction lemmas (`SectionBytesValid`, `LeafBssResolved`, `PackedSlotsMatched`,
`StageSurfsMatched`, `GatherOutputsMatched`, `OutputBssPlan`, `validateGraphInputsAux_spec`,
`planStagesAux_spec`, `planGraphOutputsAux_spec`) shared by `VaneServer` proofs.
-/

namespace Vane.Proofs.Elf.Plan

open AsmCore
open AsmCore.Process
open Arm64
open Arm64.Process
open Vane.Hwx
open Vane.Sections
open Vane.Verify
open Vane.Backend.Partition
open Vane.VerifyChain
open Vane.VerifiedHwx
open Vane.Elf
open Vane.Spec
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Proofs.Elf.Layout

-- ============================================================================
-- 1. Pure Address, Trace & BitVec Arithmetic Helpers
-- ============================================================================

/-- Instruction PC for `_start` instruction index `idx`. -/
@[expose] def pcAt (idx : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (ENTRY_VADDR + 4 * idx)

/-- Segment 0 `.rodata` virtual address at file/segment offset `off`. -/
@[expose] def rodataAddr (off : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (SEG0_VADDR + off)

theorem pcAt_add4 (idx : Nat) : pcAt idx + 4#64 = pcAt (idx + 1) := by
  unfold pcAt
  rw [show (4#64 : BitVec 64) = BitVec.ofNat 64 4 from rfl, bv64_add_ofNat]
  exact congrArg (BitVec.ofNat 64) (by omega)

theorem rodataAddr_add (off d : Nat) :
    rodataAddr off + BitVec.ofNat 64 d = rodataAddr (off + d) := by
  unfold rodataAddr; rw [bv64_add_ofNat, Nat.add_assoc]

theorem accelExecCount_append (a b : List VaneEffect) :
    accelExecCount (a ++ b) = accelExecCount a + accelExecCount b := by
  induction a with
  | nil => simp [accelExecCount]
  | cons e rest ih =>
    cases e with
    | ane ae =>
      cases ae <;> simp [accelExecCount, ih, Nat.add_assoc]

-- ============================================================================
-- 2. Semantic DAG Plan Predicates
-- ============================================================================

/-- Section byte-size validity enforced by `checkSectionValid` and `AneH17.findSectionByKind`. -/
@[expose] def SectionBytesValid (bs : ByteArray) : Prop :=
  minSectionSize ≤ bs.size ∧ bs.size ≤ maxSectionSize ∧ bs.size % 4 = 0

/-- Resolved `.bss` slice `(bssOff, sz)` for a non-nested `StageInputLeafRef`. -/
def LeafBssResolved (inLayout : List (Nat × Nat)) (stages : Array CompiledStage)
    (stageOutBss : List (Nat × Nat)) (curStage : Nat)
    (leaf : StageInputLeafRef) (bssOff sz : Nat) : Prop :=
  match leaf with
  | .graphInput gi =>
    ∃ hgi : gi < inLayout.length, inLayout[gi]'hgi = (bssOff, sz)
  | .stageOutput srcStage srcOut =>
    srcStage < curStage ∧
    ∃ (hs : srcStage < stages.size) (hb : srcStage < stageOutBss.length)
      (ho : srcOut < (stages[srcStage]'hs).outputs.size),
      let stSrc := stages[srcStage]'hs
      let (outBaseOff, outSpan) := stageOutBss[srcStage]'hb
      let relOff := stagePackedOutOffset stSrc.outputs srcOut
      let outSz := alignedSurfaceBytes4D (stSrc.outputs[srcOut]'ho).shape
      relOff % 64 = 0 ∧ 0 < outSz ∧ outSz % 64 = 0 ∧ relOff + outSz ≤ outSpan ∧
      bssOff = outBaseOff + relOff ∧ sz = outSz

theorem LeafBssResolved.mono_stageOutBss {inLayout : List (Nat × Nat)} {stages : Array CompiledStage}
    {pre suf : List (Nat × Nat)} {curStage : Nat} {leaf : StageInputLeafRef} {bssOff sz : Nat}
    (h : LeafBssResolved inLayout stages pre curStage leaf bssOff sz) :
    LeafBssResolved inLayout stages (pre ++ suf) curStage leaf bssOff sz := by
  cases leaf with
  | graphInput gi => exact h
  | stageOutput srcStage srcOut =>
    rcases h with ⟨hlt, hs, hb, ho, hrest⟩
    refine ⟨hlt, hs, by simp; omega, ho, ?_⟩
    simpa [List.getElem_append_left hb] using hrest

/-- Exact correspondence between `.packed` `slots` and emitted `ElfCopyOp`s into `[packOff, +physBytes)`. -/
def PackedSlotsMatched (inLayout : List (Nat × Nat)) (stages : Array CompiledStage)
    (stageOutBss : List (Nat × Nat)) (curStage packOff physBytes : Nat) :
    Nat → List StageInputSlot → List ElfCopyOp → Prop
  | _, [], [] => True
  | prevEnd, sl :: restSlots, cp :: restCps =>
    sl.offsetBytes % 64 = 0 ∧ 0 < sl.byteSize ∧ sl.byteSize % 8 = 0 ∧
    prevEnd ≤ sl.offsetBytes ∧ sl.offsetBytes + sl.byteSize ≤ physBytes ∧
    LeafBssResolved inLayout stages stageOutBss curStage sl.src cp.srcBssOff sl.byteSize ∧
    cp.dstBssOff = packOff + sl.offsetBytes ∧ cp.byteLen = sl.byteSize ∧
    PackedSlotsMatched inLayout stages stageOutBss curStage packOff physBytes
      (sl.offsetBytes + sl.byteSize) restSlots restCps
  | _, _, _ => False

theorem PackedSlotsMatched.mono_stageOutBss {inLayout : List (Nat × Nat)} {stages : Array CompiledStage}
    {pre suf : List (Nat × Nat)} {curStage packOff physBytes prevEnd : Nat}
    {slots : List StageInputSlot} {cps : List ElfCopyOp}
    (h : PackedSlotsMatched inLayout stages pre curStage packOff physBytes prevEnd slots cps) :
    PackedSlotsMatched inLayout stages (pre ++ suf) curStage packOff physBytes prevEnd slots cps := by
  induction slots generalizing prevEnd cps with
  | nil => cases cps <;> exact h
  | cons sl rest ih =>
    cases cps with
    | nil => exact h
    | cons cp restCps =>
      rcases h with ⟨h1, h2, h3, h4, h5, hleaf, h6, h7, hrec⟩
      exact ⟨h1, h2, h3, h4, h5, hleaf.mono_stageOutBss, h6, h7, ih hrec⟩

/-- Exact correspondence between a stage's HWX surfaces, `inputRefs`, `ElfBufSpec`s, and `ElfCopyOp`s
    with all packed input buffers allocated monotonically inside `[curBss, endBss)`. -/
def StageSurfsMatched (constRodataOff constBlobSize : Nat) (inLayout : List (Nat × Nat))
    (stages : Array CompiledStage) (stageOutBss : List (Nat × Nat))
    (curStage outOff outSpan : Nat) (inRefs : Array StageInputRef) :
    List ValidatedSurface → Nat → Nat → Nat → Nat → List ElfBufSpec → List ElfCopyOp → Prop
  | [], inIdx, outCount, curBss, endBss, [], [] =>
    inIdx = inRefs.size ∧ outCount = 1 ∧ curBss = endBss
  | sf :: restSurfs, inIdx, outCount, curBss, endBss, buf :: restBufs, copies =>
    let span := sf.span.toNat
    0 < span ∧ span % 64 = 0 ∧
    match sf.direction with
    | .output =>
      outCount = 0 ∧ span = outSpan ∧
      buf = { inRodata := false, offset := outOff, size := span } ∧
      StageSurfsMatched constRodataOff constBlobSize inLayout stages stageOutBss
        curStage outOff outSpan inRefs restSurfs inIdx 1 curBss endBss restBufs copies
    | .input =>
      ∃ hIn : inIdx < inRefs.size,
      match inRefs[inIdx]'hIn with
      | .graphInput gi =>
        ∃ bssOff, LeafBssResolved inLayout stages stageOutBss curStage (.graphInput gi) bssOff span ∧
        buf = { inRodata := false, offset := bssOff, size := span } ∧
        StageSurfsMatched constRodataOff constBlobSize inLayout stages stageOutBss
          curStage outOff outSpan inRefs restSurfs (inIdx + 1) outCount curBss endBss restBufs copies
      | .stageOutput srcStage srcOut =>
        ∃ bssOff, LeafBssResolved inLayout stages stageOutBss curStage (.stageOutput srcStage srcOut) bssOff span ∧
        buf = { inRodata := false, offset := bssOff, size := span } ∧
        StageSurfsMatched constRodataOff constBlobSize inLayout stages stageOutBss
          curStage outOff outSpan inRefs restSurfs (inIdx + 1) outCount curBss endBss restBufs copies
      | .staticConst off bytes =>
        off % 64 = 0 ∧ bytes = span ∧ off + bytes ≤ constBlobSize ∧
        buf = { inRodata := true, offset := constRodataOff + off, size := span } ∧
        StageSurfsMatched constRodataOff constBlobSize inLayout stages stageOutBss
          curStage outOff outSpan inRefs restSurfs (inIdx + 1) outCount curBss endBss restBufs copies
      | .packed physBytes slots =>
        let packOff := alignUp curBss 64
        physBytes = span ∧ slots.isEmpty = false ∧
        buf = { inRodata := false, offset := packOff, size := span } ∧
        ∃ slotCopies restCopies,
          copies = restCopies ++ slotCopies.reverse ∧
          PackedSlotsMatched inLayout stages stageOutBss curStage packOff physBytes 0 slots.toList slotCopies ∧
          StageSurfsMatched constRodataOff constBlobSize inLayout stages stageOutBss
            curStage outOff outSpan inRefs restSurfs (inIdx + 1) outCount (packOff + physBytes) endBss restBufs restCopies
  | _, _, _, _, _, _, _ => False

theorem StageSurfsMatched.mono_stageOutBss {constRodataOff constBlobSize : Nat}
    {inLayout : List (Nat × Nat)} {stages : Array CompiledStage}
    {pre suf : List (Nat × Nat)} {curStage outOff outSpan : Nat}
    {inRefs : Array StageInputRef} {surfs : List ValidatedSurface}
    {inIdx outCount curBss endBss : Nat} {bufs : List ElfBufSpec} {copies : List ElfCopyOp}
    (h : StageSurfsMatched constRodataOff constBlobSize inLayout stages pre curStage outOff outSpan
      inRefs surfs inIdx outCount curBss endBss bufs copies) :
    StageSurfsMatched constRodataOff constBlobSize inLayout stages (pre ++ suf) curStage outOff outSpan
      inRefs surfs inIdx outCount curBss endBss bufs copies := by
  induction surfs generalizing inIdx outCount curBss bufs copies with
  | nil => cases bufs <;> cases copies <;> exact h
  | cons sf rest ih =>
    cases bufs with
    | nil => exact h
    | cons buf restBufs =>
      rcases h with ⟨hpos, hmod, hdir⟩
      refine ⟨hpos, hmod, ?_⟩
      cases hd : sf.direction with
      | output =>
        rw [hd] at hdir; rcases hdir with ⟨ho0, hsp, hbuf, hrec⟩
        exact ⟨ho0, hsp, hbuf, ih hrec⟩
      | input =>
        rw [hd] at hdir; rcases hdir with ⟨hIn, hrf⟩
        refine ⟨hIn, ?_⟩
        cases hget : inRefs[inIdx]'hIn with
        | graphInput gi =>
          rw [hget] at hrf; rcases hrf with ⟨bo, hl, hb, hrec⟩
          exact ⟨bo, hl.mono_stageOutBss, hb, ih hrec⟩
        | stageOutput ss so =>
          rw [hget] at hrf; rcases hrf with ⟨bo, hl, hb, hrec⟩
          exact ⟨bo, hl.mono_stageOutBss, hb, ih hrec⟩
        | staticConst off bytes =>
          rw [hget] at hrf; rcases hrf with ⟨h1, h2, h3, hb, hrec⟩
          exact ⟨h1, h2, h3, hb, ih hrec⟩
        | packed physBytes slots =>
          rw [hget] at hrf; rcases hrf with ⟨h1, h2, hb, sc, rc, hcp, hpk, hrec⟩
          exact ⟨h1, h2, hb, sc, rc, hcp, hpk.mono_stageOutBss, ih hrec⟩

/-- Exact correspondence between graph outputs (`part.outputs`) and emitted gather `CopyOp`s. -/
def GatherOutputsMatched (stages : Array CompiledStage) (stageOutBss : List (Nat × Nat))
    (dstBase : Nat) : Nat → List ChainOutputRef → List ElfCopyOp → Nat → Prop
  | accBytes, [], [], totBytes => accBytes = totBytes
  | accBytes, o :: restOuts, cp :: restCps, totBytes =>
    ∃ (hs : o.stageIdx < stages.size) (hb : o.stageIdx < stageOutBss.length)
      (ho : o.outputIdx < (stages[o.stageIdx]'hs).outputs.size),
      let st := stages[o.stageIdx]'hs
      let (outBaseOff, outSpan) := stageOutBss[o.stageIdx]'hb
      let relOff := stagePackedOutOffset st.outputs o.outputIdx
      let sz := alignedSurfaceBytes4D (st.outputs[o.outputIdx]'ho).shape
      relOff % 64 = 0 ∧ 0 < sz ∧ sz % 64 = 0 ∧ relOff + sz ≤ outSpan ∧
      cp = { dstBssOff := dstBase + accBytes, srcBssOff := outBaseOff + relOff, byteLen := sz } ∧
      GatherOutputsMatched stages stageOutBss dstBase (accBytes + sz) restOuts restCps totBytes
  | _, _, _, _ => False

/-- Whole-graph output layout plan (either single-output zero-copy or multi-output gather). -/
inductive OutputBssPlan (stages : Array CompiledStage) (stageOutBss : List (Nat × Nat))
    (afterStagesBss outBaseBssOff totalOutputBytes totalBssUsed : Nat)
    (outs : List ChainOutputRef) (outCopies : List ElfCopyOp) : Prop where
  | single (o : ChainOutputRef)
      (hOuts : outs = [o]) (hCopies : outCopies = [])
      (hs : o.stageIdx < stages.size) (hb : o.stageIdx < stageOutBss.length)
      (ho : o.outputIdx < (stages[o.stageIdx]'hs).outputs.size)
      (hRelMod : stagePackedOutOffset (stages[o.stageIdx]'hs).outputs o.outputIdx % 64 = 0)
      (hSzPos : 0 < alignedSurfaceBytes4D ((stages[o.stageIdx]'hs).outputs[o.outputIdx]'ho).shape)
      (hSzMod : alignedSurfaceBytes4D ((stages[o.stageIdx]'hs).outputs[o.outputIdx]'ho).shape % 64 = 0)
      (hFit : stagePackedOutOffset (stages[o.stageIdx]'hs).outputs o.outputIdx +
        alignedSurfaceBytes4D ((stages[o.stageIdx]'hs).outputs[o.outputIdx]'ho).shape ≤ (stageOutBss[o.stageIdx]'hb).2)
      (hBase : outBaseBssOff = (stageOutBss[o.stageIdx]'hb).1 +
        stagePackedOutOffset (stages[o.stageIdx]'hs).outputs o.outputIdx)
      (hTot : totalOutputBytes = alignedSurfaceBytes4D ((stages[o.stageIdx]'hs).outputs[o.outputIdx]'ho).shape)
      (hBss : totalBssUsed = afterStagesBss) :
      OutputBssPlan stages stageOutBss afterStagesBss outBaseBssOff totalOutputBytes totalBssUsed outs outCopies
  | gather
      (hBaseGe : afterStagesBss ≤ outBaseBssOff)
      (hBss : totalBssUsed = outBaseBssOff + totalOutputBytes)
      (hMatch : GatherOutputsMatched stages stageOutBss outBaseBssOff 0 outs outCopies totalOutputBytes) :
      OutputBssPlan stages stageOutBss afterStagesBss outBaseBssOff totalOutputBytes totalBssUsed outs outCopies

-- ============================================================================
-- 3. Structural Extraction & Monotonicity Lemmas
-- ============================================================================

private theorem checkSectionValid_elim {lbl : String} {bs : ByteArray}
    (h : checkSectionValid lbl bs = .ok ()) : SectionBytesValid bs := by
  unfold checkSectionValid at h
  rcases except_ite_ok h with ⟨hOk, _⟩
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne] at hOk
  exact ⟨by omega, by omega, by omega⟩

private theorem validateGraphInputsAux_spec (inputs : List ChainInputInfo) (curOff : Nat)
    (acc : List (Nat × Nat)) (res : List (Nat × Nat)) (endOff : Nat)
    (h : validateGraphInputsAux inputs curOff acc = .ok (res, endOff)) :
    ∃ (tail : List (Nat × Nat)) (hLen : tail.length = inputs.length),
      res = acc.reverse ++ tail ∧
      endOff = curOff + (tail.map Prod.snd).sum ∧
      ∀ i (hi : i < inputs.length),
        let p := tail[i]'(hLen.symm ▸ hi)
        p.2 = (inputs[i]'hi).bytes ∧ 0 < p.2 ∧ p.2 % 64 = 0 ∧
        p.1 = curOff + ((tail.take i).map Prod.snd).sum := by
  induction inputs generalizing curOff acc with
  | nil =>
    simp only [validateGraphInputsAux, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨[], rfl, by simp, by simp, fun _ hi => by simp at hi⟩
  | cons inp rest ih =>
    unfold validateGraphInputsAux at h
    rcases except_ite_ok h with ⟨hOk, hRec⟩
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hOk
    have hPos : 0 < inp.bytes := by omega
    have hMod : inp.bytes % 64 = 0 := by omega
    rcases ih (curOff + inp.bytes) ((curOff, inp.bytes) :: acc) hRec with
      ⟨tail, hLen, hRes, hEnd, hAt⟩
    refine ⟨(curOff, inp.bytes) :: tail, by simp [hLen], ?_, ?_, fun i hi => ?_⟩
    · simpa [List.reverse_cons, List.append_assoc] using hRes
    · simp only [List.map_cons, List.sum_cons]; omega
    · cases i with
      | zero => simp [hPos, hMod]
      | succ i' =>
        have hi' : i' < rest.length := by simpa using hi
        rcases hAt i' hi' with ⟨hb, hp, hm, hoff⟩
        refine ⟨hb, hp, hm, ?_⟩
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ]
        omega

private theorem resolveLeafBss_spec {inLayout : List (Nat × Nat)} {stages : Array CompiledStage}
    {stageOutBss : List (Nat × Nat)} {curStage : Nat} {leaf : StageInputLeafRef} {bssOff sz : Nat}
    (h : resolveLeafBss inLayout stages stageOutBss curStage leaf = .ok (bssOff, sz)) :
    LeafBssResolved inLayout stages stageOutBss curStage leaf bssOff sz := by
  cases leaf with
  | graphInput gi =>
    simp only [resolveLeafBss] at h
    cases hg : inLayout[gi]? with
    | none => simp [hg] at h
    | some p =>
      simp only [hg, Except.ok.injEq] at h
      rcases List.getElem?_eq_some_iff.mp hg with ⟨hgi, hpeq⟩
      exact ⟨hgi, hpeq.trans h⟩
  | stageOutput srcStage srcOut =>
    simp only [resolveLeafBss] at h
    rcases except_ite_ok h with ⟨hLt, h⟩
    have hSrcLt : srcStage < curStage := by omega
    cases hs : stages[srcStage]? with
    | none => simp [hs] at h
    | some stSrc =>
      cases hb : stageOutBss[srcStage]? with
      | none => simp [hs, hb] at h
      | some sp =>
        rcases sp with ⟨outBaseOff, outSpan⟩
        simp only [hs, hb] at h
        cases ho : stSrc.outputs[srcOut]? with
        | none => simp [ho] at h
        | some outInfo =>
          simp only [ho] at h
          rcases except_ite_ok h with ⟨hOk, hEq⟩
          simp only [Except.ok.injEq, Prod.mk.injEq] at hEq
          rcases Array.getElem?_eq_some_iff.mp hs with ⟨hsLt, hStEq⟩
          rcases List.getElem?_eq_some_iff.mp hb with ⟨hbLt, hSpEq⟩
          rcases Array.getElem?_eq_some_iff.mp ho with ⟨hoLt, hOEq⟩
          simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hOk
          refine ⟨hSrcLt, hsLt, hbLt, by rw [hStEq]; exact hoLt, ?_⟩
          dsimp only []
          have hSp : stageOutBss[srcStage]'hbLt = (outBaseOff, outSpan) := hSpEq
          have hOut : (stages[srcStage]'hsLt).outputs[srcOut]'(by rw [hStEq]; exact hoLt) = outInfo := by
            subst hStEq; exact hOEq
          rw [hSp]; dsimp only []
          have hRelEq : stagePackedOutOffset (stages[srcStage]'hsLt).outputs srcOut =
              stagePackedOutOffset stSrc.outputs srcOut := by rw [hStEq]
          rw [hRelEq, hOut]
          omega

private theorem resolvePackedSlotsAux_spec {inLayout : List (Nat × Nat)}
    {stages : Array CompiledStage} {stageOutBss : List (Nat × Nat)}
    {curStage packOff physBytes prevEnd : Nat} {slots : List StageInputSlot}
    {acc res : List CopyOpSpec}
    (h : resolvePackedSlotsAux inLayout stages stageOutBss curStage packOff physBytes prevEnd slots acc = .ok res) :
    ∃ tail : List CopyOpSpec,
      res = acc.reverse ++ tail ∧
      PackedSlotsMatched inLayout stages stageOutBss curStage packOff physBytes prevEnd slots (tail.map toElfCopyOp) := by
  induction slots generalizing prevEnd acc with
  | nil =>
    simp only [resolvePackedSlotsAux, Except.ok.injEq] at h
    exact ⟨[], by simp [h], trivial⟩
  | cons sl rest ih =>
    unfold resolvePackedSlotsAux at h
    rcases except_ite_ok h with ⟨hOk, h⟩
    simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hOk
    cases hl : resolveLeafBss inLayout stages stageOutBss curStage sl.src with
    | error e => simp [hl] at h
    | ok p =>
      rcases p with ⟨srcBssOff, srcSize⟩
      simp only [hl] at h
      rcases except_ite_ok h with ⟨hSzEq, hRec⟩
      have hSz : srcSize = sl.byteSize := by simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hSzEq; exact hSzEq
      rcases ih hRec with ⟨tail, hRes, hMatch⟩
      let op : CopyOpSpec := { dstBssOff := packOff + sl.offsetBytes, srcBssOff := srcBssOff, byteLen := sl.byteSize }
      refine ⟨op :: tail, by simpa [List.reverse_cons, List.append_assoc, op] using hRes, ?_⟩
      simp only [List.map_cons, PackedSlotsMatched, toElfCopyOp]
      exact ⟨by omega, by omega, by omega, by omega, by omega, hSz ▸ resolveLeafBss_spec hl, rfl, rfl, hMatch⟩

private theorem resolveStageSurfacesAux_spec
    {constRodataOff constBlobSize : Nat} {inLayout : List (Nat × Nat)}
    {stages : Array CompiledStage} {stageOutBss : List (Nat × Nat)}
    {curStage outOff outSpan : Nat} {inRefs : Array StageInputRef}
    {surfs : List ValidatedSurface} {inIdx outCount curBss : Nat}
    {accBufs : List BufSpec} {accCopies : List CopyOpSpec}
    {resBufs : List BufSpec} {resCopies : List CopyOpSpec} {endInIdx endOutCount endBss : Nat}
    (h : resolveStageSurfacesAux constRodataOff constBlobSize inLayout stages stageOutBss
      curStage outOff outSpan inRefs surfs inIdx outCount curBss accBufs accCopies =
      .ok (resBufs, resCopies, endInIdx, endOutCount, endBss))
    (hEndIn : endInIdx = inRefs.size) (hEndOut : endOutCount = 1) :
    curBss ≤ endBss ∧
    ∃ tailBufs tailCopies,
      resBufs = accBufs.reverse ++ tailBufs ∧
      resCopies = tailCopies ++ accCopies.reverse ∧
      StageSurfsMatched constRodataOff constBlobSize inLayout stages stageOutBss
        curStage outOff outSpan inRefs surfs inIdx outCount curBss endBss
        (tailBufs.map toElfBufSpec) (tailCopies.map toElfCopyOp) := by
  induction surfs generalizing inIdx outCount curBss accBufs accCopies with
  | nil =>
    simp only [resolveStageSurfacesAux, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨Nat.le_refl _, [], [], by simp, by simp, ⟨hEndIn, hEndOut, rfl⟩⟩
  | cons sf rest ih =>
    unfold resolveStageSurfacesAux at h
    rcases except_ite_ok h with ⟨hSpanOk, h⟩
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hSpanOk
    have hSpanPos : 0 < sf.span.toNat := by omega
    have hSpanMod : sf.span.toNat % 64 = 0 := by omega
    cases hdir : sf.direction with
    | output =>
      simp only [hdir] at h
      rcases except_ite_ok h with ⟨hOut0, h⟩
      rcases except_ite_ok h with ⟨hSpanEq, hRec⟩
      have hOut0' : outCount = 0 := by simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hOut0; exact hOut0
      have hSpanEq' : sf.span.toNat = outSpan := by simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hSpanEq; exact hSpanEq
      rcases ih hRec with ⟨hle, tailBufs, tailCopies, hBufs, hCopies, hMatch⟩
      let b : BufSpec := { inRodata := false, offset := outOff, size := sf.span.toNat }
      refine ⟨hle, b :: tailBufs, tailCopies, by simpa [List.reverse_cons, List.append_assoc, b] using hBufs, hCopies, ?_⟩
      simp only [List.map_cons, StageSurfsMatched, hdir, toElfBufSpec, b]
      exact ⟨hSpanPos, hSpanMod, hOut0', hSpanEq', trivial, by simpa [hOut0'] using hMatch⟩
    | input =>
      simp only [hdir] at h
      cases href : inRefs[inIdx]? with
      | none => simp [href] at h
      | some rf =>
        rcases Array.getElem?_eq_some_iff.mp href with ⟨hInLt, hRfEq⟩
        simp only [href] at h
        cases rf with
        | graphInput gi =>
          cases hl : resolveLeafBss inLayout stages stageOutBss curStage (.graphInput gi) with
          | error e => simp [hl] at h
          | ok p =>
            rcases p with ⟨bssOff, sz⟩
            simp only [hl] at h
            rcases except_ite_ok h with ⟨hSzEq, hRec⟩
            have hSz : sz = sf.span.toNat := by simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hSzEq; exact hSzEq
            rcases ih hRec with ⟨hle, tailBufs, tailCopies, hBufs, hCopies, hMatch⟩
            let b : BufSpec := { inRodata := false, offset := bssOff, size := sf.span.toNat }
            refine ⟨hle, b :: tailBufs, tailCopies, by simpa [List.reverse_cons, List.append_assoc, b] using hBufs, hCopies, ?_⟩
            simp only [List.map_cons, StageSurfsMatched, hdir]
            refine ⟨hSpanPos, hSpanMod, hInLt, ?_⟩
            rw [hRfEq]
            exact ⟨bssOff, hSz ▸ resolveLeafBss_spec hl, rfl, hMatch⟩
        | stageOutput srcStage srcOut =>
          cases hl : resolveLeafBss inLayout stages stageOutBss curStage (.stageOutput srcStage srcOut) with
          | error e => simp [hl] at h
          | ok p =>
            rcases p with ⟨bssOff, sz⟩
            simp only [hl] at h
            rcases except_ite_ok h with ⟨hSzEq, hRec⟩
            have hSz : sz = sf.span.toNat := by simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hSzEq; exact hSzEq
            rcases ih hRec with ⟨hle, tailBufs, tailCopies, hBufs, hCopies, hMatch⟩
            let b : BufSpec := { inRodata := false, offset := bssOff, size := sf.span.toNat }
            refine ⟨hle, b :: tailBufs, tailCopies, by simpa [List.reverse_cons, List.append_assoc, b] using hBufs, hCopies, ?_⟩
            simp only [List.map_cons, StageSurfsMatched, hdir]
            refine ⟨hSpanPos, hSpanMod, hInLt, ?_⟩
            rw [hRfEq]
            exact ⟨bssOff, hSz ▸ resolveLeafBss_spec hl, rfl, hMatch⟩
        | staticConst off bytes =>
          rcases except_ite_ok h with ⟨hStOk, hRec⟩
          simp only [Bool.or_eq_true, bne_iff_ne, decide_eq_true_eq] at hStOk
          rcases ih hRec with ⟨hle, tailBufs, tailCopies, hBufs, hCopies, hMatch⟩
          let b : BufSpec := { inRodata := true, offset := constRodataOff + off, size := sf.span.toNat }
          refine ⟨hle, b :: tailBufs, tailCopies, by simpa [List.reverse_cons, List.append_assoc, b] using hBufs, hCopies, ?_⟩
          simp only [List.map_cons, StageSurfsMatched, hdir]
          refine ⟨hSpanPos, hSpanMod, hInLt, ?_⟩
          rw [hRfEq]
          exact ⟨by omega, by omega, by omega, rfl, hMatch⟩
        | packed physBytes slots =>
          rcases except_ite_ok h with ⟨hPkOk, h⟩
          simp only [Bool.or_eq_true, bne_iff_ne] at hPkOk
          have hPhysEq : physBytes = sf.span.toNat := by omega
          have hNotEmp : slots.isEmpty = false := Bool.eq_false_iff.mpr (fun he => hPkOk (Or.inr he))
          cases hp : resolvePackedSlotsAux inLayout stages stageOutBss curStage (alignUpNat curBss 64) physBytes 0 slots.toList [] with
          | error e => simp [hp] at h
          | ok slotCopies =>
            simp only [hp] at h
            rcases resolvePackedSlotsAux_spec hp with ⟨scTail, hScEq, hScMatch⟩
            simp only [List.reverse_nil, List.nil_append] at hScEq
            rw [← hScEq] at hScMatch
            rcases ih h with ⟨hle, tailBufs, tailCopies, hBufs, hCopies, hMatch⟩
            have hCurLePack : curBss ≤ alignUpNat curBss 64 := alignUp_ge curBss 64
            let b : BufSpec := { inRodata := false, offset := alignUpNat curBss 64, size := sf.span.toNat }
            refine ⟨by omega, b :: tailBufs, tailCopies ++ slotCopies.reverse,
              by simpa [List.reverse_cons, List.append_assoc, b] using hBufs,
              by simpa [List.reverse_append, List.append_assoc] using hCopies, ?_⟩
            simp only [List.map_cons, StageSurfsMatched, hdir]
            refine ⟨hSpanPos, hSpanMod, hInLt, ?_⟩
            rw [hRfEq]
            exact ⟨hPhysEq, hNotEmp, rfl, slotCopies.map toElfCopyOp, tailCopies.map toElfCopyOp,
              by simp [List.map_append, List.map_reverse], hScMatch, hMatch⟩

private theorem planStagesAux_spec
    {constRodataOff constBlobSize : Nat} {inLayout : List (Nat × Nat)}
    {stages : Array CompiledStage} {stageHwx : Array VerifiedHwx}
    (hStSz : stages.size = stageHwx.size)
    (idx curBss : Nat) (stageOutBss : List (Nat × Nat)) (accSteps : List StepSpec)
    {resOutBss : List (Nat × Nat)} {resSteps : List StepSpec} {endBss : Nat}
    (h : planStagesAux constRodataOff constBlobSize inLayout stages stageHwx idx curBss stageOutBss accSteps =
      .ok (resOutBss, resSteps, endBss)) :
    curBss ≤ endBss ∧
    ∃ (tailOut : List (Nat × Nat)) (tailSteps : List StepSpec) (tailEnds : List Nat)
      (hTL1 : tailOut.length = stageHwx.size - idx)
      (hTL2 : tailSteps.length = stageHwx.size - idx)
      (hTL3 : tailEnds.length = stageHwx.size - idx),
      resOutBss = stageOutBss ++ tailOut ∧
      resSteps = accSteps.reverse ++ tailSteps ∧
      ∀ k (hk : k < stageHwx.size - idx),
        let i := idx + k
        have hi : i < stageHwx.size := by omega
        let vh := stageHwx[i]'hi
        let st := stages[i]'(hStSz ▸ hi)
        let step := tailSteps[k]'(hTL2.symm ▸ hk)
        let (outOff, outSpan) := tailOut[k]'(hTL1.symm ▸ hk)
        let endOff := tailEnds[k]'(hTL3.symm ▸ hk)
        let startOff := if _h0 : k = 0 then curBss else tailEnds[k - 1]'(by omega)
        2 ≤ vh.info.surfaces.size ∧ vh.info.surfaces.size ≤ 4 ∧
        0 < vh.hwx.size ∧ vh.hwx.size ≤ maxFileSize ∧
        SectionBytesValid vh.sections.generic ∧
        SectionBytesValid vh.sections.operation ∧
        SectionBytesValid vh.sections.procedure ∧
        SectionBytesValid vh.sections.textProperties ∧
        startOff ≤ outOff ∧ 0 < outSpan ∧ outSpan % 64 = 0 ∧ outOff + outSpan ≤ endOff ∧
        endOff ≤ endBss ∧
        step.slotIdx = i ∧
        StageSurfsMatched constRodataOff constBlobSize inLayout stages resOutBss i outOff outSpan
          st.inputRefs vh.info.surfaces.toList 0 0 (outOff + outSpan) endOff
          (step.bufs.map toElfBufSpec) (step.copies.map toElfCopyOp) := by
  unfold planStagesAux at h
  split at h
  · next hlt =>
    have hstLt : idx < stages.size := hStSz ▸ hlt
    rw [Array.getElem?_eq_getElem hstLt] at h
    dsimp only [] at h
    rcases except_ite_ok h with ⟨hSurfOk, h⟩
    rcases except_ite_ok h with ⟨hHwxOk, h⟩
    rcases except_bind_ok h with ⟨⟨⟩, hGen, h⟩
    rcases except_bind_ok h with ⟨⟨⟩, hOp, h⟩
    rcases except_bind_ok h with ⟨⟨⟩, hProc, h⟩
    rcases except_bind_ok h with ⟨⟨⟩, hTprop, h⟩
    rcases except_bind_ok h with ⟨outSpan, _, h⟩
    rcases except_ite_ok h with ⟨hSpanOk, h⟩
    rcases except_bind_ok h with ⟨⟨bufs, copies, inIdx, outCount, nextBss1⟩, hSurf, h⟩
    rcases except_ite_ok h with ⟨hOutCnt, h⟩
    rcases except_ite_ok h with ⟨hInCnt, hRec⟩
    have hSurfB : 2 ≤ (stageHwx[idx]'hlt).info.surfaces.size ∧ (stageHwx[idx]'hlt).info.surfaces.size ≤ 4 := by
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hSurfOk; omega
    have hHwxB : 0 < (stageHwx[idx]'hlt).hwx.size ∧ (stageHwx[idx]'hlt).hwx.size ≤ maxFileSize := by
      simp only [Bool.or_eq_true, ByteArray.isEmpty, beq_iff_eq, decide_eq_true_eq] at hHwxOk; omega
    have hOutSpanB : 0 < outSpan ∧ outSpan % 64 = 0 := by
      simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hSpanOk; omega
    have hOutCnt1 : outCount = 1 := by simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hOutCnt; exact hOutCnt
    have hInCntEq : inIdx = (stages[idx]'hstLt).inputRefs.size := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hInCnt; exact hInCnt
    rcases resolveStageSurfacesAux_spec hSurf hInCntEq hOutCnt1 with ⟨hNextGe, tBufs, tCps, hBEq, hCEq, hSM⟩
    simp only [List.reverse_nil, List.nil_append, List.append_nil] at hBEq hCEq
    rw [← hBEq, ← hCEq] at hSM
    let outBssOff := alignUpNat curBss 64
    let step : StepSpec := { slotIdx := idx, bufs := bufs, copies := copies }
    have hRec' : planStagesAux constRodataOff constBlobSize inLayout stages stageHwx (idx + 1)
        nextBss1 (stageOutBss ++ [(outBssOff, outSpan)]) (step :: accSteps) =
        .ok (resOutBss, resSteps, endBss) := hRec
    rcases planStagesAux_spec hStSz (idx + 1) nextBss1 (stageOutBss ++ [(outBssOff, outSpan)]) (step :: accSteps)
      hRec' with ⟨hEndGe, tailOut, tailSteps, tailEnds, hTL1, hTL2, hTL3, hResOut, hResSteps, hTail⟩
    have hCurLeOut : curBss ≤ outBssOff := alignUp_ge curBss 64
    refine ⟨by omega, (outBssOff, outSpan) :: tailOut, step :: tailSteps, nextBss1 :: tailEnds,
      by simp [hTL1]; omega, by simp [hTL2]; omega, by simp [hTL3]; omega,
      by simpa [List.append_assoc] using hResOut,
      by simpa [List.reverse_cons, List.append_assoc, step] using hResSteps, fun k hk => ?_⟩
    cases k with
    | zero =>
      simp only [Nat.add_zero, List.getElem_cons_zero, ↓reduceDIte]
      have hResOut' : resOutBss = stageOutBss ++ ((outBssOff, outSpan) :: tailOut) := by
        simpa [List.append_assoc] using hResOut
      refine ⟨hSurfB.1, hSurfB.2, hHwxB.1, hHwxB.2,
        checkSectionValid_elim hGen, checkSectionValid_elim hOp,
        checkSectionValid_elim hProc, checkSectionValid_elim hTprop,
        hCurLeOut, hOutSpanB.1, hOutSpanB.2, hNextGe, hEndGe, rfl, ?_⟩
      rw [hResOut']
      exact hSM.mono_stageOutBss
    | succ k' =>
      have hk' : k' < stageHwx.size - (idx + 1) := by omega
      have hsub := hTail k' hk'
      cases k' with
      | zero =>
        simpa only [List.getElem_cons_succ, List.getElem_cons_zero, Nat.add_assoc,
          Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel] using hsub
      | succ k'' =>
        have hidx : idx + 1 + (k'' + 1) = idx + (k'' + 1 + 1) := by omega
        simp only [List.getElem_cons_succ, Nat.succ_ne_zero, ↓reduceDIte, Nat.add_sub_cancel]
        simp only [hidx] at hsub
        exact hsub
  · next hnotlt =>
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    have h0 : stageHwx.size - idx = 0 := by omega
    exact ⟨Nat.le_refl _, [], [], [], by simp [h0], by simp [h0], by simp [h0], by simp, by simp,
      fun k hk => by omega⟩
termination_by stageHwx.size - idx

private theorem resolveGraphOutputBss_spec {stages : Array CompiledStage}
    {stageOutBss : List (Nat × Nat)} {o : ChainOutputRef} {srcBssOff sz : Nat}
    (h : resolveGraphOutputBss stages stageOutBss o = .ok (srcBssOff, sz)) :
    ∃ (hsLt : o.stageIdx < stages.size) (hbLt : o.stageIdx < stageOutBss.length)
      (hoLt : o.outputIdx < (stages[o.stageIdx]'hsLt).outputs.size),
      let sp := stageOutBss[o.stageIdx]'hbLt
      let relOff := stagePackedOutOffset (stages[o.stageIdx]'hsLt).outputs o.outputIdx
      let outSz := alignedSurfaceBytes4D ((stages[o.stageIdx]'hsLt).outputs[o.outputIdx]'hoLt).shape
      relOff % 64 = 0 ∧ 0 < outSz ∧ outSz % 64 = 0 ∧ relOff + outSz ≤ sp.2 ∧
      srcBssOff = sp.1 + relOff ∧ sz = outSz := by
  unfold resolveGraphOutputBss at h
  cases hs : stages[o.stageIdx]? with
  | none => simp [hs] at h
  | some st =>
    cases hb : stageOutBss[o.stageIdx]? with
    | none => simp [hs, hb] at h
    | some sp =>
      rcases sp with ⟨outBaseOff, outSpan⟩
      simp only [hs, hb] at h
      cases ho : st.outputs[o.outputIdx]? with
      | none => simp [ho] at h
      | some outInfo =>
        simp only [ho] at h
        rcases except_ite_ok h with ⟨hOk, hRes⟩
        simp only [Except.ok.injEq, Prod.mk.injEq] at hRes
        rcases hRes with ⟨rfl, rfl⟩
        rcases Array.getElem?_eq_some_iff.mp hs with ⟨hsLt, hStEq⟩
        rcases List.getElem?_eq_some_iff.mp hb with ⟨hbLt, hSpEq⟩
        rcases Array.getElem?_eq_some_iff.mp ho with ⟨hoLt, hOEq⟩
        simp only [Bool.or_eq_true, bne_iff_ne, beq_iff_eq, decide_eq_true_eq] at hOk
        have hoLt' : o.outputIdx < (stages[o.stageIdx]'hsLt).outputs.size := by rw [hStEq]; exact hoLt
        have hRelEq : stagePackedOutOffset (stages[o.stageIdx]'hsLt).outputs o.outputIdx =
            stagePackedOutOffset st.outputs o.outputIdx := by rw [hStEq]
        have hOutEq : (stages[o.stageIdx]'hsLt).outputs[o.outputIdx]'hoLt' = outInfo := by
          subst hStEq; exact hOEq
        refine ⟨hsLt, hbLt, hoLt', ?_⟩
        dsimp only []
        rw [hSpEq, hRelEq, hOutEq]
        exact ⟨by omega, by omega, by omega, by omega, rfl, rfl⟩

private theorem planGraphOutputsAux_spec {stages : Array CompiledStage}
    {stageOutBss : List (Nat × Nat)} {outs : List ChainOutputRef}
    {dstBase : Nat} {accCopies : List CopyOpSpec} {accBytes : Nat}
    {resCopies : List CopyOpSpec} {totBytes : Nat}
    (h : planGraphOutputsAux stages stageOutBss outs dstBase accCopies accBytes = .ok (resCopies, totBytes)) :
    ∃ tailCopies,
      resCopies = accCopies.reverse ++ tailCopies ∧
      GatherOutputsMatched stages stageOutBss dstBase accBytes outs (tailCopies.map toElfCopyOp) totBytes := by
  induction outs generalizing accCopies accBytes with
  | nil =>
    simp only [planGraphOutputsAux, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact ⟨[], by simp, rfl⟩
  | cons o rest ih =>
    unfold planGraphOutputsAux at h
    cases hres : resolveGraphOutputBss stages stageOutBss o with
    | error e => simp [hres] at h
    | ok pair =>
      rcases pair with ⟨srcBssOff, sz⟩
      simp only [hres] at h
      rcases resolveGraphOutputBss_spec hres with ⟨hsLt, hbLt, hoLt, hRel, hSzPos, hSz64, hFit, hSrc, hSzEq⟩
      let cp : CopyOpSpec := {
        dstBssOff := dstBase + accBytes
        srcBssOff := srcBssOff
        byteLen := sz
      }
      rcases ih h with ⟨tailCopies, hRes, hMatch⟩
      refine ⟨cp :: tailCopies, by simpa [List.reverse_cons, List.append_assoc, cp] using hRes, ?_⟩
      simp only [List.map_cons, GatherOutputsMatched]
      refine ⟨hsLt, hbLt, hoLt, hRel, hSzPos, hSz64, hFit, ?_, ?_⟩
      · simp [toElfCopyOp, cp, hSrc, hSzEq]
      · simpa [hSzEq] using hMatch

theorem stageSurfs_curBss_le_end {constOff constSz : Nat} {inLayout : List (Nat × Nat)}
    {stages : Array CompiledStage} {stageOutBss : List (Nat × Nat)} {i outOff outSpan : Nat}
    {inRefs : Array StageInputRef} {sfs : List ValidatedSurface} {ii oc cb eb : Nat}
    {bfs : List ElfBufSpec} {cps : List ElfCopyOp}
    (hm : StageSurfsMatched constOff constSz inLayout stages stageOutBss i outOff outSpan
      inRefs sfs ii oc cb eb bfs cps) : cb ≤ eb := by
  induction sfs generalizing ii oc cb bfs cps with
  | nil =>
    cases bfs with
    | cons _ _ => exact False.elim hm
    | nil =>
      cases cps with
      | cons _ _ => exact False.elim hm
      | nil => exact Nat.le_of_eq hm.2.2
  | cons s1 r1 ih1 =>
    cases bfs with
    | nil => exact False.elim hm
    | cons _ br1 =>
      rcases hm with ⟨_, _, hd1⟩
      cases hs1 : s1.direction with
      | output => rw [hs1] at hd1; exact ih1 hd1.2.2.2
      | input =>
        rw [hs1] at hd1; rcases hd1 with ⟨hi1, hr1⟩
        cases hg1 : inRefs[ii]'hi1 with
        | graphInput _ => rw [hg1] at hr1; exact ih1 hr1.choose_spec.2.2
        | stageOutput _ _ => rw [hg1] at hr1; exact ih1 hr1.choose_spec.2.2
        | staticConst _ _ => rw [hg1] at hr1; exact ih1 hr1.2.2.2.2
        | packed _ _ =>
          rw [hg1] at hr1; rcases hr1 with ⟨_, _, _, _, _, _, _, hr1'⟩
          have := ih1 hr1'; have := alignUp_ge cb 64; omega

theorem stageSurfs_bufs_length {constOff constSz : Nat} {inLayout : List (Nat × Nat)}
    {stages : Array CompiledStage} {stageOutBss : List (Nat × Nat)} {i outOff outSpan : Nat}
    {inRefs : Array StageInputRef} {sfs : List ValidatedSurface} {ii oc cb eb : Nat}
    {bfs : List ElfBufSpec} {cps : List ElfCopyOp}
    (hm : StageSurfsMatched constOff constSz inLayout stages stageOutBss i outOff outSpan
      inRefs sfs ii oc cb eb bfs cps) : bfs.length = sfs.length := by
  induction sfs generalizing ii oc cb bfs cps with
  | nil =>
    cases bfs with
    | cons _ _ => exact False.elim hm
    | nil =>
      cases cps with
      | cons _ _ => exact False.elim hm
      | nil => rfl
  | cons s1 r1 ih1 =>
    cases bfs with
    | nil => exact False.elim hm
    | cons _ br1 =>
      rcases hm with ⟨_, _, hd1⟩
      cases hs1 : s1.direction with
      | output => rw [hs1] at hd1; simp [ih1 hd1.2.2.2]
      | input =>
        rw [hs1] at hd1; rcases hd1 with ⟨hi1, hr1⟩
        cases hg1 : inRefs[ii]'hi1 with
        | graphInput _ => rw [hg1] at hr1; simp [ih1 hr1.choose_spec.2.2]
        | stageOutput _ _ => rw [hg1] at hr1; simp [ih1 hr1.choose_spec.2.2]
        | staticConst _ _ => rw [hg1] at hr1; simp [ih1 hr1.2.2.2.2]
        | packed _ _ =>
          rw [hg1] at hr1; rcases hr1 with ⟨_, _, _, _, _, _, _, hr1'⟩; simp [ih1 hr1']

theorem gatherOutputs_acc_le {stages : Array CompiledStage} {stageOutBss : List (Nat × Nat)}
    {dstBase acc tot : Nat} {outs : List ChainOutputRef} {cps : List ElfCopyOp}
    (hm : GatherOutputsMatched stages stageOutBss dstBase acc outs cps tot) : acc ≤ tot := by
  induction outs generalizing acc cps with
  | nil =>
    cases cps with
    | cons _ _ => exact False.elim hm
    | nil => exact Nat.le_of_eq hm
  | cons _ r' ih =>
    cases cps with
    | nil => exact False.elim hm
    | cons _ rc' =>
      rcases hm with ⟨_, _, _, _, _, _, _, _, hrr⟩
      have := ih hrr; omega

end Vane.Proofs.Elf.Plan
