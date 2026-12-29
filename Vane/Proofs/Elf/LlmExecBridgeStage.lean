module
public import Vane.Proofs.Elf.LlmExecBridgeStage.Packed

import Vane.Proofs.Elf.LlmInv
import all Vane.Proofs.Elf.Layout
import all Vane.Proofs.Elf.Padding
import all Vane.Elf.LlmBundle
import all Vane.Hwx
import Vane.Proofs.Elf.ServerExecBridge
import Vane.Proofs.Elf.StepRules


public section

/-! Sub-module of `Vane.Proofs.Elf.LlmExecBridge` (`LlmExecBridgeStage`). -/

namespace Vane.Proofs.Elf.LlmExecBridge

open AsmCore
open AsmCore.Process
open Arm64
open Vane.Pe
open Vane.Sections
open Vane.Hwx
open Vane.Ane
open Vane.Verify
open Vane.VerifiedHwx
open Vane.Backend.Partition
open Vane.VerifyChain
open Vane.UnifiedChain
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp
open Vane.Spec.Drivers.AneH17
open Vane.Spec.VaneMachine
open Vane.Elf
open Vane.Proofs
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Padding
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerExecBridge
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmLeafLoops
open Vane.Proofs.Elf.LlmHostPack
open Vane.Proofs.Elf.LlmInv

private theorem bytesToByteArray_baBytes (ba : ByteArray) :
    bytesToByteArray (baBytes ba) = ba := by
  apply ByteArray.ext
  apply Array.ext
  · change (bytesToByteArray (baBytes ba)).size = ba.size
    rw [bytesToByteArray_size, baBytes_length]
  · intro i hi1 hi2
    have hlt : i < ba.size := hi2
    change (bytesToByteArray (baBytes ba))[i]'(by rw [bytesToByteArray_size, baBytes_length]; exact hlt) = ba[i]'hlt
    have hdata : (bytesToByteArray (baBytes ba))[i]'(by rw [bytesToByteArray_size, baBytes_length]; exact hlt) =
        ((baBytes ba).map (fun b : BitVec 8 => b.toNat.toUInt8)).toArray[i]'(by simp [baBytes_length, hlt]) := rfl
    rw [hdata, List.getElem_toArray, List.getElem_map]
    simp only [baBytes, List.getElem_map, Array.getElem_toList, BitVec.toNat_ofNat]
    have hlt256 : (ba.data[i]'hlt).toNat < 256 := UInt8.toNat_lt _
    rw [Nat.mod_eq_of_lt (show _ < 2 ^ 8 by omega)]
    exact UInt8.ofNat_toNat

set_option maxHeartbeats 600000 in
private theorem llmResolveStageInputs_go_spec {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L}
    {rawOnnx : ByteArray} {expIn expOut : Array (Nat × Nat × Nat)}
    {graphInLocs : Array (Nat × Nat × Nat)} {dstOffs : List (Nat × Nat)}
    {xOutBssOff startIdx count : Nat} {rd : LlmChunkRodataInfo}
    {B : LlmChunkBound P.L P.progsLen P.progVh rawOnnx expIn expOut graphInLocs dstOffs xOutBssOff startIdx count rd}
    {wBase : BitVec 64} {kvSlotOff s : Nat} (hs : s < B.plan.stages.size)
    {frame : Array (Surface UInt16)} {prevStageOuts : Array (Array (Surface UInt16))}
    {m0 m1 : Arm64.Memory}
    (hMem1 : LlmMemOk P.L ctx m1)
    (hWt1 : WeightsMappedOk P.L m1 wBase srv.bundleBytes.size)
    (hInLocs : LlmGraphInLocsValid P.L kvSlotOff graphInLocs)
    (hInv0 : LlmStageMemInv P B wBase kvSlotOff frame prevStageOuts s m0)
    (hPresLeaf : ∀ leaf bk off sz,
      LlmLeafResolved graphInLocs B.plan.stages B.stageOutLocs P.L.bundle.bss.stageScratchOff s leaf bk off sz →
      m1.readBytes (llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) bk off) sz =
        m0.readBytes (llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) bk off) sz)
    (hApplied : LlmCopiesApplied P.L wBase (llmBssAddr P.L kvSlotOff) m0 m1 (B.execPlan.steps[s]'(B.hStepsLen.symm ▸ hs)).copies) :
    let st := B.compiled.vc.part.stages[s]'(B.compiled.hStagesEq.symm ▸ hs)
    let outLoc := B.stageOutLocs.getD s (0, 0)
    let packLocs := B.stagePackLocs.getD s #[]
    ∀ (surfs : List ValidatedSurface) (inIdx outCount : Nat)
      (bufs : List LlmBufDesc) (copies : List LlmCopyOp)
      (acc stageInSurfs : Array (Surface UInt16)),
      (∀ cp ∈ copies, cp ∈ (B.execPlan.steps[s]'(B.hStepsLen.symm ▸ hs)).copies) →
      LlmStageSurfacesMatched B.constRelOff B.plan.constantsBlob.size graphInLocs B.plan.stages
        B.stageOutLocs packLocs P.L.bundle.bss.stageScratchOff s (P.L.bundle.bss.stageScratchOff + outLoc.1) outLoc.2
        st.inputRefs (surfs.map fun sf => (sf.direction == .output, sf.span.toNat)) inIdx outCount bufs copies →
      acc.size = inIdx →
      resolveStageInputs.go B.compiled.vc.part.constantsBlob frame prevStageOuts st.inputRefs inIdx acc = .ok stageInSurfs →
      checkExecBuffers m1 (surfs.zip (bufs.map (llmBufDescToH16Buffer P.L wBase (llmBssAddr P.L kvSlotOff)))) = .ok ∧
      ∃ (inList : List (Surface UInt16)) (_ : inIdx + inList.length = stageInSurfs.size),
        readExecInputSurfaces m1 (surfs.zip (bufs.map (llmBufDescToH16Buffer P.L wBase (llmBssAddr P.L kvSlotOff)))) = .ok inList ∧
        ∀ k (hk : k < inList.length),
          SurfaceRefines (stageInSurfs[inIdx + k]'(by omega)) (inList[k]'hk) := by
  intro st outLoc packLocs surfs
  have hTotLe := llmBss_total_le_seg1MemSz P.L
  have hScrLe := B.hScratchLe
  have hScrKv := llmBss_stageScratch_le_kvBase P.L.bssBounds
  have hKvTot : P.L.bundle.bss.kvBaseOff ≤ P.L.bundle.bss.totalBssUsed := by
    rw [P.L.bssBounds.totalBssUsed_eq]; omega
  have hOutLocEq : outLoc = B.stageOutLocs[s]'(B.hScratchBounds.outSz.symm ▸ hs) := by
    simp only [outLoc, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (B.hScratchBounds.outSz.symm ▸ hs), Option.getD_some]
  have hOutBnd := B.hScratchBounds.outMatch s hs
  have hResolveMono : ∀ (j : Nat) (a res : Array (Surface UInt16)),
      resolveStageInputs.go B.compiled.vc.part.constantsBlob frame prevStageOuts st.inputRefs j a = .ok res →
      ∀ p (hp : p < a.size), ∃ hp' : p < res.size, res[p]'hp' = a[p]'hp := by
    intro j a res hgo p hp
    induction hrm : st.inputRefs.size - j generalizing j a with
    | zero =>
      rw [resolveStageInputs.go.eq_def] at hgo
      simp only [show ¬ j < st.inputRefs.size by omega, ↓reduceDIte, Except.ok.injEq] at hgo
      subst hgo; exact ⟨hp, rfl⟩
    | succ r ihr =>
      rw [resolveStageInputs.go.eq_def] at hgo
      have hjlt : j < st.inputRefs.size := by omega
      simp only [hjlt, ↓reduceDIte] at hgo
      cases hRef : st.inputRefs[j]'hjlt with
      | graphInput gi' =>
        rw [hRef] at hgo; cases hq : frame[gi']? with
        | none => simp [hq] at hgo
        | some sf' => simp only [hq] at hgo; rcases ihr (j + 1) (a.push sf') hgo (by simp; omega) (by omega) with ⟨hp', heq⟩; exact ⟨hp', heq.trans (Array.getElem_push_lt hp)⟩
      | stageOutput ss' so' =>
        rw [hRef] at hgo; cases hq : prevStageOuts[ss']?.bind (·[so']?) with
        | none => simp [hq] at hgo
        | some sf' => simp only [hq] at hgo; rcases ihr (j + 1) (a.push sf') hgo (by simp; omega) (by omega) with ⟨hp', heq⟩; exact ⟨hp', heq.trans (Array.getElem_push_lt hp)⟩
      | staticConst o' b' =>
        rw [hRef] at hgo
        by_cases hfit : o' + b' ≤ B.compiled.vc.part.constantsBlob.size
        · simp only [hfit, ↓reduceIte] at hgo; rcases ihr (j + 1) _ hgo (by simp; omega) (by omega) with ⟨hp', heq⟩; exact ⟨hp', heq.trans (Array.getElem_push_lt hp)⟩
        · simp [hfit] at hgo
      | packed pb' sl' =>
        rw [hRef] at hgo; cases hq : resolvePackedInputSlots frame prevStageOuts pb' sl' with
        | error _ => simp [hq] at hgo
        | ok sf' => simp only [hq] at hgo; rcases ihr (j + 1) (a.push sf') hgo (by simp; omega) (by omega) with ⟨hp', heq⟩; exact ⟨hp', heq.trans (Array.getElem_push_lt hp)⟩
  induction surfs with
  | nil =>
    intro inIdx outCount bufs copies acc stageInSurfs _ hMatch hAccSz hGo
    rcases hMatch with ⟨hInEq, _, rfl, rfl⟩
    rw [resolveStageInputs.go.eq_def] at hGo
    simp only [show ¬ inIdx < st.inputRefs.size by omega, ↓reduceDIte, Except.ok.injEq] at hGo
    subst hGo; exact ⟨rfl, [], by simp [hAccSz], rfl, fun _ hk => by simp at hk⟩
  | cons sf rest ih =>
    intro inIdx outCount bufs copies acc stageInSurfs hSubCp hMatch hAccSz hGo
    simp only [List.map_cons] at hMatch
    rcases hMatch with ⟨hSpanPos, hSpan64, hDir⟩
    have hBufSzToNat : (BitVec.ofNat 64 sf.span.toNat).toNat = sf.span.toNat := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt64.toNat_lt_size sf.span)]
    cases hsd : sf.direction with
    | output =>
      simp only [hsd] at hDir
      rcases hDir with ⟨_, hSpanEq, restBufs, rfl, hRec⟩
      rcases ih inIdx 1 restBufs copies acc stageInSurfs hSubCp hRec hAccSz hGo with
        ⟨hChkR, inList, hLenR, hRdR, hRefR⟩
      have hFitOut : P.L.bundle.bss.stageScratchOff + outLoc.1 + sf.span.toNat ≤ P.L.seg1MemSz := by
        rw [hOutLocEq] at hSpanEq ⊢; omega
      have hRange : userRangeOk (llmBssAddr P.L (P.L.bundle.bss.stageScratchOff + outLoc.1)) sf.span.toNat = true :=
        llmBss_userRangeOk P.L hFitOut
      have hWr : m1.canWrite (llmBssAddr P.L (P.L.bundle.bss.stageScratchOff + outLoc.1)) sf.span.toNat = true :=
        hMem1.canWrite_bss hFitOut
      refine ⟨?_, inList, hLenR, ?_, hRefR⟩
      · simp only [List.map_cons, List.zip_cons_cons, checkExecBuffers, llmBufDescToH16Buffer, llmBaseAddr_bss,
          hBufSzToNat, bne_self_eq_false, hRange, Bool.not_true, hsd, hWr, hChkR, Bool.false_eq_true, ↓reduceIte]
      · simp only [List.map_cons, List.zip_cons_cons, readExecInputSurfaces, hsd, hRdR]
    | input =>
      simp only [hsd, show (SurfaceDirection.input == SurfaceDirection.output) = false from rfl,
        Bool.false_eq_true, ↓reduceIte] at hDir
      rcases hDir with ⟨hInLt, hRef⟩
      rw [resolveStageInputs.go.eq_def] at hGo; simp only [hInLt, ↓reduceDIte] at hGo
      cases hInRef : st.inputRefs[inIdx]'hInLt with
      | graphInput gi =>
        rw [hInRef] at hRef hGo; rcases hRef with ⟨bk, off, restBufs, hLeaf, rfl, hRec⟩
        have hLb := llmLeaf_bounds_and_disj_pack hs hInLocs hLeaf
        have hAddrEq : llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) bk off = llmBssAddr P.L (llmLeafBssOff kvSlotOff bk off) := by
          rcases hLb.1 with rfl | rfl
          · simp [llmBaseAddr_bss, llmLeafBssOff]
          · rw [llmBaseAddr_kv]; simp [llmLeafBssOff, LLM_BASE_KVSLOT, LLM_BASE_BSS]
        rcases hLeaf with ⟨hgi, hLocEq⟩
        have hgi' : gi < B.compiled.vc.part.inputs.size := hInv0.inLocsSz ▸ hgi
        have hgiF : gi < frame.size := hInv0.frameSz.symm ▸ hgi'
        simp only [Array.getElem?_eq_getElem hgiF] at hGo
        rcases ih (inIdx + 1) outCount restBufs copies (acc.push (frame[gi]'hgiF)) stageInSurfs
            hSubCp hRec (by simp [hAccSz]) hGo with ⟨hChkR, inList, hLenR, hRdR, hRefR⟩
        have hStageAt : stageInSurfs[inIdx]'(by omega) = frame[gi]'hgiF := by
          rcases hResolveMono (inIdx + 1) (acc.push (frame[gi]'hgiF)) stageInSurfs hGo inIdx (by simp [hAccSz]) with ⟨_, heq⟩
          simp only [Array.getElem_push, hAccSz, Nat.lt_irrefl, ↓reduceDIte] at heq; exact heq
        have hReadIn : m1.readBytes (llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) bk off) sf.span.toNat =
            surfaceToBytes (frame[gi]'hgiF) := by
          rw [hPresLeaf (.graphInput gi) bk off sf.span.toNat ⟨hgi, hLocEq⟩]
          exact llmLeaf_readBytes_eq (leaf := .graphInput gi) hInv0 (Nat.le_of_lt hs) ⟨hgi, hLocEq⟩
            (by simp [resolveStageInputLeaf, Array.getElem?_eq_getElem hgiF])
        have hSurfOk : surfaceOfBytes (α := UInt16)
            (bytesToByteArray (m1.readBytes (llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) bk off) sf.span.toNat)) =
            .ok (roundTripSurface (frame[gi]'hgiF)) := by rw [hReadIn]; exact bytesToSurface_surfaceToBytes _
        have hRange : userRangeOk (llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) bk off) sf.span.toNat = true := by
          rw [hAddrEq]; exact llmBss_userRangeOk P.L hLb.2.1
        have hRd : m1.canRead (llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) bk off) sf.span.toNat = true := by
          rw [hAddrEq]; exact hMem1.canRead_bss hLb.2.1
        refine ⟨?_, roundTripSurface (frame[gi]'hgiF) :: inList, by simp; omega, ?_, fun k hk => ?_⟩
        · simp only [List.map_cons, List.zip_cons_cons, checkExecBuffers, llmBufDescToH16Buffer,
            hBufSzToNat, bne_self_eq_false, hRange, Bool.not_true, hsd, hRd, hChkR, Bool.false_eq_true, ↓reduceIte]
        · simp only [List.map_cons, List.zip_cons_cons, readExecInputSurfaces, llmBufDescToH16Buffer,
            hBufSzToNat, hsd, hSurfOk, hRdR, Except.map]
        · cases k with
          | zero => simp only [Nat.add_zero, List.getElem_cons_zero, hStageAt]; exact surfaceRefines_roundTripSurface _
          | succ k' => simpa [show inIdx + (k' + 1) = inIdx + 1 + k' by omega] using hRefR k' (by simpa using hk)
      | stageOutput srcStage srcOut =>
        rw [hInRef] at hRef hGo; rcases hRef with ⟨bk, off, restBufs, hLeaf, rfl, hRec⟩
        have hLb := llmLeaf_bounds_and_disj_pack hs hInLocs hLeaf
        have hAddrEq : llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) bk off = llmBssAddr P.L (llmLeafBssOff kvSlotOff bk off) := by
          rcases hLb.1 with rfl | rfl
          · simp [llmBaseAddr_bss, llmLeafBssOff]
          · rw [llmBaseAddr_kv]; simp [llmLeafBssOff, LLM_BASE_KVSLOT, LLM_BASE_BSS]
        cases hLookup : prevStageOuts[srcStage]?.bind (·[srcOut]?) with
        | none => simp [hLookup] at hGo
        | some srcSurf =>
          simp only [hLookup] at hGo
          rcases ih (inIdx + 1) outCount restBufs copies (acc.push srcSurf) stageInSurfs
              hSubCp hRec (by simp [hAccSz]) hGo with ⟨hChkR, inList, hLenR, hRdR, hRefR⟩
          have hStageAt : stageInSurfs[inIdx]'(by omega) = srcSurf := by
            rcases hResolveMono (inIdx + 1) (acc.push srcSurf) stageInSurfs hGo inIdx (by simp [hAccSz]) with ⟨_, heq⟩
            simp only [Array.getElem_push, hAccSz, Nat.lt_irrefl, ↓reduceDIte] at heq; exact heq
          have hReadIn : m1.readBytes (llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) bk off) sf.span.toNat =
              surfaceToBytes srcSurf := by
            rw [hPresLeaf (.stageOutput srcStage srcOut) bk off sf.span.toNat hLeaf]
            exact llmLeaf_readBytes_eq hInv0 (Nat.le_of_lt hs) hLeaf (by simp [resolveStageInputLeaf, hLookup])
          have hSurfOk : surfaceOfBytes (α := UInt16)
              (bytesToByteArray (m1.readBytes (llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) bk off) sf.span.toNat)) =
              .ok (roundTripSurface srcSurf) := by rw [hReadIn]; exact bytesToSurface_surfaceToBytes _
          have hRange : userRangeOk (llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) bk off) sf.span.toNat = true := by
            rw [hAddrEq]; exact llmBss_userRangeOk P.L hLb.2.1
          have hRd : m1.canRead (llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) bk off) sf.span.toNat = true := by
            rw [hAddrEq]; exact hMem1.canRead_bss hLb.2.1
          refine ⟨?_, roundTripSurface srcSurf :: inList, by simp; omega, ?_, fun k hk => ?_⟩
          · simp only [List.map_cons, List.zip_cons_cons, checkExecBuffers, llmBufDescToH16Buffer,
              hBufSzToNat, bne_self_eq_false, hRange, Bool.not_true, hsd, hRd, hChkR, Bool.false_eq_true, ↓reduceIte]
          · simp only [List.map_cons, List.zip_cons_cons, readExecInputSurfaces, llmBufDescToH16Buffer,
              hBufSzToNat, hsd, hSurfOk, hRdR, Except.map]
          · cases k with
            | zero => simp only [Nat.add_zero, List.getElem_cons_zero, hStageAt]; exact surfaceRefines_roundTripSurface _
            | succ k' => simpa [show inIdx + (k' + 1) = inIdx + 1 + k' by omega] using hRefR k' (by simpa using hk)
      | staticConst off bytes =>
        rw [hInRef] at hRef hGo; rcases hRef with ⟨_, hBytesEq, hFitConst, restBufs, rfl, hRec⟩
        have hConstSzEq : B.plan.constantsBlob.size = B.compiled.vc.part.constantsBlob.size :=
          congrArg ByteArray.size B.compiled.hConstEq
        have hFitVc : off + bytes ≤ B.compiled.vc.part.constantsBlob.size := hConstSzEq ▸ hFitConst
        simp only [hFitVc, ↓reduceIte] at hGo
        let constSurf := decodeBytesToSurface (B.compiled.vc.part.constantsBlob.extract off (off + bytes))
        rcases ih (inIdx + 1) outCount restBufs copies (acc.push constSurf) stageInSurfs
            hSubCp hRec (by simp [hAccSz]) hGo with ⟨hChkR, inList, hLenR, hRdR, hRefR⟩
        have hStageAt : stageInSurfs[inIdx]'(by omega) = constSurf := by
          rcases hResolveMono (inIdx + 1) (acc.push constSurf) stageInSurfs hGo inIdx (by simp [hAccSz]) with ⟨_, heq⟩
          simp only [Array.getElem_push, hAccSz, Nat.lt_irrefl, ↓reduceDIte] at heq; exact heq
        have hConstAt : BytesAt (baBytes srv.bundleBytes) B.constRelOff (baBytes B.compiled.vc.part.constantsBlob) := by
          rw [← B.compiled.hConstEq]; exact B.hConstAt (by omega)
        have hSliceAt : BytesAt (baBytes srv.bundleBytes) (B.constRelOff + off)
            (baBytes (B.compiled.vc.part.constantsBlob.extract off (off + bytes))) := by
          refine ⟨by have h1 := hConstAt.1; rw [baBytes_length, ByteArray.size_extract]; rw [baBytes_length] at h1; omega, fun k hk => ?_⟩
          have hkLen : k < bytes := by rw [baBytes_length, ByteArray.size_extract] at hk; omega
          have h1 := hConstAt.2 (off + k) (by rw [baBytes_length]; omega)
          have hIdx : (baBytes srv.bundleBytes)[B.constRelOff + off + k]'(by
              have hlen := hConstAt.1; rw [baBytes_length] at hlen; omega) =
              (baBytes srv.bundleBytes)[B.constRelOff + (off + k)]'(by
              have hlen := hConstAt.1; rw [baBytes_length] at hlen; omega) := by
            congr 1; omega
          rw [hIdx, h1]
          simp only [baBytes, List.getElem_map, Array.getElem_toList]
          congr 1; congr 1
          change (B.compiled.vc.part.constantsBlob)[off + k]'(by omega) =
            (B.compiled.vc.part.constantsBlob.extract off (off + bytes))[k]'(by rw [ByteArray.size_extract]; omega)
          rw [ByteArray.getElem_extract]
        have hWtSlice := hWt1.bytesAt_mem hSliceAt
        have hSliceLen : (baBytes (B.compiled.vc.part.constantsBlob.extract off (off + bytes))).length = bytes := by
          rw [baBytes_length, ByteArray.size_extract]; omega
        rw [hSliceLen] at hWtSlice
        have hWtFit : B.constRelOff + off + bytes ≤ srv.bundleBytes.size := by
          have h1 := hSliceAt.1; rw [baBytes_length, baBytes_length, ByteArray.size_extract] at h1; omega
        have hRange : userRangeOk (wBase + BitVec.ofNat 64 (B.constRelOff + off)) sf.span.toNat = true := by
          rw [← hBytesEq]; exact llmWeights_userRangeOk hWt1 hWtFit
        have hRd : m1.canRead (wBase + BitVec.ofNat 64 (B.constRelOff + off)) sf.span.toNat = true := by
          rw [← hBytesEq]; exact hWtSlice.2
        have hSurfOk : surfaceOfBytes (α := UInt16)
            (bytesToByteArray (m1.readBytes (wBase + BitVec.ofNat 64 (B.constRelOff + off)) sf.span.toNat)) = .ok constSurf := by
          rw [← hBytesEq, hWtSlice.1, bytesToByteArray_baBytes]
          exact surfaceOfBytes_eq_decodeBytesToSurface (by rw [ByteArray.size_extract]; omega)
        refine ⟨?_, constSurf :: inList, by simp; omega, ?_, fun k hk => ?_⟩
        · simp only [List.map_cons, List.zip_cons_cons, checkExecBuffers, llmBufDescToH16Buffer, llmBaseAddr_weights,
            hBufSzToNat, bne_self_eq_false, hRange, Bool.not_true, hsd, hRd, hChkR, Bool.false_eq_true, ↓reduceIte]
        · simp only [List.map_cons, List.zip_cons_cons, readExecInputSurfaces, llmBufDescToH16Buffer, llmBaseAddr_weights,
            hBufSzToNat, hsd, hSurfOk, hRdR, Except.map]
        · cases k with
          | zero => simp only [Nat.add_zero, List.getElem_cons_zero, hStageAt]; exact surfaceRefines_refl _
          | succ k' => simpa [show inIdx + (k' + 1) = inIdx + 1 + k' by omega] using hRefR k' (by simpa using hk)
      | packed physBytes slots =>
        rw [hInRef] at hRef hGo; rcases hRef with ⟨hPhysEq, _, sc, rb, rc, hPk, rfl, rfl, hRec⟩
        cases hPkRes : resolvePackedInputSlots frame prevStageOuts physBytes slots with
        | error e => simp [hPkRes] at hGo
        | ok pkSurf =>
          simp only [hPkRes] at hGo
          let packBssOff := P.L.bundle.bss.stageScratchOff + packLocs.getD inIdx 0
          rcases ih (inIdx + 1) outCount rb rc (acc.push pkSurf) stageInSurfs
              (fun c hc => hSubCp c (List.mem_append_right _ hc)) hRec (by simp [hAccSz]) hGo with
            ⟨hChkR, inList, hLenR, hRdR, hRefR⟩
          have hStageAt : stageInSurfs[inIdx]'(by omega) = pkSurf := by
            rcases hResolveMono (inIdx + 1) (acc.push pkSurf) stageInSurfs hGo inIdx (by simp [hAccSz]) with ⟨_, heq⟩
            simp only [Array.getElem_push, hAccSz, Nat.lt_irrefl, ↓reduceDIte] at heq; exact heq
          let rawPk := decodeBytesToSurface (bytesToByteArray (m1.readBytes (llmBssAddr P.L packBssOff) physBytes))
          have hPkRef : SurfaceRefines pkSurf rawPk :=
            llmPackedSlots_refines (by omega) (by omega) (Nat.le_of_lt hs) hInLocs hInv0 hPk
              (fun c hc => hApplied c (hSubCp c (List.mem_append_left _ hc))) hPkRes
          have hSurfOk : surfaceOfBytes (α := UInt16)
              (bytesToByteArray (m1.readBytes (llmBssAddr P.L packBssOff) sf.span.toNat)) = .ok rawPk := by
            rw [← hPhysEq]; exact surfaceOfBytes_eq_decodeBytesToSurface (by rw [bytesToByteArray_size, readBytes_len]; omega)
          have hPackFit : packBssOff + sf.span.toNat ≤ P.L.seg1MemSz := by
            rcases B.hScratchBounds.packMatch s hs with ⟨hPkSz, hPkBnd⟩
            have hStInEq : (B.plan.stages[s]'hs).inputRefs = st.inputRefs :=
              (B.compiled.hStageMatch s hs).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
            have hInP : inIdx < (B.plan.stages[s]'hs).inputRefs.size := hStInEq.symm ▸ hInLt
            have hgd : packLocs.getD inIdx 0 = (B.stagePackLocs[s]'(B.hScratchBounds.packSz.symm ▸ hs))[inIdx]'(hPkSz.symm ▸ hInP) := by
              simp only [packLocs, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (B.hScratchBounds.packSz.symm ▸ hs),
                Option.getD_some, Array.getElem?_eq_getElem (hPkSz.symm ▸ hInP)]
            have hEqP : (B.plan.stages[s]'hs).inputRefs[inIdx]'hInP = .packed physBytes slots := by
              have hcongr : ∀ {a b : Array StageInputRef} (heq : a = b) (j : Nat) (h1 : j < a.size) (h2 : j < b.size),
                  a[j]'h1 = b[j]'h2 := by intro a b heq; subst heq; intros; rfl
              exact (hcongr hStInEq inIdx hInP hInLt).trans hInRef
            have hBnd := hPkBnd inIdx hInP physBytes slots hEqP
            dsimp only [packBssOff]; rw [hgd]; omega
          have hRange : userRangeOk (llmBssAddr P.L packBssOff) sf.span.toNat = true :=
            llmBss_userRangeOk P.L hPackFit
          have hRd : m1.canRead (llmBssAddr P.L packBssOff) sf.span.toNat = true :=
            hMem1.canRead_bss hPackFit
          dsimp only [packBssOff] at hRange hRd hSurfOk
          refine ⟨?_, rawPk :: inList, by simp; omega, ?_, fun k hk => ?_⟩
          · simp only [List.map_cons, List.zip_cons_cons, checkExecBuffers, llmBufDescToH16Buffer, llmBaseAddr_bss,
              hBufSzToNat, bne_self_eq_false, hRange, Bool.not_true, hsd, hRd, hChkR, Bool.false_eq_true, ↓reduceIte]
          · simp only [List.map_cons, List.zip_cons_cons, readExecInputSurfaces, llmBufDescToH16Buffer, llmBaseAddr_bss,
              hBufSzToNat, hsd, hSurfOk, hRdR, Except.map]
          · cases k with
            | zero => simp only [Nat.add_zero, List.getElem_cons_zero, hStageAt]; exact hPkRef
            | succ k' => simpa [show inIdx + (k' + 1) = inIdx + 1 + k' by omega] using hRefR k' (by simpa using hk)

theorem llmStageSurfs_bufs_length {constRelOff constBlobSize : Nat}
    {graphInLocs : Array (Nat × Nat × Nat)} {stagePlans : Array CompiledStagePlan}
    {stageOutLocs : Array (Nat × Nat)} {packLocs : Array Nat}
    {stageScratchOff curStage stageOutBssOff stageOutSpan : Nat}
    {inRefs : Array StageInputRef} {surfs : List (Bool × Nat)}
    {inIdx outCount : Nat} {bufs : List LlmBufDesc} {copies : List LlmCopyOp}
    (h : LlmStageSurfacesMatched constRelOff constBlobSize graphInLocs stagePlans stageOutLocs packLocs
      stageScratchOff curStage stageOutBssOff stageOutSpan inRefs surfs inIdx outCount bufs copies) :
    bufs.length = surfs.length := by
  induction surfs generalizing inIdx outCount bufs copies with
  | nil => rcases h with ⟨_, _, rfl, _⟩; rfl
  | cons sf rest ih =>
    rcases sf with ⟨isOut, span⟩; rcases h with ⟨_, _, hDir⟩
    cases isOut with
    | true =>
      simp only [↓reduceIte] at hDir; rcases hDir with ⟨_, _, rb, rfl, hr⟩
      simp [ih hr]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hDir; rcases hDir with ⟨hin, hrf⟩
      cases hEq : inRefs[inIdx]'hin with
      | graphInput _ | stageOutput _ _ =>
        rw [hEq] at hrf; rcases hrf with ⟨_, _, rb, _, rfl, hr⟩; simp [ih hr]
      | staticConst _ _ =>
        rw [hEq] at hrf; rcases hrf with ⟨_, _, _, rb, rfl, hr⟩; simp [ih hr]
      | packed _ _ =>
        rw [hEq] at hrf; rcases hrf with ⟨_, _, _, rb, _, _, rfl, _, hr⟩; simp [ih hr]

theorem llmStage_exec_buffers_ok {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {ctx : LlmLoadedCtx P.L}
    {rawOnnx : ByteArray} {expIn expOut : Array (Nat × Nat × Nat)}
    {graphInLocs : Array (Nat × Nat × Nat)} {dstOffs : List (Nat × Nat)}
    {xOutBssOff startIdx count : Nat} {rd : LlmChunkRodataInfo}
    {B : LlmChunkBound P.L P.progsLen P.progVh rawOnnx expIn expOut graphInLocs dstOffs xOutBssOff startIdx count rd}
    {wBase : BitVec 64} {kvSlotOff s : Nat} (hs : s < B.plan.stages.size)
    {frame : Array (Surface UInt16)} {prevStageOuts : Array (Array (Surface UInt16))}
    {m0 m1 : Arm64.Memory} {stageInSurfs : Array (Surface UInt16)}
    (hMem1 : LlmMemOk P.L ctx m1)
    (hWt1 : WeightsMappedOk P.L m1 wBase srv.bundleBytes.size)
    (hInLocs : LlmGraphInLocsValid P.L kvSlotOff graphInLocs)
    (hInv0 : LlmStageMemInv P B wBase kvSlotOff frame prevStageOuts s m0)
    (hPresLeaf : ∀ leaf bk off sz,
      LlmLeafResolved graphInLocs B.plan.stages B.stageOutLocs P.L.bundle.bss.stageScratchOff s leaf bk off sz →
      m1.readBytes (llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) bk off) sz =
        m0.readBytes (llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) bk off) sz)
    (hApplied : LlmCopiesApplied P.L wBase (llmBssAddr P.L kvSlotOff) m0 m1 (B.execPlan.steps[s]'(B.hStepsLen.symm ▸ hs)).copies)
    (hResolve : resolveStageInputs B.compiled.vc.part.constantsBlob frame prevStageOuts
      (B.compiled.vc.part.stages[s]'(B.compiled.hStagesEq.symm ▸ hs)).inputRefs = .ok stageInSurfs) :
    let vh := B.compiled.chain.stageHwx[s]'(B.compiled.hHwxSz.symm ▸ hs)
    let st := B.execPlan.steps[s]'(B.hStepsLen.symm ▸ hs)
    let pairs := vh.info.surfaces.toList.zip (st.bufs.map (llmBufDescToH16Buffer P.L wBase (llmBssAddr P.L kvSlotOff)))
    checkExecBuffers m1 pairs = .ok ∧
    ∃ inList, readExecInputSurfaces m1 pairs = .ok inList ∧ ArrayRefines stageInSurfs inList.toArray := by
  intro vh st pairs
  have hStM := B.compiled.hStageMatch s hs
  have hSurfsEq : (B.plan.stages[s]'hs).surfaces.toList =
      vh.info.surfaces.toList.map (fun sf => (sf.direction == .output, sf.span.toNat)) := by
    rw [hStM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp [Array.toList_map]; rfl
  have hInRefsEq : (B.plan.stages[s]'hs).inputRefs =
      (B.compiled.vc.part.stages[s]'(B.compiled.hStagesEq.symm ▸ hs)).inputRefs :=
    hStM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hMatch := (B.hStepsMatch s hs).2
  rw [hSurfsEq, hInRefsEq] at hMatch
  rcases llmResolveStageInputs_go_spec hs hMem1 hWt1 hInLocs hInv0 hPresLeaf hApplied
      vh.info.surfaces.toList 0 0 st.bufs st.copies (Array.mkEmpty _) stageInSurfs
      (fun _ h => h) hMatch (by simp) hResolve with ⟨hChk, inList, hLen, hRd, hRef⟩
  refine ⟨hChk, inList, hRd, ⟨by simp at hLen ⊢; omega, fun k hk => ?_⟩⟩
  simpa using hRef k (by omega)

theorem llmStage_write_outputs_ok {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {rawOnnx : ByteArray} {expIn expOut : Array (Nat × Nat × Nat)}
    {graphInLocs : Array (Nat × Nat × Nat)} {dstOffs : List (Nat × Nat)}
    {xOutBssOff startIdx count : Nat} {rd : LlmChunkRodataInfo}
    {B : LlmChunkBound P.L P.progsLen P.progVh rawOnnx expIn expOut graphInLocs dstOffs xOutBssOff startIdx count rd}
    {wBase : BitVec 64} {kvSlotOff s : Nat} (hs : s < B.plan.stages.size)
    {m1 : Arm64.Memory} {yHwx : Surface UInt16}
    (hYLen : (surfaceToBytes yHwx).length = (B.stageOutLocs[s]'(B.hScratchBounds.outSz.symm ▸ hs)).2) :
    let vh := B.compiled.chain.stageHwx[s]'(B.compiled.hHwxSz.symm ▸ hs)
    let st := B.execPlan.steps[s]'(B.hStepsLen.symm ▸ hs)
    let pairs := vh.info.surfaces.toList.zip (st.bufs.map (llmBufDescToH16Buffer P.L wBase (llmBssAddr P.L kvSlotOff)))
    writeExecOutputSurfaces m1 pairs [yHwx] =
      some (m1.writeBytes (llmBssAddr P.L (P.L.bundle.bss.stageScratchOff + (B.stageOutLocs[s]'(B.hScratchBounds.outSz.symm ▸ hs)).1)) (surfaceToBytes yHwx)) := by
  intro vh st pairs
  have hStM := B.compiled.hStageMatch s hs
  have hSurfsEq : (B.plan.stages[s]'hs).surfaces.toList =
      vh.info.surfaces.toList.map (fun sf => (sf.direction == .output, sf.span.toNat)) := by
    rw [hStM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; simp [Array.toList_map]; rfl
  have hOutLocEq : B.stageOutLocs.getD s (0, 0) = B.stageOutLocs[s]'(B.hScratchBounds.outSz.symm ▸ hs) := by
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (B.hScratchBounds.outSz.symm ▸ hs), Option.getD_some]
  have hMatch := (B.hStepsMatch s hs).2
  change LlmStageSurfacesMatched B.constRelOff B.plan.constantsBlob.size graphInLocs B.plan.stages B.stageOutLocs
    (B.stagePackLocs.getD s #[]) P.L.bundle.bss.stageScratchOff s
    (P.L.bundle.bss.stageScratchOff + (B.stageOutLocs.getD s (0, 0)).1) (B.stageOutLocs.getD s (0, 0)).2
    (B.plan.stages[s]'hs).inputRefs (B.plan.stages[s]'hs).surfaces.toList 0 0 st.bufs st.copies at hMatch
  rw [hSurfsEq, hOutLocEq] at hMatch
  have hWrAux : ∀ {sfs : List ValidatedSurface} {ii oc : Nat} {bfs : List LlmBufDesc} {cps : List LlmCopyOp}
      (m : Arm64.Memory) (outs : List (Surface UInt16)),
      LlmStageSurfacesMatched B.constRelOff B.plan.constantsBlob.size graphInLocs B.plan.stages
        B.stageOutLocs (B.stagePackLocs.getD s #[]) P.L.bundle.bss.stageScratchOff s
        (P.L.bundle.bss.stageScratchOff + (B.stageOutLocs[s]'(B.hScratchBounds.outSz.symm ▸ hs)).1)
        (B.stageOutLocs[s]'(B.hScratchBounds.outSz.symm ▸ hs)).2
        (B.plan.stages[s]'hs).inputRefs (sfs.map fun sf => (sf.direction == .output, sf.span.toNat)) ii oc bfs cps →
      (oc = 0 ∧ outs = [yHwx] →
        writeExecOutputSurfaces m (sfs.zip (bfs.map (llmBufDescToH16Buffer P.L wBase (llmBssAddr P.L kvSlotOff)))) outs =
          some (m.writeBytes (llmBssAddr P.L (P.L.bundle.bss.stageScratchOff + (B.stageOutLocs[s]'(B.hScratchBounds.outSz.symm ▸ hs)).1)) (surfaceToBytes yHwx))) ∧
      (oc = 1 ∧ outs = [] →
        writeExecOutputSurfaces m (sfs.zip (bfs.map (llmBufDescToH16Buffer P.L wBase (llmBssAddr P.L kvSlotOff)))) outs = some m) := by
    intro sfs
    induction sfs with
    | nil =>
      intro ii oc bfs cps m outs hm
      rcases hm with ⟨_, hoc, rfl, _⟩
      exact ⟨fun h => by omega, fun h => by rcases h with ⟨_, rfl⟩; rfl⟩
    | cons sf rest ih =>
      intro ii oc bfs cps m outs hm
      simp only [List.map_cons] at hm
      rcases hm with ⟨_, _, hdir⟩
      cases hsd : sf.direction with
      | output =>
        simp only [hsd] at hdir
        rcases hdir with ⟨hoc0, hspEq, rb, rfl, hrec⟩
        refine ⟨fun h => ?_, fun h => by omega⟩
        rcases h with ⟨_, rfl⟩
        simp only [List.map_cons, List.zip_cons_cons, writeExecOutputSurfaces, hsd, llmBufDescToH16Buffer, llmBaseAddr_bss]
        have hSzEq : (byteArrayToBytes (bytesOfSurface yHwx)).length = (BitVec.ofNat 64 sf.span.toNat).toNat := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (UInt64.toNat_lt_size sf.span), hspEq]; exact hYLen
        simp only [hSzEq, beq_self_eq_true, ↓reduceIte]
        exact (ih _ [] hrec).2 ⟨rfl, rfl⟩
      | input =>
        simp only [hsd, show (SurfaceDirection.input == SurfaceDirection.output) = false from rfl,
          Bool.false_eq_true, ↓reduceIte] at hdir
        rcases hdir with ⟨hIn, hrf⟩
        have hrec_all : ∀ rb,
            (∃ cps', LlmStageSurfacesMatched B.constRelOff B.plan.constantsBlob.size graphInLocs B.plan.stages
              B.stageOutLocs (B.stagePackLocs.getD s #[]) P.L.bundle.bss.stageScratchOff s
              (P.L.bundle.bss.stageScratchOff + (B.stageOutLocs[s]'(B.hScratchBounds.outSz.symm ▸ hs)).1)
              (B.stageOutLocs[s]'(B.hScratchBounds.outSz.symm ▸ hs)).2
              (B.plan.stages[s]'hs).inputRefs (rest.map fun sf => (sf.direction == .output, sf.span.toNat)) (ii + 1) oc rb cps') →
            (oc = 0 ∧ outs = [yHwx] →
              writeExecOutputSurfaces m (rest.zip (rb.map (llmBufDescToH16Buffer P.L wBase (llmBssAddr P.L kvSlotOff)))) outs =
                some (m.writeBytes (llmBssAddr P.L (P.L.bundle.bss.stageScratchOff + (B.stageOutLocs[s]'(B.hScratchBounds.outSz.symm ▸ hs)).1)) (surfaceToBytes yHwx))) ∧
            (oc = 1 ∧ outs = [] →
              writeExecOutputSurfaces m (rest.zip (rb.map (llmBufDescToH16Buffer P.L wBase (llmBssAddr P.L kvSlotOff)))) outs = some m) :=
          fun rb ⟨_, hr⟩ => ih m outs hr
        cases hg : (B.plan.stages[s]'hs).inputRefs[ii]'hIn with
        | graphInput _ | stageOutput _ _ =>
          rw [hg] at hrf; rcases hrf with ⟨_, _, rb, _, rfl, hr⟩
          exact ⟨fun h => by simp only [List.map_cons, List.zip_cons_cons, writeExecOutputSurfaces, hsd]; exact (hrec_all rb ⟨_, hr⟩).1 h,
                 fun h => by simp only [List.map_cons, List.zip_cons_cons, writeExecOutputSurfaces, hsd]; exact (hrec_all rb ⟨_, hr⟩).2 h⟩
        | staticConst _ _ =>
          rw [hg] at hrf; rcases hrf with ⟨_, _, _, rb, rfl, hr⟩
          exact ⟨fun h => by simp only [List.map_cons, List.zip_cons_cons, writeExecOutputSurfaces, hsd]; exact (hrec_all rb ⟨_, hr⟩).1 h,
                 fun h => by simp only [List.map_cons, List.zip_cons_cons, writeExecOutputSurfaces, hsd]; exact (hrec_all rb ⟨_, hr⟩).2 h⟩
        | packed _ _ =>
          rw [hg] at hrf; rcases hrf with ⟨_, _, _, rb, _, _, rfl, _, hr⟩
          exact ⟨fun h => by simp only [List.map_cons, List.zip_cons_cons, writeExecOutputSurfaces, hsd]; exact (hrec_all rb ⟨_, hr⟩).1 h,
                 fun h => by simp only [List.map_cons, List.zip_cons_cons, writeExecOutputSurfaces, hsd]; exact (hrec_all rb ⟨_, hr⟩).2 h⟩
  exact (hWrAux m1 [yHwx] hMatch).1 ⟨rfl, rfl⟩

/-- Logical output collection: after `chunk_outcopy_loop` copies each output surface slice from
    `stageScratch` to `dstOffs`, every destination holds `surfaceToBytes outSurfs[oi]`. -/
theorem llmOutCopies_readBytes_eq {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {rawOnnx : ByteArray} {expIn expOut : Array (Nat × Nat × Nat)}
    {graphInLocs : Array (Nat × Nat × Nat)} {dstOffs : List (Nat × Nat)}
    {xOutBssOff startIdx count : Nat} {rd : LlmChunkRodataInfo}
    {B : LlmChunkBound P.L P.progsLen P.progVh rawOnnx expIn expOut graphInLocs dstOffs xOutBssOff startIdx count rd}
    {wBase : BitVec 64} {kvSlotOff : Nat}
    {frame : Array (Surface UInt16)} {stageOuts : Array (Array (Surface UInt16))}
    {outSurfs : Array (Surface UInt16)} {m0 m1 : Arm64.Memory}
    (hInv0 : LlmStageMemInv P B wBase kvSlotOff frame stageOuts B.plan.stages.size m0)
    (hCol : collectChainOutputs stageOuts B.compiled.vc.part.outputs = .ok outSurfs)
    (hCopied : ∀ cp ∈ B.execPlan.outCopies,
      m1.readBytes (llmBssAddr P.L cp.dstBssOff) cp.byteLen = m0.readBytes (llmBssAddr P.L cp.srcOffset) cp.byteLen) :
    ∃ (hLen : dstOffs.length = outSurfs.size),
      ∀ oi (hoi : oi < dstOffs.length),
        let (dstOff, expSz) := dstOffs[oi]'hoi
        m1.readBytes (llmBssAddr P.L dstOff) expSz = surfaceToBytes (outSurfs[oi]'(hLen ▸ hoi)) := by
  have hPushPres : ∀ (rem k : Nat) (a : Array (Surface UInt16)),
      k + rem = B.compiled.vc.part.outputs.size →
      collectChainOutputs.go stageOuts B.compiled.vc.part.outputs k a = .ok outSurfs →
      ∃ hsz : outSurfs.size = a.size + rem,
      ∀ p (hp : p < a.size), outSurfs[p]'(by omega) = a[p]'hp := by
    intro rem
    induction rem with
    | zero =>
      intro k a hSum hga; rw [collectChainOutputs.go.eq_def] at hga
      simp only [show ¬ k < B.compiled.vc.part.outputs.size by omega, ↓reduceDIte, Except.ok.injEq] at hga
      subst hga; exact ⟨by omega, fun _ _ => rfl⟩
    | succ r' ihr =>
      intro k a hSum hga; rw [collectChainOutputs.go.eq_def] at hga
      have hk' : k < B.compiled.vc.part.outputs.size := by omega
      simp only [hk', ↓reduceDIte] at hga
      cases hq : stageOuts[(B.compiled.vc.part.outputs[k]'hk').stageIdx]?.bind (·[(B.compiled.vc.part.outputs[k]'hk').outputIdx]?) <;>
        simp [hq] at hga
      rcases ihr (k + 1) _ (by omega) hga with ⟨hsz, hat⟩
      exact ⟨by simp at hsz; omega, fun p hp => (hat p (by simp; omega)).trans (Array.getElem_push_lt hp)⟩
  have hOutSz : outSurfs.size = B.compiled.vc.part.outputs.size := by
    have := (hPushPres B.compiled.vc.part.outputs.size 0 (Array.mkEmpty _) (by omega) hCol).1; simpa using this
  have hGo : ∀ (rem j : Nat) (acc : Array (Surface UInt16))
      (remDst : List (Nat × Nat)) (remCps : List LlmCopyOp),
      (hSum : j + rem = B.compiled.vc.part.outputs.size) →
      acc.size = j →
      LlmOutCopiesMatched B.stageOutLocs P.L.bundle.bss.stageScratchOff
        (B.plan.outputRefs.toList.drop j) remDst remCps →
      (∀ cp ∈ remCps, cp ∈ B.execPlan.outCopies) →
      collectChainOutputs.go stageOuts B.compiled.vc.part.outputs j acc = .ok outSurfs →
      ∃ (hRemLen : remDst.length = rem),
        ∀ d (hd : d < remDst.length),
          let (dstOff, expSz) := remDst[d]'hd
          m1.readBytes (llmBssAddr P.L dstOff) expSz = surfaceToBytes (outSurfs[j + d]'(by rw [hOutSz]; omega)) := by
    intro rem
    induction rem with
    | zero =>
      intro j acc remDst remCps hSum hAccSz hm _ hga
      have hDropNil : B.plan.outputRefs.toList.drop j = [] := by
        simp [List.drop_eq_nil_iff, B.compiled.hOutRefsSz]; omega
      rw [hDropNil] at hm
      cases remDst with
      | cons _ _ => cases remCps <;> exact False.elim hm
      | nil => exact ⟨rfl, fun _ hd => by cases hd⟩
    | succ r ih =>
      intro j acc remDst remCps hSum hAccSz hm hsub hga
      have hjLt : j < B.compiled.vc.part.outputs.size := by omega
      have hjRef : j < B.plan.outputRefs.size := B.compiled.hOutRefsSz.symm ▸ hjLt
      have hDropCons : B.plan.outputRefs.toList.drop j = (B.plan.outputRefs[j]'hjRef) :: B.plan.outputRefs.toList.drop (j + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hjRef]), Array.getElem_toList]
      rw [hDropCons] at hm
      rcases B.compiled.hOutRefsMatch j hjLt with ⟨hsLt, hoSt, hRefEq, _, _, _⟩
      let o := B.compiled.vc.part.outputs[j]'hjLt
      rw [hRefEq] at hm
      cases remDst with
      | nil => exact False.elim hm
      | cons dst0 dstRest =>
        cases remCps with
        | nil => exact False.elim hm
        | cons cp0 cpRest =>
          rcases dst0 with ⟨dstOff, expSz⟩
          rcases hm with ⟨hSzEq, hstLoc, hCpEq, hmRest⟩
          rw [collectChainOutputs.go.eq_def] at hga
          simp only [hjLt, ↓reduceDIte] at hga
          cases hLu : stageOuts[o.stageIdx]?.bind (·[o.outputIdx]?) with
          | none => simp [o, hLu] at hga
          | some sJ =>
            simp only [o, hLu] at hga
            have hOutJ : outSurfs[j]'(by omega) = sJ := by
              have hP := (hPushPres r (j + 1) (acc.push sJ) (by omega) hga).2 j (by simp [hAccSz])
              simpa [hAccSz, Array.getElem_push] using hP
            rcases ih (j + 1) (acc.push sJ) dstRest cpRest (by omega) (by simp [hAccSz]) hmRest
              (fun c hc => hsub c (List.mem_cons_of_mem _ hc)) hga with ⟨hRL, hRAt⟩
            refine ⟨by simp [hRL], fun d hd => ?_⟩
            cases d with
            | zero =>
              simp only [List.getElem_cons_zero, Nat.add_zero, hOutJ]
              have hC := hCopied cp0 (hsub cp0 List.mem_cons_self)
              rw [hCpEq] at hC; dsimp only at hC
              rw [← hSzEq, hC]
              have hStM := B.compiled.hStageMatch o.stageIdx hsLt
              rcases hStM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨hSlSz, hSlAt⟩
              have hSl := hSlAt o.outputIdx hoSt
              have hLeaf : LlmLeafResolved graphInLocs B.plan.stages B.stageOutLocs P.L.bundle.bss.stageScratchOff
                  B.plan.stages.size (.stageOutput o.stageIdx o.outputIdx)
                  LLM_BASE_BSS (P.L.bundle.bss.stageScratchOff + (B.stageOutLocs[o.stageIdx]'hstLoc).1 +
                    stagePackedOutOffset (B.compiled.vc.part.stages[o.stageIdx]'(B.compiled.hStagesEq.symm ▸ hsLt)).outputs o.outputIdx)
                  (alignedSurfaceBytes4D ((B.compiled.vc.part.stages[o.stageIdx]'(B.compiled.hStagesEq.symm ▸ hsLt)).outputs[o.outputIdx]'hoSt).shape) := by
                refine ⟨hsLt, hsLt, hstLoc, hSlSz.symm ▸ hoSt, ?_⟩
                rw [hSl.1]
                change _ ≤ (B.stageOutLocs[o.stageIdx]'hstLoc).2 ∧ _ ∧ _ ∧ _
                have hOutM := B.hScratchBounds.outMatch o.stageIdx hsLt
                exact ⟨by rw [hOutM.1]; exact hSl.2.2.2.2, rfl, rfl, rfl⟩
              simpa [llmBaseAddr_bss] using
                llmLeaf_readBytes_eq hInv0 (Nat.le_refl _) hLeaf (by simp [resolveStageInputLeaf, hLu])
            | succ d' =>
              have h1 := hRAt d' (by simpa using hd)
              simpa [show j + (d' + 1) = j + 1 + d' by omega] using h1
  rcases hGo B.compiled.vc.part.outputs.size 0 (Array.mkEmpty _) dstOffs B.execPlan.outCopies (by omega) (by simp)
    (by simpa using B.hOutCopiesMatch) (fun _ h => h) hCol with ⟨hL, hAt⟩
  exact ⟨by omega, fun oi hoi => by simpa using hAt oi hoi⟩

end Vane.Proofs.Elf.LlmExecBridge
