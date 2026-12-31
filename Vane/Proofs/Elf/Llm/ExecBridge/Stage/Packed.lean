module
public import Vane.Proofs.Elf.Llm.ExecBridge.Helpers

import Vane.Proofs.Elf.Llm.Inv
import all Vane.Proofs.Elf.Core.Padding
import all Vane.Elf.LlmBundle
import Vane.Proofs.Elf.Server.ExecBridge
import Vane.Proofs.Elf.OutputPadding
import Vane.Proofs.Elf.Core.StepRules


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
open Vane.Proofs.Elf.OutputPadding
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

-- ============================================================================
-- 2. Stage Memory Invariant, Packed-Input Refinement, & Buffer/Output Bridges
-- ============================================================================

/-- Stage-by-stage memory invariant inside `fn_run_chunk_chain` after stages `0 .. curStage - 1`. -/
structure LlmStageMemInv {spec buf srv} (P : CompiledLlmPlan spec buf srv)
    {rawOnnx : ByteArray} {expIn expOut : Array (Nat × Nat × Nat)}
    {graphInLocs : Array (Nat × Nat × Nat)} {dstOffs : List (Nat × Nat)}
    {xOutBssOff startIdx count : Nat} {rd : LlmChunkRodataInfo}
    (B : LlmChunkBound P.L P.progsLen P.progVh rawOnnx expIn expOut graphInLocs dstOffs xOutBssOff startIdx count rd)
    (wBase : BitVec 64) (kvSlotOff : Nat)
    (frame : Array (Surface UInt16)) (prevStageOuts : Array (Array (Surface UInt16)))
    (curStage : Nat) (m : Arm64.Memory) : Prop where
  frameSz : frame.size = B.compiled.vc.part.inputs.size
  inLocsSz : graphInLocs.size = B.compiled.vc.part.inputs.size
  inputsInMem : ∀ gi (hgi : gi < B.compiled.vc.part.inputs.size),
    let (bk, off, sz) := graphInLocs[gi]'(inLocsSz.symm ▸ hgi)
    m.readBytes (llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) bk off) sz =
      surfaceToBytes (frame[gi]'(frameSz.symm ▸ hgi))
  prevSz : prevStageOuts.size = curStage
  prevStages : ∀ k (hk : k < curStage) (hkS : k < B.plan.stages.size),
    let st := B.compiled.vc.part.stages[k]'(B.compiled.hStagesEq.symm ▸ hkS)
    let (outLocOff, outSpan) := B.stageOutLocs[k]'(B.hScratchBounds.outSz.symm ▸ hkS)
    ∃ yHwx : Surface UInt16,
      prevStageOuts[k]'(prevSz.symm ▸ hk) = unpackStageOutputs st yHwx ∧
      m.readBytes (llmBssAddr P.L (P.L.bundle.bss.stageScratchOff + outLocOff)) outSpan = surfaceToBytes yHwx ∧
      (∀ oi (hoi : oi < st.outputs.size),
        (st.outputs[oi]'hoi).shape.n = 1 ∧
        let d := shape4DToDims (st.outputs[oi]'hoi).shape
        let off := stagePackedOutOffset st.outputs oi
        ∀ ch r xb, ch < d.c → r < d.h → 2 * d.w ≤ xb → xb < Vane.Binary.alignUp (2 * d.w) 64 → xb % 2 = 0 →
          yHwx.getD ((off + ch * surfPlane d + r * surfRow d + xb) / 2) none = none)

theorem llmLeaf_readBytes_eq {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {rawOnnx : ByteArray} {expIn expOut : Array (Nat × Nat × Nat)}
    {graphInLocs : Array (Nat × Nat × Nat)} {dstOffs : List (Nat × Nat)}
    {xOutBssOff startIdx count : Nat} {rd : LlmChunkRodataInfo}
    {B : LlmChunkBound P.L P.progsLen P.progVh rawOnnx expIn expOut graphInLocs dstOffs xOutBssOff startIdx count rd}
    {wBase : BitVec 64} {kvSlotOff curStage : Nat}
    {frame : Array (Surface UInt16)} {prevStageOuts : Array (Array (Surface UInt16))} {m : Arm64.Memory}
    (hInv : LlmStageMemInv P B wBase kvSlotOff frame prevStageOuts curStage m)
    (_hCurLe : curStage ≤ B.plan.stages.size)
    {leaf : StageInputLeafRef} {bk off sz : Nat} {srcSurf : Surface UInt16}
    (hl : LlmLeafResolved graphInLocs B.plan.stages B.stageOutLocs P.L.bundle.bss.stageScratchOff curStage leaf bk off sz)
    (hres : resolveStageInputLeaf frame prevStageOuts leaf = .ok srcSurf) :
    m.readBytes (llmBaseAddr P.L wBase (llmBssAddr P.L kvSlotOff) bk off) sz = surfaceToBytes srcSurf := by
  cases leaf with
  | graphInput gi =>
    rcases hl with ⟨hgi, hEq⟩
    have hgi' : gi < B.compiled.vc.part.inputs.size := hInv.inLocsSz ▸ hgi
    have hgiF : gi < frame.size := hInv.frameSz.symm ▸ hgi'
    simp only [resolveStageInputLeaf, Array.getElem?_eq_getElem hgiF, Except.ok.injEq] at hres
    subst hres
    have hIn := hInv.inputsInMem gi hgi'
    simp only [hEq] at hIn
    exact hIn
  | stageOutput srcStage srcOut =>
    rcases hl with ⟨hSrcLt, hs, hloc, ho, hFit, rfl, rfl, rfl⟩
    have hSrcP : srcStage < prevStageOuts.size := hInv.prevSz.symm ▸ hSrcLt
    rcases hInv.prevStages srcStage hSrcLt (by omega) with ⟨yHwx, hUnpEq, hReadY, hClean⟩
    have hStM := B.compiled.hStageMatch srcStage hs
    rcases hStM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 with ⟨hSlSz, hSlAt⟩
    have hoSt : srcOut < (B.compiled.vc.part.stages[srcStage]'(B.compiled.hStagesEq.symm ▸ hs)).outputs.size :=
      hSlSz ▸ ho
    have hSlSpec := hSlAt srcOut hoSt
    have hOutSz : (prevStageOuts[srcStage]'hSrcP).size =
        (B.compiled.vc.part.stages[srcStage]'(B.compiled.hStagesEq.symm ▸ hs)).outputs.size := by
      rw [hUnpEq]; unfold unpackStageOutputs; simp
    have hoP : srcOut < (prevStageOuts[srcStage]'hSrcP).size := hOutSz.symm ▸ hoSt
    simp only [resolveStageInputLeaf, Array.getElem?_eq_getElem hSrcP, Option.bind_some,
      Array.getElem?_eq_getElem hoP, Except.ok.injEq] at hres
    subst hres
    rw [llmBaseAddr_bss]
    have hSlEq : (B.plan.stages[srcStage]'hs).outputSlices[srcOut]'ho =
        (stagePackedOutOffset (B.compiled.vc.part.stages[srcStage]'(B.compiled.hStagesEq.symm ▸ hs)).outputs srcOut,
         alignedSurfaceBytes4D ((B.compiled.vc.part.stages[srcStage]'(B.compiled.hStagesEq.symm ▸ hs)).outputs[srcOut]'hoSt).shape) :=
      hSlSpec.1
    simp only [List.get_eq_getElem, Array.getElem_toList] at hFit hReadY ⊢
    rw [hSlEq] at hFit ⊢
    simp only at hFit ⊢
    rw [llmReadBytes_subrange_bss m hFit, hReadY]
    have hSpanEq : alignedSurfaceBytes4D ((B.compiled.vc.part.stages[srcStage]'(B.compiled.hStagesEq.symm ▸ hs)).outputs[srcOut]'hoSt).shape =
        surfSpan (shape4DToDims ((B.compiled.vc.part.stages[srcStage]'(B.compiled.hStagesEq.symm ▸ hs)).outputs[srcOut]'hoSt).shape) :=
      alignedSurfaceBytes4D_eq_surfSpan (hClean srcOut hoSt).1
    have hLenY : 2 * yHwx.size = (B.stageOutLocs[srcStage]'hloc).2 := by
      have h := congrArg List.length hReadY
      rw [readBytes_len, surfaceToBytes_length] at h; omega
    rw [hSpanEq, surfaceToBytes_slice_eq_unpackOutputSurface
      (d := shape4DToDims ((B.compiled.vc.part.stages[srcStage]'(B.compiled.hStagesEq.symm ▸ hs)).outputs[srcOut]'hoSt).shape)
      (byteOff := stagePackedOutOffset (B.compiled.vc.part.stages[srcStage]'(B.compiled.hStagesEq.symm ▸ hs)).outputs srcOut)
      (yHwx := yHwx) hSlSpec.2.1 (by omega) (hClean srcOut hoSt).2]
    congr 1
    have hcongr : ∀ {a b : Array (Surface UInt16)} (heq : a = b) (j : Nat) (hj1 : j < a.size) (hj2 : j < b.size),
        a[j]'hj1 = b[j]'hj2 := by intro a b heq; subst heq; intros; rfl
    exact ((hcongr hUnpEq srcOut hoP (by unfold unpackStageOutputs; simp; exact hoSt)).trans
      (by unfold unpackStageOutputs; rw [Array.getElem_ofFn]; rfl)).symm

private theorem decodeBytesToSurface_getD_of_zero_l {m : Arm64.Memory} {base : BitVec 64} {len j : Nat}
    (_hlen : len % 2 = 0) (hj : j < len / 2)
    (h0 : m.read8 (base + BitVec.ofNat 64 (2 * j)) = 0#8)
    (h1 : m.read8 (base + BitVec.ofNat 64 (2 * j + 1)) = 0#8) :
    (decodeBytesToSurface (bytesToByteArray (m.readBytes base len))).getD j none = some 0x0000 := by
  have hSzBA : (bytesToByteArray (m.readBytes base len)).size = len := by
    rw [bytesToByteArray_size, readBytes_len]
  have hSzSurf : (decodeBytesToSurface (bytesToByteArray (m.readBytes base len))).size = len / 2 := by
    unfold decodeBytesToSurface; rw [Array.size_ofFn, hSzBA]
  have hAt : ∀ k (hk : k < len),
      (bytesToByteArray (m.readBytes base len))[k]'(hSzBA.symm ▸ hk) =
        (m.read8 (base + BitVec.ofNat 64 k)).toNat.toUInt8 := by
    intro k hk
    have hdata : (bytesToByteArray (m.readBytes base len))[k]'(hSzBA.symm ▸ hk) =
        ((m.readBytes base len).map (fun b : BitVec 8 => b.toNat.toUInt8)).toArray[k]'(by simp [readBytes_len, hk]) := rfl
    rw [hdata, List.getElem_toArray, List.getElem_map, readBytes_getElem m base len k hk]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hSzSurf.symm ▸ hj), Option.getD_some]
  unfold decodeBytesToSurface; rw [Array.getElem_ofFn]; dsimp only []
  have hba0 : (bytesToByteArray (m.readBytes base len))[2 * j]'(by rw [hSzBA]; omega) = 0 := by
    rw [hAt (2 * j) (by omega), h0]; rfl
  have hba1 : (bytesToByteArray (m.readBytes base len))[2 * j + 1]'(by rw [hSzBA]; omega) = 0 := by
    rw [hAt (2 * j + 1) (by omega), h1]; rfl
  simp [hba0, hba1]

private theorem decodeBytesToSurface_getD_of_slice_l {m : Arm64.Memory} {base : BitVec 64}
    {len off sz j : Nat} {srcSurf : Surface UInt16}
    (hoffEv : off % 2 = 0) (hszEv : sz % 2 = 0) (hfit : off + sz ≤ len)
    (hjLo : off / 2 ≤ j) (hjHi : j < off / 2 + sz / 2)
    (hslice : m.readBytes (base + BitVec.ofNat 64 off) sz = surfaceToBytes srcSurf) :
    (decodeBytesToSurface (bytesToByteArray (m.readBytes base len))).getD j none =
      (roundTripSurface srcSurf).getD (j - off / 2) none := by
  have hSzBA : (bytesToByteArray (m.readBytes base len)).size = len := by
    rw [bytesToByteArray_size, readBytes_len]
  have hSzSurf : (decodeBytesToSurface (bytesToByteArray (m.readBytes base len))).size = len / 2 := by
    unfold decodeBytesToSurface; rw [Array.size_ofFn, hSzBA]
  have hSrcSz : srcSurf.size = sz / 2 := by
    have h := congrArg List.length hslice
    rw [readBytes_len, surfaceToBytes_length] at h; omega
  have hSubIdx : j - off / 2 < srcSurf.size := by omega
  have hSubIdxRT : j - off / 2 < (roundTripSurface srcSurf).size := by rw [roundTripSurface_size]; exact hSubIdx
  have hByteEq : ∀ (d : Nat) (hd : d < sz),
      (bytesToByteArray (m.readBytes base len))[off + d]'(by rw [hSzBA]; omega) =
        (bytesOfSurface srcSurf)[d]'(by rw [bytesOfSurface_size]; omega) := by
    intro d hd
    have h1 : (bytesToByteArray (m.readBytes base len))[off + d]'(by rw [hSzBA]; omega) =
        (m.read8 (base + BitVec.ofNat 64 (off + d))).toNat.toUInt8 := by
      have hdata : (bytesToByteArray (m.readBytes base len))[off + d]'(by rw [hSzBA]; omega) =
          ((m.readBytes base len).map (fun b : BitVec 8 => b.toNat.toUInt8)).toArray[off + d]'(by simp [readBytes_len]; omega) := rfl
      rw [hdata, List.getElem_toArray, List.getElem_map, readBytes_getElem m base len (off + d) (by omega)]
    have h2 : m.read8 (base + BitVec.ofNat 64 (off + d)) =
        (surfaceToBytes srcSurf)[d]'(by rw [surfaceToBytes_length]; omega) := by
      have hadd : base + BitVec.ofNat 64 (off + d) = (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 d := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp
      rw [hadd, ← readBytes_getElem m (base + BitVec.ofNat 64 off) sz d hd]
      have hcongr : ∀ {l1 l2 : List (BitVec 8)} (heq : l1 = l2) (k : Nat) (h1 : k < l1.length) (h2 : k < l2.length),
          l1[k]'h1 = l2[k]'h2 := by intro l1 l2 heq; subst heq; intros; rfl
      exact hcongr hslice d (by rw [readBytes_len]; exact hd) (by rw [surfaceToBytes_length]; omega)
    rw [h1, h2]
    have h3 : (surfaceToBytes srcSurf)[d]'(by rw [surfaceToBytes_length]; omega) =
        BitVec.ofNat 8 ((bytesOfSurface srcSurf)[d]'(by rw [bytesOfSurface_size]; omega)).toNat := by
      simp only [surfaceToBytes, byteArrayToBytes, List.getElem_map, Array.getElem_toList]; rfl
    rw [h3, BitVec.toNat_ofNat]
    have hlt : ((bytesOfSurface srcSurf)[d]'(by rw [bytesOfSurface_size]; omega)).toNat < 256 := UInt8.toNat_lt _
    rw [Nat.mod_eq_of_lt (show _ < 2 ^ 8 by omega)]
    exact UInt8.ofNat_toNat
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (hSzSurf.symm ▸ by omega), Option.getD_some,
      Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hSubIdxRT, Option.getD_some,
      roundTripSurface_getElem srcSurf (j - off / 2) hSubIdx]
  unfold decodeBytesToSurface; rw [Array.getElem_ofFn]; dsimp only []
  have h2j0 : 2 * j = off + 2 * (j - off / 2) := by omega
  have h2j1 : 2 * j + 1 = off + (2 * (j - off / 2) + 1) := by omega
  have hcongrBA : ∀ (a b : Nat) (heq : a = b)
      (ha : a < (bytesToByteArray (m.readBytes base len)).size)
      (hb' : b < (bytesToByteArray (m.readBytes base len)).size),
      (bytesToByteArray (m.readBytes base len))[a]'ha = (bytesToByteArray (m.readBytes base len))[b]'hb' := by
    intro a b heq; subst heq; intros; rfl
  have hlo : (bytesToByteArray (m.readBytes base len))[2 * j]'(by rw [hSzBA]; omega) =
      ((srcSurf[j - off / 2]'hSubIdx).getD 0x0000).toUInt8 := by
    rw [hcongrBA _ _ h2j0 _ (by rw [hSzBA]; omega), hByteEq (2 * (j - off / 2)) (by omega)]
    unfold bytesOfSurface; change (Array.ofFn _)[2 * (j - off / 2)]'_ = _
    rw [Array.getElem_ofFn]; dsimp only []
    have hmod : (2 * (j - off / 2) % 2 == 0) = true := by simp [Nat.mul_mod_right]
    have hdiv : 2 * (j - off / 2) / 2 = j - off / 2 := Nat.mul_div_cancel_left _ (by omega)
    simp only [hmod, ↓reduceIte, hdiv, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hSubIdx, Option.getD_some]
    cases srcSurf[j - off / 2]'hSubIdx <;> rfl
  have hhi : (bytesToByteArray (m.readBytes base len))[2 * j + 1]'(by rw [hSzBA]; omega) =
      (((srcSurf[j - off / 2]'hSubIdx).getD 0x0000) >>> 8).toUInt8 := by
    rw [hcongrBA _ _ h2j1 _ (by rw [hSzBA]; omega), hByteEq (2 * (j - off / 2) + 1) (by omega)]
    unfold bytesOfSurface; change (Array.ofFn _)[2 * (j - off / 2) + 1]'_ = _
    rw [Array.getElem_ofFn]; dsimp only []
    have hmod : ((2 * (j - off / 2) + 1) % 2 == 0) = false := by
      have : (2 * (j - off / 2) + 1) % 2 = 1 := by omega
      simp [this]
    have hdiv : (2 * (j - off / 2) + 1) / 2 = j - off / 2 := by omega
    simp only [hmod, Bool.false_eq_true, ↓reduceIte, hdiv, Array.getD_eq_getD_getElem?,
      Array.getElem?_eq_getElem hSubIdx, Option.getD_some]
    cases srcSurf[j - off / 2]'hSubIdx <;> rfl
  rw [hlo, hhi, u16_lo_hi_reconstruct]

/-- Post-copy effect predicate for a list of `LlmCopyOp`s from pre-copy memory `m0` to post-copy `m1`. -/
@[expose]
def LlmCopiesApplied {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    (wBase kvSlotBase : BitVec 64) (m0 m1 : Arm64.Memory) (cps : List LlmCopyOp) : Prop :=
  ∀ cp ∈ cps,
    if cp.srcBaseKind == LLM_BASE_ZERO then
      ∀ j < cp.byteLen, m1.read8 (llmBssAddr L (cp.dstBssOff + j)) = 0#8
    else
      m1.readBytes (llmBssAddr L cp.dstBssOff) cp.byteLen =
        m0.readBytes (llmBaseAddr L wBase kvSlotBase cp.srcBaseKind cp.srcOffset) cp.byteLen

/-- Packed-input surface refinement using explicit `LLM_BASE_ZERO` gap/tail zero-fills in `slotCopies`. -/
theorem llmPackedSlots_refines {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {rawOnnx : ByteArray} {expIn expOut : Array (Nat × Nat × Nat)}
    {graphInLocs : Array (Nat × Nat × Nat)} {dstOffs : List (Nat × Nat)}
    {xOutBssOff startIdx count : Nat} {rd : LlmChunkRodataInfo}
    {B : LlmChunkBound P.L P.progsLen P.progVh rawOnnx expIn expOut graphInLocs dstOffs xOutBssOff startIdx count rd}
    {wBase : BitVec 64} {kvSlotOff curStage packBssOff physBytes : Nat}
    {frame : Array (Surface UInt16)} {prevStageOuts : Array (Array (Surface UInt16))}
    {slots : Array StageInputSlot} {slotCopies : List LlmCopyOp}
    {m0 m1 : Arm64.Memory} {res : Surface UInt16}
    (_hPhysPos : 0 < physBytes) (hPhysMod : physBytes % 64 = 0)
    (hCurLe : curStage ≤ B.plan.stages.size)
    (hInLocs : LlmGraphInLocsValid P.L kvSlotOff graphInLocs)
    (hInv0 : LlmStageMemInv P B wBase kvSlotOff frame prevStageOuts curStage m0)
    (hPk : LlmPackedSlotsMatched graphInLocs B.plan.stages B.stageOutLocs P.L.bundle.bss.stageScratchOff
      curStage packBssOff physBytes 0 slots.toList slotCopies)
    (hApplied : LlmCopiesApplied P.L wBase (llmBssAddr P.L kvSlotOff) m0 m1 slotCopies)
    (hRes : resolvePackedInputSlots frame prevStageOuts physBytes slots = .ok res) :
    SurfaceRefines res (decodeBytesToSurface (bytesToByteArray (m1.readBytes (llmBssAddr P.L packBssOff) physBytes))) := by
  let rawSurf := decodeBytesToSurface (bytesToByteArray (m1.readBytes (llmBssAddr P.L packBssOff) physBytes))
  have hRawSz : rawSurf.size = physBytes / 2 := by
    unfold rawSurf decodeBytesToSurface; rw [Array.size_ofFn, bytesToByteArray_size, readBytes_len]
  unfold resolvePackedInputSlots at hRes
  have hGuardF : (physBytes == 0 || physBytes % 64 != 0 || slots.isEmpty) = false := by
    cases h : (physBytes == 0 || physBytes % 64 != 0 || slots.isEmpty)
    · rfl
    · simp [h] at hRes
  simp only [hGuardF, Bool.false_eq_true, ↓reduceIte] at hRes
  have hGo : ∀ (k prevEnd : Nat) (acc : Surface UInt16) (remCps : List LlmCopyOp),
      prevEnd % 2 = 0 → prevEnd ≤ physBytes →
      LlmPackedSlotsMatched graphInLocs B.plan.stages B.stageOutLocs P.L.bundle.bss.stageScratchOff
        curStage packBssOff physBytes prevEnd (slots.toList.drop k) remCps →
      (∀ cp ∈ remCps, cp ∈ slotCopies) →
      acc.size = physBytes / 2 →
      (∀ j, j < prevEnd / 2 → ∀ u, acc.getD j none = some u → rawSurf.getD j none = some u) →
      (∀ j, prevEnd / 2 ≤ j → j < physBytes / 2 → acc.getD j none = some 0x0000) →
      resolvePackedInputSlots.go frame prevStageOuts physBytes slots k prevEnd acc = .ok res →
      SurfaceRefines res rawSurf := by
    intro k
    induction hrem : slots.size - k generalizing k with
    | zero =>
      intro prevEnd acc remCps hPrevEv hPrevLe hPkRem hSubCps hAccSz hRefLo hZeroHi hGoEq
      rw [resolvePackedInputSlots.go.eq_def] at hGoEq
      simp only [show ¬ k < slots.size by omega, ↓reduceDIte, Except.ok.injEq] at hGoEq
      subst hGoEq
      have hDropNil : slots.toList.drop k = [] := by simp [List.drop_eq_nil_iff, show slots.size ≤ k by omega]
      rw [hDropNil] at hPkRem
      simp only [LlmPackedSlotsMatched] at hPkRem
      refine ⟨hAccSz.trans hRawSz.symm, fun j u hju => ?_⟩
      have hjLt : j < physBytes / 2 := by
        rw [Array.getD_eq_getD_getElem?] at hju
        by_cases hlt : j < acc.size
        · omega
        · rw [Array.getElem?_eq_none (by omega)] at hju; cases hju
      by_cases hlo : j < prevEnd / 2
      · exact hRefLo j hlo u hju
      · have hz := hZeroHi j (by omega) hjLt
        rw [hz, Option.some.injEq] at hju; subst hju
        have hltTail : prevEnd < physBytes := by omega
        simp only [hltTail, ↓reduceIte] at hPkRem
        let tailOp : LlmCopyOp := { dstBssOff := packBssOff + prevEnd, srcBaseKind := LLM_BASE_ZERO, srcOffset := 0, byteLen := physBytes - prevEnd }
        have hTailApp := hApplied tailOp (hSubCps tailOp (by rw [hPkRem]; exact List.mem_cons_self))
        simp only [tailOp, beq_self_eq_true, ↓reduceIte] at hTailApp
        exact decodeBytesToSurface_getD_of_zero_l (by omega) hjLt
          (by rw [llmBssAddr_add]; simpa [Nat.add_assoc, show prevEnd + (2 * j - prevEnd) = 2 * j by omega] using hTailApp (2 * j - prevEnd) (by omega))
          (by rw [llmBssAddr_add]; simpa [Nat.add_assoc, show prevEnd + (2 * j + 1 - prevEnd) = 2 * j + 1 by omega] using hTailApp (2 * j + 1 - prevEnd) (by omega))
    | succ r ih =>
      intro prevEnd acc remCps hPrevEv hPrevLe hPkRem hSubCps hAccSz hRefLo hZeroHi hGoEq
      have hkLt : k < slots.size := by omega
      let sl := slots[k]'hkLt
      have hDropCons : slots.toList.drop k = sl :: slots.toList.drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hkLt]), Array.getElem_toList]
      rw [hDropCons] at hPkRem
      rcases hPkRem with ⟨hOff64, hSzPos, hSz8, hPrevLeOff, hFit, bk, off, restCps, hLeaf, hRemEq, hPkRest⟩
      rw [resolvePackedInputSlots.go.eq_def] at hGoEq
      simp only [hkLt, ↓reduceDIte] at hGoEq
      change (if sl.offsetBytes % 64 != 0 || prevEnd > sl.offsetBytes || sl.offsetBytes + sl.byteSize > physBytes then _ else _) = _ at hGoEq
      have hBadF : (sl.offsetBytes % 64 != 0 || prevEnd > sl.offsetBytes || sl.offsetBytes + sl.byteSize > physBytes) = false := by
        simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq, decide_eq_false_iff_not]; exact ⟨⟨hOff64, by omega⟩, by omega⟩
      simp only [hBadF, Bool.false_eq_true, ↓reduceIte] at hGoEq
      change (match resolveStageInputLeaf frame prevStageOuts sl.src with | .error _ => _ | .ok _ => _) = _ at hGoEq
      cases hLeafRes : resolveStageInputLeaf frame prevStageOuts sl.src with
      | error e => simp [hLeafRes] at hGoEq
      | ok srcSurf =>
        simp only [hLeafRes] at hGoEq
        by_cases hSrcSz : srcSurf.size * 2 = sl.byteSize
        · change (if (srcSurf.size * 2 != sl.byteSize) = true then _ else _) = _ at hGoEq
          simp only [hSrcSz, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte] at hGoEq
          let op : LlmCopyOp := { dstBssOff := packBssOff + sl.offsetBytes, srcBaseKind := bk, srcOffset := off, byteLen := sl.byteSize }
          have hOpMem : op ∈ slotCopies := hSubCps op (by rw [hRemEq]; exact List.mem_append_right _ List.mem_cons_self)
          have hBkNeZero : (bk == LLM_BASE_ZERO) = false := by
            cases hsrc : sl.src with
            | graphInput gi =>
              rw [hsrc] at hLeaf; rcases hLeaf with ⟨hgi, hEq⟩
              have hv := hInLocs gi hgi
              rw [hEq] at hv
              rcases hv with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rfl
            | stageOutput ss so =>
              rw [hsrc] at hLeaf; rcases hLeaf with ⟨_, _, _, _, _, rfl, _, _⟩; rfl
          have hReadCp : m1.readBytes (llmBssAddr P.L packBssOff + BitVec.ofNat 64 sl.offsetBytes) sl.byteSize = surfaceToBytes srcSurf := by
            have hApp := hApplied op hOpMem
            simp only [op, hBkNeZero, Bool.false_eq_true, ↓reduceIte] at hApp
            rw [llmBssAddr_add, hApp]
            exact llmLeaf_readBytes_eq hInv0 hCurLe hLeaf hLeafRes
          let acc' := writeSurfaceSlice acc (sl.offsetBytes / 2) srcSurf
          refine ih (k + 1) (by omega) (sl.offsetBytes + sl.byteSize) acc' restCps
            (by omega) (by omega) hPkRest
            (fun c hc => hSubCps c (by rw [hRemEq]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hc)))
            (by unfold acc' writeSurfaceSlice; rw [Array.size_ofFn]; exact hAccSz)
            ?_ ?_ hGoEq
          · intro j hj u hju
            have hjLt : j < physBytes / 2 := by omega
            have hAcc'At : acc'.getD j none =
                if sl.offsetBytes / 2 ≤ j ∧ j < sl.offsetBytes / 2 + srcSurf.size then
                  srcSurf.getD (j - sl.offsetBytes / 2) none
                else acc.getD j none := by
              rw [Array.getD_eq_getD_getElem?,
                  Array.getElem?_eq_getElem (by unfold acc' writeSurfaceSlice; rw [Array.size_ofFn, hAccSz]; exact hjLt),
                  Option.getD_some]
              unfold acc' writeSurfaceSlice; rw [Array.getElem_ofFn]
              split
              · rfl
              · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some]; rfl
            rw [hAcc'At] at hju
            by_cases hInSl : sl.offsetBytes / 2 ≤ j ∧ j < sl.offsetBytes / 2 + srcSurf.size
            · simp only [hInSl, and_self, ↓reduceIte] at hju
              have hRawSl := decodeBytesToSurface_getD_of_slice_l (m := m1) (base := llmBssAddr P.L packBssOff)
                (len := physBytes) (off := sl.offsetBytes) (sz := sl.byteSize) (j := j)
                (by omega) (by omega) hFit hInSl.1 (by omega) hReadCp
              rw [hRawSl]
              exact (surfaceRefines_roundTripSurface srcSurf).2 (j - sl.offsetBytes / 2) u hju
            · simp only [hInSl, ↓reduceIte] at hju
              by_cases hPre : j < prevEnd / 2
              · exact hRefLo j hPre u hju
              · have hz := hZeroHi j (by omega) hjLt
                rw [hz, Option.some.injEq] at hju; subst hju
                have hltGap : prevEnd < sl.offsetBytes := by omega
                let gapOp : LlmCopyOp := { dstBssOff := packBssOff + prevEnd, srcBaseKind := LLM_BASE_ZERO, srcOffset := 0, byteLen := sl.offsetBytes - prevEnd }
                have hGapMem : gapOp ∈ slotCopies := hSubCps gapOp (by
                  rw [hRemEq]; apply List.mem_append_left; simp [hltGap, gapOp])
                have hGapApp := hApplied gapOp hGapMem
                simp only [gapOp, beq_self_eq_true, ↓reduceIte] at hGapApp
                exact decodeBytesToSurface_getD_of_zero_l (by omega) hjLt
                  (by rw [llmBssAddr_add]; simpa [Nat.add_assoc, show prevEnd + (2 * j - prevEnd) = 2 * j by omega] using hGapApp (2 * j - prevEnd) (by omega))
                  (by rw [llmBssAddr_add]; simpa [Nat.add_assoc, show prevEnd + (2 * j + 1 - prevEnd) = 2 * j + 1 by omega] using hGapApp (2 * j + 1 - prevEnd) (by omega))
          · intro j hjLo hjHi
            rw [Array.getD_eq_getD_getElem?,
                Array.getElem?_eq_getElem (by unfold acc' writeSurfaceSlice; rw [Array.size_ofFn, hAccSz]; exact hjHi),
                Option.getD_some]
            unfold acc' writeSurfaceSlice; rw [Array.getElem_ofFn]
            simp only [show ¬ (sl.offsetBytes / 2 ≤ j ∧ j < sl.offsetBytes / 2 + srcSurf.size) by omega, ↓reduceIte]
            have hz := hZeroHi j (by omega) hjHi
            rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by omega), Option.getD_some] at hz
            exact hz
        · change (if (srcSurf.size * 2 != sl.byteSize) = true then _ else _) = _ at hGoEq
          simp [hSrcSz] at hGoEq
  exact hGo 0 0 (zeroSurface physBytes) slotCopies (by omega) (Nat.zero_le _)
    (by simpa using hPk) (fun _ h => h) (by unfold zeroSurface; simp) (fun _ h => by omega)
    (fun j _ hj => by
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by unfold zeroSurface; simp [hj]),
          Option.getD_some]; unfold zeroSurface; simp)
    hRes

theorem llmLeaf_bounds_and_disj_pack {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {rawOnnx : ByteArray} {expIn expOut : Array (Nat × Nat × Nat)}
    {graphInLocs : Array (Nat × Nat × Nat)} {dstOffs : List (Nat × Nat)}
    {xOutBssOff startIdx count : Nat} {rd : LlmChunkRodataInfo}
    {B : LlmChunkBound P.L P.progsLen P.progVh rawOnnx expIn expOut graphInLocs dstOffs xOutBssOff startIdx count rd}
    {kvSlotOff s : Nat} (hs : s < B.plan.stages.size)
    (hInLocs : LlmGraphInLocsValid P.L kvSlotOff graphInLocs)
    {leaf : StageInputLeafRef} {bk off sz : Nat}
    (hl : LlmLeafResolved graphInLocs B.plan.stages B.stageOutLocs P.L.bundle.bss.stageScratchOff s leaf bk off sz) :
    (bk = LLM_BASE_BSS ∨ bk = LLM_BASE_KVSLOT) ∧
    llmLeafBssOff kvSlotOff bk off + sz ≤ P.L.seg1MemSz ∧
    (∀ j (hj : j < (B.plan.stages[s]'hs).inputRefs.size) pb sls,
      (B.plan.stages[s]'hs).inputRefs[j]'hj = .packed pb sls →
      BssRangesDisjoint (llmLeafBssOff kvSlotOff bk off) sz
        (P.L.bundle.bss.stageScratchOff + (B.stagePackLocs.getD s #[]).getD j 0) pb) ∧
    BssRangesDisjoint (llmLeafBssOff kvSlotOff bk off) sz
      (P.L.bundle.bss.stageScratchOff + (B.stageOutLocs[s]'(B.hScratchBounds.outSz.symm ▸ hs)).1)
      (B.stageOutLocs[s]'(B.hScratchBounds.outSz.symm ▸ hs)).2 := by
  have hTotLe := llmBss_total_le_seg1MemSz P.L
  have hScrLe := B.hScratchLe
  have hScrKv := llmBss_stageScratch_le_kvBase P.L.bssBounds
  have hKvTot : P.L.bundle.bss.kvBaseOff ≤ P.L.bundle.bss.totalBssUsed := by
    rw [P.L.bssBounds.totalBssUsed_eq]; omega
  have hPkGetD : ∀ j (hj : j < (B.plan.stages[s]'hs).inputRefs.size) pb sls,
      (B.plan.stages[s]'hs).inputRefs[j]'hj = .packed pb sls →
      ∃ hjp : j < (B.stagePackLocs[s]'(B.hScratchBounds.packSz.symm ▸ hs)).size,
        (B.stagePackLocs.getD s #[]).getD j 0 = (B.stagePackLocs[s]'(B.hScratchBounds.packSz.symm ▸ hs))[j]'hjp ∧
        (B.stagePackLocs[s]'(B.hScratchBounds.packSz.symm ▸ hs))[j]'hjp + pb ≤ B.scratchBytes := by
    intro j hj pb sls hEq
    rcases B.hScratchBounds.packMatch s hs with ⟨hPkSz, hPkBnd⟩
    have hjp : j < (B.stagePackLocs[s]'(B.hScratchBounds.packSz.symm ▸ hs)).size := hPkSz.symm ▸ hj
    refine ⟨hjp, ?_, hPkBnd j hj pb sls hEq⟩
    simp only [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (B.hScratchBounds.packSz.symm ▸ hs),
      Option.getD_some, Array.getElem?_eq_getElem hjp]
  have hOutS := B.hScratchBounds.outMatch s hs
  cases leaf with
  | graphInput gi =>
    rcases hl with ⟨hgi, hEq⟩
    have hv := hInLocs gi hgi
    rw [hEq] at hv
    rcases hv with ⟨rfl, hLo, hHi⟩ | ⟨rfl, hLo, hHi⟩
    · refine ⟨Or.inl rfl, by unfold llmLeafBssOff; simp; omega,
        fun j hj pb sls hPkEq => Or.inl (by unfold llmLeafBssOff; simp; omega),
        Or.inl (by unfold llmLeafBssOff; simp; omega)⟩
    · refine ⟨Or.inr rfl, by unfold llmLeafBssOff; simp [LLM_BASE_KVSLOT, LLM_BASE_BSS]; omega,
        fun j hj pb sls hPkEq => by
          rcases hPkGetD j hj pb sls hPkEq with ⟨_, hgd, hle⟩
          rw [hgd]; exact Or.inr (by unfold llmLeafBssOff; simp [LLM_BASE_KVSLOT, LLM_BASE_BSS]; omega),
        Or.inr (by unfold llmLeafBssOff; simp [LLM_BASE_KVSLOT, LLM_BASE_BSS]; omega)⟩
  | stageOutput srcStage srcOut =>
    rcases hl with ⟨hSrcLt, hSrcPlan, hSrcLoc, hSrcOut, hFit, rfl, rfl, rfl⟩
    have hSrcOutM := B.hScratchBounds.outMatch srcStage hSrcPlan
    simp only [List.get_eq_getElem, Array.getElem_toList] at hFit
    refine ⟨Or.inl rfl, by unfold llmLeafBssOff; simp; omega, fun j hj pb sls hPkEq => ?_, ?_⟩
    · rcases hPkGetD j hj pb sls hPkEq with ⟨hjp, hgd, _⟩
      rw [hgd]
      have hDisj := B.hScratchBounds.outDisjPack srcStage hSrcPlan s hs j hj pb sls hPkEq
      unfold llmLeafBssOff; simp only [beq_self_eq_true, ↓reduceIte, List.get_eq_getElem, Array.getElem_toList]
      rcases hDisj with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · have hDisj := B.hScratchBounds.outDisjOut srcStage hSrcPlan s hs (by omega)
      unfold llmLeafBssOff; simp only [beq_self_eq_true, ↓reduceIte, List.get_eq_getElem, Array.getElem_toList]
      rcases hDisj with h1 | h2
      · exact Or.inl (by omega)
      · exact Or.inr (by omega)

/-- Every copy op inside `LlmPackedSlotsMatched` writes within `[packBssOff, packBssOff + physBytes)`,
    has 8-byte-aligned length, valid source, and pairwise disjoint destinations. -/
theorem llmPackedSlots_copies_props {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {rawOnnx : ByteArray} {expIn expOut : Array (Nat × Nat × Nat)}
    {graphInLocs : Array (Nat × Nat × Nat)} {dstOffs : List (Nat × Nat)}
    {xOutBssOff startIdx count : Nat} {rd : LlmChunkRodataInfo}
    {B : LlmChunkBound P.L P.progsLen P.progVh rawOnnx expIn expOut graphInLocs dstOffs xOutBssOff startIdx count rd}
    {kvSlotOff s packBssOff physBytes prevEnd : Nat} {slots : List StageInputSlot} {cps : List LlmCopyOp}
    (_hs : s < B.plan.stages.size)
    (_hInLocs : LlmGraphInLocsValid P.L kvSlotOff graphInLocs)
    (hPhys64 : physBytes % 64 = 0) (hPrev8 : prevEnd % 8 = 0) (hPrevLe : prevEnd ≤ physBytes)
    (hPk : LlmPackedSlotsMatched graphInLocs B.plan.stages B.stageOutLocs P.L.bundle.bss.stageScratchOff
      s packBssOff physBytes prevEnd slots cps) :
    (∀ cp ∈ cps,
      packBssOff + prevEnd ≤ cp.dstBssOff ∧ cp.dstBssOff + cp.byteLen ≤ packBssOff + physBytes ∧
      cp.byteLen % 8 = 0 ∧
      (cp.srcBaseKind = LLM_BASE_ZERO ∨
       ∃ leaf, LlmLeafResolved graphInLocs B.plan.stages B.stageOutLocs P.L.bundle.bss.stageScratchOff s
         leaf cp.srcBaseKind cp.srcOffset cp.byteLen)) ∧
    cps.Pairwise (fun a b => BssRangesDisjoint a.dstBssOff a.byteLen b.dstBssOff b.byteLen) := by
  induction slots generalizing prevEnd cps with
  | nil =>
    simp only [LlmPackedSlotsMatched] at hPk
    by_cases hlt : prevEnd < physBytes
    · simp only [hlt, ↓reduceIte] at hPk; subst hPk
      exact ⟨fun cp hcp => by
        simp only [List.mem_singleton] at hcp; subst hcp
        dsimp only
        exact ⟨Nat.le_refl _, by omega, by omega, Or.inl rfl⟩,
        by simp⟩
    · simp only [hlt, ↓reduceIte] at hPk; subst hPk
      exact ⟨fun _ h => (by cases h), by simp⟩
  | cons sl rest ih =>
    rcases hPk with ⟨hOff64, hSzPos, hSz8, hPrevLeOff, hFit, bk, off, restCps, hLeaf, hCpsEq, hPkRest⟩
    obtain ⟨hRestProps, hRestPw⟩ := ih (prevEnd := sl.offsetBytes + sl.byteSize) (cps := restCps)
      (by omega) (by omega) hPkRest
    let op : LlmCopyOp := { dstBssOff := packBssOff + sl.offsetBytes, srcBaseKind := bk, srcOffset := off, byteLen := sl.byteSize }
    have hOpRestPw : (op :: restCps).Pairwise (fun a b => BssRangesDisjoint a.dstBssOff a.byteLen b.dstBssOff b.byteLen) :=
      List.pairwise_cons.mpr ⟨fun c hc => Or.inl (by have := (hRestProps c hc).1; dsimp only [op]; omega), hRestPw⟩
    rw [hCpsEq]
    by_cases hgap : prevEnd < sl.offsetBytes
    · simp only [hgap, ↓reduceIte, List.cons_append, List.nil_append]
      let gop : LlmCopyOp := { dstBssOff := packBssOff + prevEnd, srcBaseKind := LLM_BASE_ZERO, srcOffset := 0, byteLen := sl.offsetBytes - prevEnd }
      refine ⟨fun c hc => ?_, List.pairwise_cons.mpr ⟨fun c hc => ?_, hOpRestPw⟩⟩
      · rcases List.mem_cons.mp hc with rfl | hc1
        · dsimp only [gop]; exact ⟨Nat.le_refl _, by omega, by omega, Or.inl rfl⟩
        · rcases List.mem_cons.mp hc1 with rfl | hc2
          · dsimp only [op]; exact ⟨by omega, by omega, hSz8, Or.inr ⟨sl.src, hLeaf⟩⟩
          · have hr := hRestProps c hc2
            exact ⟨by omega, hr.2.1, hr.2.2.1, hr.2.2.2⟩
      · rcases List.mem_cons.mp hc with rfl | hc2
        · exact Or.inl (by dsimp only [gop, op]; omega)
        · exact Or.inl (by have := (hRestProps c hc2).1; dsimp only [gop]; omega)
    · simp only [hgap, ↓reduceIte, List.nil_append]
      refine ⟨fun c hc => ?_, hOpRestPw⟩
      rcases List.mem_cons.mp hc with rfl | hc2
      · dsimp only [op]; exact ⟨by omega, by omega, hSz8, Or.inr ⟨sl.src, hLeaf⟩⟩
      · have hr := hRestProps c hc2
        exact ⟨by omega, hr.2.1, hr.2.2.1, hr.2.2.2⟩

/-- Stage-wide pre-copy properties: every copy op in `st.copies` writes within `stageScratch`
    strictly inside its own packed slot (disjoint from all stage outputs, all graph inputs, and
    every other copy op in `st.copies`) with 8-byte-aligned length. -/
theorem llmStage_copies_props {spec buf srv} {P : CompiledLlmPlan spec buf srv}
    {rawOnnx : ByteArray} {expIn expOut : Array (Nat × Nat × Nat)}
    {graphInLocs : Array (Nat × Nat × Nat)} {dstOffs : List (Nat × Nat)}
    {xOutBssOff startIdx count : Nat} {rd : LlmChunkRodataInfo}
    {B : LlmChunkBound P.L P.progsLen P.progVh rawOnnx expIn expOut graphInLocs dstOffs xOutBssOff startIdx count rd}
    {kvSlotOff s : Nat} (hs : s < B.plan.stages.size)
    (hInLocs : LlmGraphInLocsValid P.L kvSlotOff graphInLocs) :
    let st := B.execPlan.steps[s]'(B.hStepsLen.symm ▸ hs)
    (∀ cp ∈ st.copies,
      P.L.bundle.bss.stageScratchOff ≤ cp.dstBssOff ∧
      cp.dstBssOff + cp.byteLen ≤ P.L.bundle.bss.stageScratchOff + B.scratchBytes ∧
      cp.byteLen % 8 = 0 ∧
      (∀ k (hk : k < B.plan.stages.size),
        BssRangesDisjoint cp.dstBssOff cp.byteLen
          (P.L.bundle.bss.stageScratchOff + (B.stageOutLocs[k]'(B.hScratchBounds.outSz.symm ▸ hk)).1)
          (B.stageOutLocs[k]'(B.hScratchBounds.outSz.symm ▸ hk)).2) ∧
      (cp.srcBaseKind = LLM_BASE_ZERO ∨
       ∃ leaf, LlmLeafResolved graphInLocs B.plan.stages B.stageOutLocs P.L.bundle.bss.stageScratchOff s
         leaf cp.srcBaseKind cp.srcOffset cp.byteLen)) ∧
    st.copies.Pairwise (fun a b => BssRangesDisjoint a.dstBssOff a.byteLen b.dstBssOff b.byteLen) := by
  have hStMatch := (B.hStepsMatch s hs).2
  let packLocs := B.stagePackLocs.getD s #[]
  let outLoc := B.stageOutLocs.getD s (0, 0)
  have hAux : ∀ (surfs : List (Bool × Nat)) (inIdx outCount : Nat)
      (bufs : List LlmBufDesc) (copies : List LlmCopyOp),
      LlmStageSurfacesMatched B.constRelOff B.plan.constantsBlob.size graphInLocs B.plan.stages
        B.stageOutLocs packLocs P.L.bundle.bss.stageScratchOff s (P.L.bundle.bss.stageScratchOff + outLoc.1) outLoc.2
        (B.plan.stages[s]'hs).inputRefs surfs inIdx outCount bufs copies →
      (∀ cp ∈ copies,
        ∃ (ji : Nat) (hji : ji < (B.plan.stages[s]'hs).inputRefs.size) (pb : Nat) (sls : Array StageInputSlot),
          inIdx ≤ ji ∧ (B.plan.stages[s]'hs).inputRefs[ji]'hji = .packed pb sls ∧
          P.L.bundle.bss.stageScratchOff + packLocs.getD ji 0 ≤ cp.dstBssOff ∧
          cp.dstBssOff + cp.byteLen ≤ P.L.bundle.bss.stageScratchOff + packLocs.getD ji 0 + pb ∧
          cp.byteLen % 8 = 0 ∧
          (cp.srcBaseKind = LLM_BASE_ZERO ∨
           ∃ leaf, LlmLeafResolved graphInLocs B.plan.stages B.stageOutLocs P.L.bundle.bss.stageScratchOff s
             leaf cp.srcBaseKind cp.srcOffset cp.byteLen)) ∧
      copies.Pairwise (fun a b => BssRangesDisjoint a.dstBssOff a.byteLen b.dstBssOff b.byteLen) := by
    intro surfs
    induction surfs with
    | nil =>
      intro inIdx outCount bufs copies hm
      rcases hm with ⟨_, _, _, rfl⟩
      exact ⟨fun _ h => (by cases h), by simp⟩
    | cons sf rest ih =>
      rcases sf with ⟨isOut, span⟩
      intro inIdx outCount bufs copies hm
      rcases hm with ⟨hSpPos, hSp64, hDir⟩
      cases isOut with
      | true =>
        simp only [↓reduceIte] at hDir
        rcases hDir with ⟨_, _, restBufs, _, hRec⟩
        exact ih _ _ _ _ hRec
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hDir
        rcases hDir with ⟨hIn, hRef⟩
        cases hInRef : (B.plan.stages[s]'hs).inputRefs[inIdx]'hIn with
        | graphInput gi =>
          rw [hInRef] at hRef; rcases hRef with ⟨_, _, _, _, _, hRec⟩
          obtain ⟨hR, hPw⟩ := ih _ _ _ _ hRec
          exact ⟨fun c hc => by rcases hR c hc with ⟨ji, hji, pb, sls, hge, h1, h2, h3, h4, h5⟩; exact ⟨ji, hji, pb, sls, by omega, h1, h2, h3, h4, h5⟩, hPw⟩
        | stageOutput ss so =>
          rw [hInRef] at hRef; rcases hRef with ⟨_, _, _, _, _, hRec⟩
          obtain ⟨hR, hPw⟩ := ih _ _ _ _ hRec
          exact ⟨fun c hc => by rcases hR c hc with ⟨ji, hji, pb, sls, hge, h1, h2, h3, h4, h5⟩; exact ⟨ji, hji, pb, sls, by omega, h1, h2, h3, h4, h5⟩, hPw⟩
        | staticConst o b =>
          rw [hInRef] at hRef; rcases hRef with ⟨_, _, _, _, _, hRec⟩
          obtain ⟨hR, hPw⟩ := ih _ _ _ _ hRec
          exact ⟨fun c hc => by rcases hR c hc with ⟨ji, hji, pb, sls, hge, h1, h2, h3, h4, h5⟩; exact ⟨ji, hji, pb, sls, by omega, h1, h2, h3, h4, h5⟩, hPw⟩
        | packed pb sls =>
          rw [hInRef] at hRef; rcases hRef with ⟨hPbEq, _, sc, rb, rc, hPk, _, rfl, hRec⟩
          obtain ⟨hScP, hScPw⟩ := llmPackedSlots_copies_props hs hInLocs (by omega) (by omega) (Nat.zero_le _) hPk
          obtain ⟨hRcP, hRcPw⟩ := ih _ _ _ _ hRec
          refine ⟨fun c hc => ?_, List.pairwise_append.mpr ⟨hScPw, hRcPw, fun a ha b hb => ?_⟩⟩
          · rcases List.mem_append.mp hc with h1 | h2
            · have hp := hScP c h1
              exact ⟨inIdx, hIn, pb, sls, Nat.le_refl _, hInRef, by omega, by omega, hp.2.2.1, hp.2.2.2⟩
            · rcases hRcP c h2 with ⟨ji, hji, pb', sls', hge, h1, h2, h3, h4, h5⟩
              exact ⟨ji, hji, pb', sls', by omega, h1, h2, h3, h4, h5⟩
          · have haP := hScP a ha
            rcases hRcP b hb with ⟨ji, hji, pb', sls', hge, hEqJ, hbLo, hbHi, _, _⟩
            rcases B.hScratchBounds.packMatch s hs with ⟨hPkSz, _⟩
            have hgd1 : packLocs.getD inIdx 0 = (B.stagePackLocs[s]'(B.hScratchBounds.packSz.symm ▸ hs))[inIdx]'(hPkSz.symm ▸ hIn) := by
              simp only [packLocs, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (B.hScratchBounds.packSz.symm ▸ hs),
                Option.getD_some, Array.getElem?_eq_getElem (hPkSz.symm ▸ hIn)]
            have hgd2 : packLocs.getD ji 0 = (B.stagePackLocs[s]'(B.hScratchBounds.packSz.symm ▸ hs))[ji]'(hPkSz.symm ▸ hji) := by
              simp only [packLocs, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (B.hScratchBounds.packSz.symm ▸ hs),
                Option.getD_some, Array.getElem?_eq_getElem (hPkSz.symm ▸ hji)]
            have hDisj := B.hScratchBounds.packDisjPack s hs inIdx hIn pb sls ji hji pb' sls' (by omega) hInRef hEqJ
            rw [hgd1] at haP; rw [hgd2] at hbLo hbHi
            rcases hDisj with h1 | h2
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)
  obtain ⟨hAll, hPw⟩ := hAux _ 0 0 _ _ hStMatch
  refine ⟨fun cp hcp => ?_, hPw⟩
  rcases hAll cp hcp with ⟨ji, hji, pb, sls, _, hEqJ, hLo, hHi, hMod8, hSrc⟩
  rcases B.hScratchBounds.packMatch s hs with ⟨hPkSz, hPkBnd⟩
  have hgd : packLocs.getD ji 0 = (B.stagePackLocs[s]'(B.hScratchBounds.packSz.symm ▸ hs))[ji]'(hPkSz.symm ▸ hji) := by
    simp only [packLocs, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (B.hScratchBounds.packSz.symm ▸ hs),
      Option.getD_some, Array.getElem?_eq_getElem (hPkSz.symm ▸ hji)]
  have hBnd := hPkBnd ji hji pb sls hEqJ
  rw [hgd] at hLo hHi
  refine ⟨by omega, by omega, hMod8, fun k hk => ?_, hSrc⟩
  have hDisj := B.hScratchBounds.outDisjPack k hk s hs ji hji pb sls hEqJ
  rcases hDisj with h1 | h2
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)
end Vane.Proofs.Elf.LlmExecBridge
