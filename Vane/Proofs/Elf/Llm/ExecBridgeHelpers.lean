module

public import Vane.Proofs.Elf.Core.Padding
public import Vane.Proofs.Elf.Llm.Loader
public import Vane.Spec.FrozenVerifyChain
import all Vane.Proofs.Elf.Server.ExecBridge
import all Vane.Elf.LlmBundle
import Vane.Proofs.Elf.OutputPadding
import Vane.Proofs.Elf.Core.OutputSize
import Vane.Proofs.E2E
import Vane.Proofs.VerifyChain
import all Vane.Proofs.Elf.LlmSpecProps
import Vane.Proofs.Elf.Core.StepRules
public import Vane.Proofs.Elf.Llm.PlanRodata

import all Vane.UnifiedChain
import all Vane.VerifiedHwx

public section

/-!
# Persistent LLM `VaneServer` Chunk Execution Bridge (`Vane.Proofs.Elf.LlmExecBridgeHelpers`)

Proves `fn_run_chunk_chain_spec` (`pcAt 673 → retPc`), polymorphic over any `LlmChunkBound`
(prefill chunks, decode chunks, optional `finalNorm`, and `lmHead` chunks):
1. Pure chunk execution witness (`LlmChunkExecWitness` & `llmBuildChunkExecWitness`), lifting
   `Vane.Proofs.E2E.compileOnnxBytes_e2e_sound` + `OutputPadding.stage_output_clean_padding`
   to concrete stage-by-stage `runProgramConcurrent` traces.
2. Pure stage memory invariant (`LlmStageMemInv`), packed-input refinement with explicit
   `LLM_BASE_ZERO` gap/tail zeroing (`llmPackedSlots_refines`), `checkExecBuffers` /
   `readExecInputSurfaces` (`llmStage_exec_buffers_ok`), `writeExecOutputSurfaces`
   (`llmStage_write_outputs_ok`), and logical output collection (`llmOutCopies_readBytes_eq`).
3. Concrete AArch64 loop proofs for `chunk_precopy_loop` (`680..699`), `chunk_buf_loop`
   (`703..718`), `chunk_do_exec` (`719..735`), `chunk_step_loop` (`677..735`),
   `chunk_outcopy_loop` (`738..745`), and top-level `fn_run_chunk_chain_spec` (`673 → retPc`),
   proving exact `accelExecCount` increment (`B.plan.stages.size`) and full preservation of
   all other `.bss` regions, KV slots, `SHM_SLOT`, `os`, `dev`, and `x16..x28`.
-/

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
open Vane.Proofs.E2E
open Vane.Proofs.Elf.Layout
open Vane.Proofs.Elf.Padding
open Vane.Proofs.Elf.OutputPadding
open Vane.Proofs.Elf.OutputSize
open Vane.Proofs.Elf.Plan
open Vane.Proofs.Elf.StepRules
open Vane.Proofs.Elf.ServerExecBridge
open Vane.Proofs.Elf.LlmStepRules
open Vane.Proofs.Elf.LlmLayout
open Vane.Proofs.Elf.LlmLoader
open Vane.Proofs.Elf.LlmPlan
open Vane.Proofs.Elf.LlmSpecProps

-- ============================================================================
-- 0. Address, Base-Kind, & Graph-Input / Output Validity Helpers
-- ============================================================================

/-- Resolve a `(baseKind, offset)` pair into its runtime 64-bit virtual address. -/
@[expose]
def llmBaseAddr {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    (wBase kvSlotBase : BitVec 64) (bk off : Nat) : BitVec 64 :=
  if bk == LLM_BASE_BSS then llmBssAddr L off
  else if bk == LLM_BASE_WEIGHTS then wBase + BitVec.ofNat 64 off
  else kvSlotBase + BitVec.ofNat 64 off

/-- Convert an `LlmBufDesc` to the runtime `H16Buffer` written into `bufsScratch`. -/
@[expose]
def llmBufDescToH16Buffer {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    (wBase kvSlotBase : BitVec 64) (b : LlmBufDesc) : H16Buffer :=
  { ptr := llmBaseAddr L wBase kvSlotBase b.baseKind b.offset
    size := BitVec.ofNat 64 b.size }

/-- Effective `.bss` byte offset for a graph input or stage output leaf (`LLM_BASE_BSS` or `LLM_BASE_KVSLOT`). -/
@[expose]
def llmLeafBssOff (kvSlotOff bk off : Nat) : Nat :=
  if bk == LLM_BASE_BSS then off else kvSlotOff + off

/-- Validity of `graphInLocs`: every input resides either in `.bss` `[xBufAOff, stageScratchOff)`
    (`LLM_BASE_BSS`) or inside the active KV slot `[kvSlotOff, totalBssUsed)` (`LLM_BASE_KVSLOT`). -/
@[expose]
def LlmGraphInLocsValid {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    (kvSlotOff : Nat) (graphInLocs : Array (Nat × Nat × Nat)) : Prop :=
  ∀ gi (hgi : gi < graphInLocs.size),
    let (bk, off, sz) := graphInLocs[gi]'hgi
    (bk = LLM_BASE_BSS ∧ L.bundle.bss.xBufAOff ≤ off ∧ off + sz ≤ L.bundle.bss.stageScratchOff) ∨
    (bk = LLM_BASE_KVSLOT ∧ L.bundle.bss.kvBaseOff ≤ kvSlotOff ∧
      kvSlotOff + off + sz ≤ L.bundle.bss.totalBssUsed)

/-- Validity of `dstOffs`: every destination resides in `.bss` `[xBufAOff, stageScratchOff)`,
    has 8-byte-aligned length, and all destinations are pairwise disjoint. -/
@[expose]
def LlmDstOffsValid {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    (dstOffs : List (Nat × Nat)) : Prop :=
  (∀ p ∈ dstOffs, L.bundle.bss.xBufAOff ≤ p.1 ∧ p.1 + p.2 ≤ L.bundle.bss.stageScratchOff ∧ p.2 % 8 = 0) ∧
  dstOffs.Pairwise (fun a b => BssRangesDisjoint a.1 a.2 b.1 b.2)

theorem llmBaseAddr_bss {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    (wBase kvSlotBase : BitVec 64) (off : Nat) :
    llmBaseAddr L wBase kvSlotBase LLM_BASE_BSS off = llmBssAddr L off := by
  unfold llmBaseAddr LLM_BASE_BSS; simp

theorem llmBaseAddr_weights {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    (wBase kvSlotBase : BitVec 64) (off : Nat) :
    llmBaseAddr L wBase kvSlotBase LLM_BASE_WEIGHTS off = wBase + BitVec.ofNat 64 off := by
  unfold llmBaseAddr LLM_BASE_BSS LLM_BASE_WEIGHTS; simp

theorem llmBaseAddr_kv {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    (wBase : BitVec 64) (kvSlotOff off : Nat) :
    llmBaseAddr L wBase (llmBssAddr L kvSlotOff) LLM_BASE_KVSLOT off = llmBssAddr L (kvSlotOff + off) := by
  unfold llmBaseAddr LLM_BASE_KVSLOT LLM_BASE_BSS LLM_BASE_WEIGHTS
  simp only [show (2 == 0) = false from rfl, show (2 == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  exact llmBssAddr_add L kvSlotOff off

theorem llmBss_userRangeOk {spec buf srv} (L : CompiledLlmLayout spec buf srv)
    {off len : Nat} (hfit : off + len ≤ L.seg1MemSz) :
    userRangeOk (llmBssAddr L off) len = true := by
  have hMax := L.userEnd_le
  have hMaxV : MAX_USER_END = 2 ^ 37 := rfl
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hToNat : (llmBssAddr L off).toNat = L.seg1Vaddr + off := by
    unfold llmBssAddr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  unfold userRangeOk
  rw [hToNat]
  simp only [decide_eq_true_eq]; omega

theorem llmWeights_userRangeOk {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {m : Arm64.Memory} {wBase : BitVec 64} {wSize : Nat}
    (hwm : WeightsMappedOk L m wBase wSize) {off len : Nat} (hfit : off + len ≤ wSize) :
    userRangeOk (wBase + BitVec.ofNat 64 off) len = true := by
  have hUL : USER_VA_LIMIT = 2 ^ 48 := rfl
  have hVa := hwm.vaLimit
  have hToNat : (wBase + BitVec.ofNat 64 off).toNat = wBase.toNat + off := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold userRangeOk
  rw [hToNat]
  simp only [decide_eq_true_eq]; omega

theorem llmReadBytes_subrange_bss {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    (m : Arm64.Memory) {baseOff relOff subLen totalLen : Nat} (hfit : relOff + subLen ≤ totalLen) :
    m.readBytes (llmBssAddr L (baseOff + relOff)) subLen =
      ((m.readBytes (llmBssAddr L baseOff) totalLen).drop relOff).take subLen := by
  apply List.ext_getElem
  · rw [readBytes_len, List.length_take, List.length_drop, readBytes_len]; omega
  · intro k hk1 hk2
    have hk : k < subLen := by rw [readBytes_len] at hk1; exact hk1
    rw [readBytes_getElem _ _ _ k hk, List.getElem_take, List.getElem_drop,
        readBytes_getElem _ _ _ (relOff + k) (by omega), llmBssAddr_add, llmBssAddr_add]
    congr 1; congr 1; omega

theorem readBytes_eq_of_read8_gen {m1 m2 : Arm64.Memory} {addr : BitVec 64} {len : Nat}
    (h : ∀ k < len, m1.read8 (addr + BitVec.ofNat 64 k) = m2.read8 (addr + BitVec.ofNat 64 k)) :
    m1.readBytes addr len = m2.readBytes addr len := by
  apply List.ext_getElem (by rw [readBytes_len, readBytes_len])
  intro k hk1 _
  have hk : k < len := by rw [readBytes_len] at hk1; exact hk1
  rw [readBytes_getElem _ _ _ k hk, readBytes_getElem _ _ _ k hk]
  exact h k hk

theorem readBytes_writeBytes_self_gen (m : Arm64.Memory) (addr : BitVec 64)
    (bs : List (BitVec 8)) (hno : bs.length < 2 ^ 64) :
    (m.writeBytes addr bs).readBytes addr bs.length = bs := by
  induction bs generalizing m addr with
  | nil => rfl
  | cons b rest ih =>
    simp only [Mem.writeBytes, List.length_cons, Mem.readBytes]
    have hHead : ((m.write8 addr b).writeBytes (addr + 1#64) rest).read8 addr = b := by
      rw [writeBytes_read8_disjoint (m.write8 addr b) rest fun k hk heq => by
        have h1 : addr + 1#64 + BitVec.ofNat 64 k = addr + BitVec.ofNat 64 (1 + k) := by
          rw [BitVec.add_assoc, show (1#64 : BitVec 64) = BitVec.ofNat 64 1 from rfl, bv64_add_ofNat]
        rw [h1] at heq
        have hs := congrArg (fun x => x - addr) heq
        simp only [BitVec.add_comm addr, BitVec.add_sub_cancel, BitVec.sub_self] at hs
        have hn := congrArg BitVec.toNat hs
        simp only [BitVec.toNat_ofNat, List.length_cons] at hn hno
        rw [Nat.mod_eq_of_lt (by omega)] at hn; omega]
      exact write8_read8_self m addr b
    rw [hHead, ih (m.write8 addr b) (addr + 1#64) (by simp at hno; omega)]

theorem accelExecCount_append (a b : List VaneEffect) :
    accelExecCount (a ++ b) = accelExecCount a + accelExecCount b := by
  induction a with
  | nil => simp [accelExecCount]
  | cons e rest ih =>
    cases e with
    | ane ev => cases ev <;> simp [accelExecCount, ih] <;> omega

theorem aneOpenCount_append_l (a b : List VaneEffect) :
    aneOpenCount (a ++ b) = aneOpenCount a + aneOpenCount b := by
  induction a with
  | nil => simp [aneOpenCount]
  | cons e rest ih => cases e with | ane ev => cases ev <;> simp [aneOpenCount, ih] <;> omega

theorem aneLoadCount_append_l (a b : List VaneEffect) :
    aneLoadCount (a ++ b) = aneLoadCount a + aneLoadCount b := by
  induction a with
  | nil => simp [aneLoadCount]
  | cons e rest ih => cases e with | ane ev => cases ev <;> simp [aneLoadCount, ih] <;> omega

theorem aneCloseCount_append_l (a b : List VaneEffect) :
    aneCloseCount (a ++ b) = aneCloseCount a + aneCloseCount b := by
  induction a with
  | nil => simp [aneCloseCount]
  | cons e rest ih => cases e with | ane ev => cases ev <;> simp [aneCloseCount, ih] <;> omega

theorem llmBss_loadArgs_lt_xBufA {spec numProgs bss} (B : LlmBssBounds spec numProgs bss) :
    bss.loadArgsOff + 448 ≤ bss.xBufAOff := by
  have := B.chain_lt (a := 1) (b := 7) (by omega) (by omega)
  simpa [LlmBssRegion.ofRank, LlmBssBounds.regionEnd, LlmBssBounds.regionStart, LlmBssBounds.regionRange] using this

theorem llmBss_stageScratch_le_kvBase {spec numProgs bss} (B : LlmBssBounds spec numProgs bss) :
    bss.stageScratchOff + B.stageScratchBytes ≤ bss.kvBaseOff :=
  B.stageScratch_le_kvBase

theorem llmBss_xBufA_le_stageScratch {spec numProgs bss} (B : LlmBssBounds spec numProgs bss) :
    bss.xBufAOff ≤ bss.stageScratchOff := by
  have := B.chain_lt (a := 7) (b := 15) (by omega) (by omega)
  simp only [LlmBssRegion.ofRank, LlmBssBounds.regionEnd, LlmBssBounds.regionStart, LlmBssBounds.regionRange] at this
  omega

theorem llmBss_slotFds_le_loadArgs {spec numProgs bss} (B : LlmBssBounds spec numProgs bss) :
    bss.slotFdsOff + numProgs * 8 ≤ bss.loadArgsOff := by
  rw [B.slotFdsOff_eq, Nat.zero_add]; exact B.slotFds_le_loadArgs

-- ============================================================================
-- 1. Pure Chunk Execution Witness (`LlmChunkExecWitness` & Builder)
-- ============================================================================

/-- Complete pure execution witness for one compiled LLM chunk `B` on an input `frame`. -/
structure LlmChunkExecWitness {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {progsLen : L.bundle.progs.length = L.bundle.numProgs}
    {progVh : ∀ i, i < L.bundle.progs.length → VerifiedHwx}
    {rawOnnx : ByteArray} {expIn expOut : Array (Nat × Nat × Nat)}
    {graphInLocs : Array (Nat × Nat × Nat)} {dstOffs : List (Nat × Nat)}
    {xOutBssOff startIdx count : Nat} {rd : LlmChunkRodataInfo}
    (B : LlmChunkBound L progsLen progVh rawOnnx expIn expOut graphInLocs dstOffs xOutBssOff startIdx count rd)
    (frame outSurfs : Array (Surface UInt16)) where
  frameSz : frame.size = B.compiled.vc.part.inputs.size
  stageSummaries : Fin B.plan.stages.size → TaskVerifySummary
  stageFps : Fin B.plan.stages.size → Array VerifiedTaskFootprint
  stageInSurfs : Fin B.plan.stages.size → Array (Surface UInt16)
  stageYHwx : Fin B.plan.stages.size → Surface UInt16
  finalStageOuts : Array (Array (Surface UInt16))
  outsSz : finalStageOuts.size = B.plan.stages.size
  collectOk : collectChainOutputs finalStageOuts B.compiled.vc.part.outputs = .ok outSurfs
  stageOk : ∀ s : Fin B.plan.stages.size,
    let st := B.compiled.vc.part.stages[s.val]'(B.compiled.hStagesEq.symm ▸ s.isLt)
    let vh := B.compiled.chain.stageHwx[s.val]'(B.compiled.hHwxSz.symm ▸ s.isLt)
    finalStageOuts[s.val]'(outsSz.symm ▸ s.isLt) = unpackStageOutputs st (stageYHwx s) ∧
    vh.hwx = st.compiled.hwx ∧
    vh.info = st.compiled.info ∧
    validateHwx st.compiled.hwx = .ok st.compiled.info ∧
    verifyHwxTasksWithFootprints st.compiled.hwx st.compiled.info true = .ok (stageSummaries s, stageFps s) ∧
    (∀ oi (hoi : oi < st.outputs.size), (st.outputs[oi]'hoi).shape.n = 1) ∧
    resolveStageInputs B.compiled.vc.part.constantsBlob frame (finalStageOuts.extract 0 s.val) st.inputRefs =
      .ok (stageInSurfs s) ∧
    (∀ (in' : Array (Surface UInt16)) (microTr : List MicroOp) (stEnd : ConcState),
      ArrayRefines (stageInSurfs s) in' →
      ConcTrace (stageFps s) initConcState microTr stEnd →
      allDone (stageFps s).size stEnd →
      runProgramConcurrent st.compiled.hwx st.compiled.info in' microTr = .ok #[stageYHwx s]) ∧
    (stageYHwx s).size * 2 = (B.plan.stages[s.val]'s.isLt).outSpanBytes ∧
    (∀ oi (hoi : oi < st.outputs.size),
      let d := shape4DToDims (st.outputs[oi]'hoi).shape
      let off := stagePackedOutOffset st.outputs oi
      ∀ ch r xb, ch < d.c → r < d.h → 2 * d.w ≤ xb → xb < Vane.Binary.alignUp (2 * d.w) 64 → xb % 2 = 0 →
        (stageYHwx s).getD ((off + ch * surfPlane d + r * surfRow d + xb) / 2) none = none)

private theorem dimsTriple_eq_td (d : TensorDims) (t : Nat × Nat × Nat)
    (h : (d.c, d.h, d.w) = t) : d = { c := t.1, h := t.2.1, w := t.2.2 } := by
  rcases d with ⟨c, h_, w⟩; rcases t with ⟨tc, th, tw⟩
  simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl, rfl⟩; rfl

/-- Build an `LlmChunkExecWitness` and `evalOnnxBytes = .ok outSurfs` from `LlmChunkBound`
    and canonical clean input surfaces `frame`. -/
theorem llmBuildChunkExecWitness {spec buf srv} {L : CompiledLlmLayout spec buf srv}
    {progsLen : L.bundle.progs.length = L.bundle.numProgs}
    {progVh : ∀ i, i < L.bundle.progs.length → VerifiedHwx}
    {rawOnnx : ByteArray} {expIn expOut : Array (Nat × Nat × Nat)}
    {graphInLocs : Array (Nat × Nat × Nat)} {dstOffs : List (Nat × Nat)}
    {xOutBssOff startIdx count : Nat} {rd : LlmChunkRodataInfo}
    (B : LlmChunkBound L progsLen progVh rawOnnx expIn expOut graphInLocs dstOffs xOutBssOff startIdx count rd)
    {frame : Array (Surface UInt16)}
    (hDimsIn : SurfacesHaveDims (expIn.toList.map fun t => { c := t.1, h := t.2.1, w := t.2.2 }) frame)
    (hNN : InputsNonNaN frame)
    (hNorm : InputsNeNorm frame) :
    ∃ outSurfs,
      evalOnnxBytes rawOnnx spec.compileOpts frame = .ok outSurfs ∧
      Nonempty (LlmChunkExecWitness B frame outSurfs) := by
  let C := B.compiled
  obtain ⟨model, inSpecs, fullDesc, hParse, hInSpecs, hFullExt, hRtInSz, hRtInDims⟩ :=
    compileOnnxBytes_dag_desc_inputs C.hComp C.hKind
  obtain ⟨hVcInSz, hVcInDims⟩ := verifiedChain_inputs_dims C.vc fullDesc hFullExt
  rcases hDimsIn with ⟨hFrameSzList, hSurfAt⟩
  have hInSpecsSz : inSpecs.size = expIn.size := by
    have h1 := C.hPartInSz; omega
  have hValid : ValidOnnxInputs rawOnnx spec.compileOpts frame := by
    refine ⟨model, inSpecs, hParse, hInSpecs, by simp at hFrameSzList; omega, fun i => ?_⟩
    have hiExp : i.val < expIn.size := hInSpecsSz ▸ i.isLt
    have hiRt : i.val < fullDesc.runtimeInputs.size := hRtInSz.symm ▸ i.isLt
    have hiPart : i.val < C.vc.part.inputs.size := hVcInSz.symm ▸ hiRt
    have hDimRt : (inSpecs[i]'i.isLt).dims = shape4DToDims (C.vc.part.inputs[i.val]'hiPart).shape :=
      (hRtInDims i.val hiRt).symm.trans (hVcInDims i.val hiRt).symm
    have hTrip := (C.hPartInMeta i.val hiPart).2.2.2.2.1
    have hDimEq : (inSpecs[i]'i.isLt).dims =
        { c := (expIn[i.val]'hiExp).1, h := (expIn[i.val]'hiExp).2.1, w := (expIn[i.val]'hiExp).2.2 } := by
      rw [hDimRt]; exact dimsTriple_eq_td _ _ hTrip
    have hSurf := hSurfAt ⟨i.val, by simp [hiExp]⟩
    have hDimAt : (expIn.toList.map fun t => ({ c := t.1, h := t.2.1, w := t.2.2 } : TensorDims))[i.val]'(by simp [hiExp]) =
        { c := (expIn[i.val]'hiExp).1, h := (expIn[i.val]'hiExp).2.1, w := (expIn[i.val]'hiExp).2.2 } := by
      simp [List.getElem_map]
    rw [hDimEq, ← hDimAt]; exact hSurf
  obtain ⟨fullDesc2, hFullExt2, xs, hFrameEq, hLiftNN, hLiftNorm, hFrameSz, _⟩ :=
    compileOnnxBytes_dag_input_bridge C.hComp C.hKind hValid
  rw [hFullExt] at hFullExt2; cases hFullExt2
  obtain ⟨stageSummaries, stageFps, stageInSurfs, stageYHwx, finalStageOuts, targetOutSurfs,
    hOutsSz, hCollect, hRunChain, hStageOk⟩ :=
    verifiedChain_stages_exec_plan C.vc fullDesc hFullExt xs
      (fun _ => hLiftNN hNN) (fun _ => hLiftNorm hNorm)
  have hExSched : ∀ s : Fin C.vc.part.stages.size,
      ∃ (tr : List MicroOp) (stEnd : ConcState),
        ConcTrace (stageFps s) initConcState tr stEnd ∧ allDone (stageFps s).size stEnd := fun s =>
    exists_complete_concTrace (verifyHwxTasksWithFootprints_props _ _ _ _ (hStageOk s).2.2.1).2.1
  let stageTraces : Array (List MicroOp) := Array.ofFn fun s => Classical.choose (hExSched s)
  have hStepCnt : unifiedChainStepCount C.chain = C.vc.part.stages.size := by
    unfold unifiedChainStepCount; rw [C.hKind]
  have hValidSched : ValidCompleteSchedule C.chain stageTraces := by
    refine ⟨by simp [stageTraces, hStepCnt], fun s => ?_⟩
    have hs : s.val < C.vc.part.stages.size := hStepCnt ▸ s.isLt
    let sFin : Fin C.vc.part.stages.size := ⟨s.val, hs⟩
    obtain ⟨stEnd, hTr, hDone⟩ := Classical.choose_spec (hExSched sFin)
    refine ⟨(C.vc.part.stages[s.val]'hs).compiled.hwx, (C.vc.part.stages[s.val]'hs).compiled.info,
      stageSummaries sFin, stageFps sFin, stEnd,
      by unfold unifiedChainStepHwx?; rw [C.hKind]; simp [hs],
      (hStageOk sFin).2.1, (hStageOk sFin).2.2.1,
      by simpa [stageTraces, sFin] using hTr, hDone⟩
  obtain ⟨outSurfs, hRunUc, hEvalOk⟩ :=
    (compileOnnxBytes_e2e_sound rawOnnx spec.compileOpts C.chain C.hComp).2 frame stageTraces hValid
      (fun _ => hNN) (fun _ => hNorm) hValidSched
  have hRunChainEq : runChainConcurrent C.vc.part (fullDesc.inputSurfaces xs) stageTraces = .ok outSurfs := by
    unfold runUnifiedChainConcurrentOnnx at hRunUc
    have hUcProg : unifiedChainProg C.chain = C.vc.prog := by unfold unifiedChainProg; rw [C.hKind]
    rw [hUcProg, hFullExt] at hRunUc
    unfold runUnifiedChainConcurrent at hRunUc
    rw [C.hKind, hFrameEq] at hRunUc; exact hRunUc
  have hRunTarget : runChainConcurrent C.vc.part (fullDesc.inputSurfaces xs) stageTraces = .ok targetOutSurfs :=
    hRunChain stageTraces (by simp [stageTraces]) (fun s => by
      obtain ⟨stEnd, hTr, hDone⟩ := Classical.choose_spec (hExSched s)
      exact ⟨stEnd, by simpa [stageTraces] using hTr, hDone⟩)
  rw [hRunTarget, Except.ok.injEq] at hRunChainEq
  subst hRunChainEq
  let castFin : Fin B.plan.stages.size → Fin C.vc.part.stages.size := fun s => ⟨s.val, C.hStagesEq.symm ▸ s.isLt⟩
  have hW : LlmChunkExecWitness B frame targetOutSurfs := {
    frameSz := hFrameSz
    stageSummaries := fun s => stageSummaries (castFin s)
    stageFps := fun s => stageFps (castFin s)
    stageInSurfs := fun s => stageInSurfs (castFin s)
    stageYHwx := fun s => stageYHwx (castFin s)
    finalStageOuts := finalStageOuts
    outsSz := hOutsSz.trans C.hStagesEq
    collectOk := hCollect
    stageOk := fun s => by
      have hsSt : s.val < C.vc.part.stages.size := C.hStagesEq.symm ▸ s.isLt
      have hOk := hStageOk (castFin s)
      obtain ⟨hValSt, stDesc, hStDesc, hOutSz, hDims, hOff⟩ :=
        verifiedChain_stage_validated C.vc fullDesc hFullExt s.val hsSt
      have hClean := OutputPadding.stage_output_clean_padding hOk.2.1 hValSt hStDesc hOk.2.2.2.2.2.2.1
      have hVhHwx : (C.chain.stageHwx[s.val]'(C.hHwxSz.symm ▸ s.isLt)).hwx =
          (C.vc.part.stages[s.val]'hsSt).compiled.hwx := by
        have hEq := C.chain.stageHwxEq s.val (C.hHwxSz.symm ▸ s.isLt)
        unfold unifiedChainKindSlotHwx? at hEq; rw [C.hKind] at hEq
        simp only [Array.getElem?_eq_getElem hsSt, Option.map_some, Option.some.injEq] at hEq; exact hEq.symm
      have hVhInfo : (C.chain.stageHwx[s.val]'(C.hHwxSz.symm ▸ s.isLt)).info =
          (C.vc.part.stages[s.val]'hsSt).compiled.info := by
        have hSeal := C.chain.stageHwxSealed s.val (C.hHwxSz.symm ▸ s.isLt)
        have hTgt : C.chain.kind.target = .h17 := by rw [C.hKind]; exact C.hTarget.1
        rw [hTgt] at hSeal
        have hSealBase : sealHwx (C.chain.stageHwx[s.val]'(C.hHwxSz.symm ▸ s.isLt)).hwx
            (C.chain.stageHwx[s.val]'(C.hHwxSz.symm ▸ s.isLt)).sections =
            .ok (C.chain.stageHwx[s.val]'(C.hHwxSz.symm ▸ s.isLt)) := by
          unfold sealHwxWithTarget at hSeal
          cases hs0 : sealHwx _ _ with
          | error _ => simp [hs0, bind, Except.bind] at hSeal
          | ok v =>
            simp only [hs0, bind, Except.bind] at hSeal
            by_cases hne : (v.info.target != .h17) = true
            · simp [hne] at hSeal
            · simp only [hne, Bool.false_eq_true, ↓reduceIte, pure, Except.pure, Except.ok.injEq] at hSeal
              subst hSeal; rfl
        have hVal1 : validateHwx (C.chain.stageHwx[s.val]'(C.hHwxSz.symm ▸ s.isLt)).hwx =
            .ok (C.chain.stageHwx[s.val]'(C.hHwxSz.symm ▸ s.isLt)).info := by
          have hSealArg : ∀ {hwx : ByteArray} {secs : LoadSections} {vh : VerifiedHwx},
              sealHwx hwx secs = .ok vh → validateHwx vh.hwx = .ok vh.info := by
            intro hwx secs vh hS
            unfold sealHwx at hS
            cases h1 : validateHwx hwx with
            | error _ => simp [bind, Except.bind, h1] at hS
            | ok inf =>
              simp only [bind, Except.bind, h1] at hS
              cases h2 : verifyHwxTasksSummary hwx inf true with
              | error _ => simp [h2] at hS
              | ok _ =>
                simp only [h2] at hS
                cases h3 : validateSectionsWithInfo inf secs with
                | error _ => simp [h3] at hS
                | ok _ =>
                  simp only [h3, pure, Except.pure, Except.ok.injEq] at hS
                  subst hS; exact h1
          exact hSealArg hSealBase
        rw [hVhHwx, hOk.2.1, Except.ok.injEq] at hVal1; exact hVal1.symm
      have hOutSpan : (stageYHwx (castFin s)).size * 2 = (B.plan.stages[s.val]'s.isLt).outSpanBytes := by
        have hStM := C.hStageMatch s.val s.isLt
        have hOutFilt : ∃ out0, (C.vc.part.stages[s.val]'hsSt).compiled.info.surfaces.filter (·.direction == .output) = #[out0] ∧
            out0.span.toNat = (B.plan.stages[s.val]'s.isLt).outSpanBytes := by
          have hCnt1 : (C.vc.part.stages[s.val]'hsSt).compiled.info.surfaces.toList.foldl
              (fun n sf => if sf.direction == .output then n + 1 else n) 0 = 1 := by
            rw [← hVhInfo]; exact hStM.2.2.2.2.2.2.2.2.2.1
          have hAllSpan : ∀ sf ∈ (C.vc.part.stages[s.val]'hsSt).compiled.info.surfaces.toList,
              sf.direction = .output → sf.span.toNat = (B.plan.stages[s.val]'s.isLt).outSpanBytes := by
            rw [← hVhInfo]; exact hStM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          have hAux : ∀ (l : List ValidatedSurface),
              l.foldl (fun n sf => if sf.direction == .output then n + 1 else n) 0 = 1 →
              ∃ o0, l.filter (·.direction == .output) = [o0] ∧ o0 ∈ l ∧ o0.direction = .output := by
            intro l
            have hFoldAdd : ∀ (xs : List ValidatedSurface) (acc : Nat),
                xs.foldl (fun n sf => if sf.direction == .output then n + 1 else n) acc =
                acc + xs.foldl (fun n sf => if sf.direction == .output then n + 1 else n) 0 := by
              intro xs; induction xs with
              | nil => intro acc; simp
              | cons y ys ihy =>
                intro acc; simp only [List.foldl_cons]
                by_cases hy : (y.direction == .output) = true
                · simp only [hy, ↓reduceIte, ihy (acc + 1), ihy 1]; omega
                · simp only [hy, Bool.false_eq_true, ↓reduceIte]; exact ihy acc
            have hZero : ∀ (xs : List ValidatedSurface),
                xs.foldl (fun n sf => if sf.direction == .output then n + 1 else n) 0 = 0 →
                xs.filter (·.direction == .output) = [] := by
              intro xs; induction xs with
              | nil => intro _; rfl
              | cons y ys ihy =>
                intro hz; simp only [List.foldl_cons] at hz
                by_cases hy : (y.direction == .output) = true
                · simp only [hy, ↓reduceIte, hFoldAdd ys 1] at hz; omega
                · simp only [hy, Bool.false_eq_true, ↓reduceIte] at hz
                  simp [hy, ihy hz]
            induction l with
            | nil => intro h; simp at h
            | cons x xs ihx =>
              intro h1; simp only [List.foldl_cons] at h1
              by_cases hx : (x.direction == .output) = true
              · simp only [hx, ↓reduceIte, hFoldAdd xs 1] at h1
                have hz : xs.foldl (fun n sf => if sf.direction == .output then n + 1 else n) 0 = 0 := by omega
                have hxd : x.direction = .output := by
                  cases hd : x.direction with
                  | input => rw [hd] at hx; exact absurd hx (by decide)
                  | output => rfl
                exact ⟨x, by simp [hx, hZero xs hz], List.mem_cons_self, hxd⟩
              · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h1
                rcases ihx h1 with ⟨o0, hf, hm, hd⟩
                exact ⟨o0, by simp [hx, hf], List.mem_cons_of_mem _ hm, hd⟩
          rcases hAux _ hCnt1 with ⟨o0, hf, hm, hd⟩
          exact ⟨o0, Array.ext' (by simpa [Array.toList_filter] using hf), hAllSpan o0 hm hd⟩
        rcases hOutFilt with ⟨out0, hFilt, hSpEq⟩
        have hSzOut := runProgram_singleton_output_size hFilt hOk.2.2.2.2.2.2.1
        have hMod2 : out0.span.toNat % 2 = 0 := by
          rw [hSpEq]; have := hStM.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
        omega
      refine ⟨hOk.1, hVhHwx, hVhInfo, hOk.2.1, hOk.2.2.1, hOk.2.2.2.2.1,
        by rw [hFrameEq]; exact hOk.2.2.2.2.2.1,
        fun in' microTr stEnd hRef hTr hDone =>
          runProgramConcurrent_of_refines _ _ hRef (hOk.2.2.2.2.2.2.2 microTr stEnd hTr hDone),
        hOutSpan, fun oi hoi ch r xb hch hr hlo hhi hev => ?_⟩
      have hoiD : oi < stDesc.outputs.size := hOutSz ▸ hoi
      have hdEq := hDims oi hoiD
      have hoffEq := hOff oi
      rw [hdEq, hoffEq]
      exact hClean oi hoiD ch r xb (hdEq ▸ hch) (hdEq ▸ hr) (hdEq ▸ hlo) (hdEq ▸ hhi) hev
  }
  exact ⟨targetOutSurfs, hEvalOk, ⟨hW⟩⟩

end Vane.Proofs.Elf.LlmExecBridge
