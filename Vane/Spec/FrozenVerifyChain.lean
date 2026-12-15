module

public import Vane.VerifyChain
public import Vane.Spec.FrozenStripE2E

@[expose] public section

/-!
# Frozen Multi-Stage Concurrent Chain Execution Model & Soundness Specifications

Pins:
1. The exact formal multi-stage concurrent chain execution semantics mirroring `vane-runner run-chain`:
   - `unpackOutputSurface`
   - `unpackStageOutputs`
   - `resolveStageInputs`
   - `runChainStagesConcurrent`
   - `collectChainOutputs`
   - `runChainConcurrent`
2. The two frozen end-to-end soundness specifications:
   - `S_verifyChain_e2e_concurrent`: for any sealed `vc : VerifiedChain` and any
     `hProg : MultiDagAneProgram vc.prog`, executing `runChainConcurrent` over ANY complete
     per-stage concurrent hardware traces permitted by `verifyHwxTasksWithFootprints` produces
     bit-for-bit `multiDagAneSem vc.prog hProg xs` on every whole-graph output and every coordinate.
   - `S_e2e_core_to_chain_concurrent`: unbroken end-to-end CoreIR → `dce` → `viewSimplify` →
     `lowerCoreToAne` → sealed multi-stage chain → `runChainConcurrent` soundness against
     `evalCoreFp16Outputs g0 env` (aligned with `S_e2e_strict_verified_concurrent`).

Note: CLI `compile-graph --partition` sealing via `VerifiedChain` is wired in the follow-up
CLI-gate PR.
-/

namespace Vane.Spec

open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Hwx
open Vane.Verify
open Vane.Backend.LayoutSelect
open Vane.Backend.Partition
open Vane.VerifyChain
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp

-- ============================================================================
-- 1. Formal Multi-Stage Concurrent Chain Execution Semantics
-- ============================================================================

/-- Extract logical output surface `oi` of shape `d` at 64B-aligned byte offset `byteOff`
    from a packed multi-output HWX output surface `yHwx`, producing a standalone 64B-row-aligned
    `Machine.Surface UInt16` matching `vane-runner run-chain` and `surfaceOf d`.

    Row-padding bytes beyond `2 * d.w` are modeled as `none` (matching `surfaceOf` for graph
    inputs in `Vane/Spec/Machine.lean`). -/
def unpackOutputSurface (d : TensorDims) (byteOff : Nat) (yHwx : Machine.Surface UInt16) :
    Machine.Surface UInt16 :=
  Array.ofFn (n := surfSpan d / 2) fun i =>
    let b := 2 * i.val
    let ch := b / surfPlane d
    let r := b % surfPlane d / surfRow d
    let xb := b % surfPlane d % surfRow d
    if ch < d.c ∧ r < d.h ∧ xb / 2 < d.w then
      yHwx.getD ((byteOff + b) / 2) none
    else
      none

/-- Unpack every logical output surface of stage `st` from its single packed HWX output surface
    `yHwx` into standalone 64B-row-aligned `Machine.Surface UInt16` buffers. -/
def unpackStageOutputs (st : CompiledStage) (yHwx : Machine.Surface UInt16) :
    Array (Machine.Surface UInt16) :=
  Array.ofFn (n := st.outputs.size) fun oi =>
    unpackOutputSurface (shape4DToDims st.outputs[oi].shape)
      (stagePackedOutOffset st.outputs oi.val) yHwx

/-- Resolve one non-nested leaf input reference (`graphInput` or `stageOutput`) to its standalone
    64B-row-aligned `Machine.Surface UInt16`. -/
def resolveStageInputLeaf
    (graphInputs : Array (Machine.Surface UInt16))
    (prevStageOuts : Array (Array (Machine.Surface UInt16)))
    (src : StageInputLeafRef) : Except String (Machine.Surface UInt16) :=
  match src with
  | .graphInput gi =>
    match graphInputs[gi]? with
    | some surf => .ok surf
    | none => .error s!"runChain: missing graph input {gi}"
  | .stageOutput srcStage srcOut =>
    match prevStageOuts[srcStage]?.bind (·[srcOut]?) with
    | some surf => .ok surf
    | none => .error s!"runChain: missing stage_{srcStage} output {srcOut}"

/-- Blit packed runtime input slots into a zero-filled physical surface of `physBytes` bytes,
    verifying 64B alignment, monotonic non-overlap, exact slot byte size, and bounds. -/
def resolvePackedInputSlots
    (graphInputs : Array (Machine.Surface UInt16))
    (prevStageOuts : Array (Array (Machine.Surface UInt16)))
    (physBytes : Nat)
    (slots : Array StageInputSlot) : Except String (Machine.Surface UInt16) :=
  if physBytes == 0 || physBytes % 64 != 0 || slots.isEmpty then
    .error s!"runChain: invalid packed input surface (physBytes={physBytes}, slots={slots.size})"
  else
    let rec go (k : Nat) (prevEnd : Nat) (acc : Machine.Surface UInt16) :
        Except String (Machine.Surface UInt16) :=
      if h : k < slots.size then
        let sl := slots[k]
        if sl.offsetBytes % 64 != 0 || prevEnd > sl.offsetBytes ||
           sl.offsetBytes + sl.byteSize > physBytes then
          .error s!"runChain: packed slot[{k}] [{sl.offsetBytes}, {sl.offsetBytes + sl.byteSize}) invalid for physBytes={physBytes} (prevEnd={prevEnd})"
        else
          match resolveStageInputLeaf graphInputs prevStageOuts sl.src with
          | .error e => .error e
          | .ok srcSurf =>
            if srcSurf.size * 2 != sl.byteSize then
              .error s!"runChain: packed slot[{k}] source bytes {srcSurf.size * 2} != expected {sl.byteSize}"
            else
              go (k + 1) (sl.offsetBytes + sl.byteSize)
                (writeSurfaceSlice acc (sl.offsetBytes / 2) srcSurf)
      else .ok acc
    termination_by slots.size - k
    go 0 0 (zeroSurface physBytes)

/-- Resolve one stage's physical input surfaces from whole-graph runtime inputs, earlier unpacked
    stage outputs, packed runtime input slots, and bundled static constant slices in `constantsBlob`
    according to `refs`. -/
def resolveStageInputs
    (constantsBlob : ByteArray)
    (graphInputs : Array (Machine.Surface UInt16))
    (prevStageOuts : Array (Array (Machine.Surface UInt16)))
    (refs : Array StageInputRef) : Except String (Array (Machine.Surface UInt16)) :=
  let rec go (j : Nat) (acc : Array (Machine.Surface UInt16)) :
      Except String (Array (Machine.Surface UInt16)) :=
    if h : j < refs.size then
      match refs[j] with
      | .graphInput gi =>
        match graphInputs[gi]? with
        | some surf => go (j + 1) (acc.push surf)
        | none => .error s!"runChain: missing graph input {gi}"
      | .stageOutput srcStage srcOut =>
        match prevStageOuts[srcStage]?.bind (·[srcOut]?) with
        | some surf => go (j + 1) (acc.push surf)
        | none => .error s!"runChain: missing stage_{srcStage} output {srcOut}"
      | .staticConst off bytes =>
        if off + bytes <= constantsBlob.size then
          go (j + 1) (acc.push (decodeBytesToSurface (constantsBlob.extract off (off + bytes))))
        else
          .error s!"runChain: static constant slice [{off}, {off + bytes}) out of bounds ({constantsBlob.size})"
      | .packed physBytes slots =>
        match resolvePackedInputSlots graphInputs prevStageOuts physBytes slots with
        | .ok surf => go (j + 1) (acc.push surf)
        | .error e => .error e
    else .ok acc
  termination_by refs.size - j
  go 0 (Array.mkEmpty refs.size)

/-- Execute stages `i .. stages.size - 1` sequentially, parsing each stage's `HwxInfo` directly
    from `st.compiled.hwx` via `validateHwx` (mirroring `Machine.runBytes` and `vane-runner`),
    running each stage `i` under `runProgramConcurrent` on its concurrent trace `stageTraces[i]`,
    and unpacking its packed output surface into standalone 64B-aligned surfaces for downstream stages. -/
def runChainStagesConcurrent
    (constantsBlob : ByteArray)
    (stages : Array CompiledStage)
    (graphInputs : Array (Machine.Surface UInt16))
    (stageTraces : Array (List MicroOp))
    (i : Nat)
    (prevStageOuts : Array (Array (Machine.Surface UInt16))) :
    Except String (Array (Array (Machine.Surface UInt16))) :=
  if h : i < stages.size then
    let st := stages[i]
    match stageTraces[i]? with
    | none => .error s!"runChain: missing concurrent trace for stage {i}"
    | some tr =>
      match resolveStageInputs constantsBlob graphInputs prevStageOuts st.inputRefs with
      | .error e => .error e
      | .ok stageInSurfs =>
        match validateHwx st.compiled.hwx with
        | .error e => .error e
        | .ok info =>
          match runProgramConcurrent st.compiled.hwx info stageInSurfs tr with
          | .error e => .error e
          | .ok hwOuts =>
            match hwOuts.toList with
            | [yHwx] =>
              let unpacked := unpackStageOutputs st yHwx
              runChainStagesConcurrent constantsBlob stages graphInputs stageTraces (i + 1)
                (prevStageOuts.push unpacked)
            | _ => .error s!"runChain: stage {i} expected 1 HWX output surface, got {hwOuts.size}"
  else .ok prevStageOuts
termination_by stages.size - i

/-- Collect whole-graph output surfaces from completed per-stage unpacked outputs according
    to `outRefs`. -/
def collectChainOutputs
    (stageOuts : Array (Array (Machine.Surface UInt16)))
    (outRefs : Array ChainOutputRef) : Except String (Array (Machine.Surface UInt16)) :=
  let rec go (j : Nat) (acc : Array (Machine.Surface UInt16)) :
      Except String (Array (Machine.Surface UInt16)) :=
    if h : j < outRefs.size then
      let o := outRefs[j]
      match stageOuts[o.stageIdx]?.bind (·[o.outputIdx]?) with
      | some surf => go (j + 1) (acc.push surf)
      | none => .error s!"runChain: missing output {o.outputIdx} of stage {o.stageIdx}"
    else .ok acc
  termination_by outRefs.size - j
  go 0 (Array.mkEmpty outRefs.size)

/-- Complete formal multi-stage concurrent execution semantics mirroring `vane-runner run-chain`:
    runs stages `0 .. K-1` sequentially under `runProgramConcurrent` on per-stage concurrent
    traces `stageTraces`, unpacks packed output surfaces into standalone 64B-aligned surfaces,
    routes inter-stage edges via `inputRefs`, and collects whole-graph outputs via `part.outputs`. -/
def runChainConcurrent
    (part : PartitionedProgram)
    (graphInputs : Array (Machine.Surface UInt16))
    (stageTraces : Array (List MicroOp)) : Except String (Array (Machine.Surface UInt16)) := do
  if stageTraces.size != part.stages.size then
    .error s!"runChain: expected {part.stages.size} stage traces, got {stageTraces.size}"
  let stageOuts ← runChainStagesConcurrent part.constantsBlob part.stages graphInputs stageTraces 0 #[]
  collectChainOutputs stageOuts part.outputs

-- ============================================================================
-- 2. Frozen End-to-End Multi-Stage Concurrent Chain Soundness Specifications
-- ============================================================================

/-- Frozen End-to-End Multi-Stage Concurrent Chain Soundness specification:
    for any sealed `vc : VerifiedChain` and any `hProg : MultiDagAneProgram vc.prog`,
    executing `runChainConcurrent` over ANY complete per-stage concurrent hardware traces
    permitted by `verifyHwxTasksWithFootprints` produces bit-for-bit
    `multiDagAneSem vc.prog hProg xs` on every whole-graph output and every coordinate. -/
def S_verifyChain_e2e_concurrent : Prop :=
  ∀ (vc : VerifiedChain)
    (hProg : MultiDagAneProgram vc.prog),
    ∃ (stageSummaries : (i : Fin vc.part.stages.size) → TaskVerifySummary)
      (stageFps : (i : Fin vc.part.stages.size) → Array VerifiedTaskFootprint),
      (∀ i : Fin vc.part.stages.size,
        validateHwx vc.part.stages[i].compiled.hwx = .ok vc.part.stages[i].compiled.info ∧
        verifyHwxTasksWithFootprints vc.part.stages[i].compiled.hwx
          vc.part.stages[i].compiled.info true = .ok (stageSummaries i, stageFps i) ∧
        ScratchDepDistFresh (stageFps i)) ∧
      ∀ (xs : MultiDagAneInputs vc.prog hProg),
        (chainHasWStrip vc.part = true → MultiDagInputsNonNaN vc.prog hProg xs) →
        (chainNeedsInputNeNorm vc.part = true → MultiDagInputsNeNorm vc.prog hProg xs) →
        ∃ (outSurfs : Array (Machine.Surface UInt16)),
          (∀ (stageTraces : Array (List MicroOp)) (hTrSz : stageTraces.size = vc.part.stages.size),
            (∀ i : Fin vc.part.stages.size,
              ∃ stEnd : ConcState,
                ConcTrace (stageFps i) initConcState (stageTraces[i.val]'(hTrSz.symm ▸ i.isLt)) stEnd ∧
                allDone (stageFps i).size stEnd) →
            runChainConcurrent vc.part (multiDagAneInputSurfaces vc.prog hProg xs) stageTraces =
              .ok outSurfs) ∧
          ∃ (hOutSz : outSurfs.size = (multiDagAneOuts vc.prog hProg).size),
            ∀ (goi : Fin (multiDagAneOuts vc.prog hProg).size)
              (ch : Fin (multiDagAneOuts vc.prog hProg)[goi].dims.c)
              (r : Fin (multiDagAneOuts vc.prog hProg)[goi].dims.h)
              (col : Fin (multiDagAneOuts vc.prog hProg)[goi].dims.w),
              elem (multiDagAneOuts vc.prog hProg)[goi].dims
                (outSurfs[goi.val]'(hOutSz.symm ▸ goi.isLt)) ch r col =
                some (multiDagAneSem vc.prog hProg xs goi ch r col)

/-- Frozen End-to-End CoreIR → `dce` → `viewSimplify` → `lowerCoreToAne` → Sealed Multi-Stage
    Chain → `runChainConcurrent` Soundness specification:
    for ANY `WellFormed g0`, letting `g2 := viewSimplify (dce g0) fuel` lowered via
    `lowerCoreToAne g2 opts = .ok prog` and sealed into ANY verified multi-stage chain
    `vc : VerifiedChain` (`vc.prog = prog`), executing `runChainConcurrent` over ANY complete
    per-stage concurrent hardware traces permitted by `verifyHwxTasksWithFootprints` produces
    exact bit-for-bit `evalCoreFp16Outputs g0 env` on every output tensor and every coordinate. -/
def S_e2e_core_to_chain_concurrent : Prop :=
  ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
    (prog : AneProgram) (vc : VerifiedChain),
    WellFormed g0 →
    let g2 := viewSimplify (dce g0) fuel
    lowerCoreToAne g2 opts = .ok prog →
    vc.prog = prog →
    ∃ (hCore : MultiCoreDagGraph g2)
      (stageSummaries : (i : Fin vc.part.stages.size) → TaskVerifySummary)
      (stageFps : (i : Fin vc.part.stages.size) → Array VerifiedTaskFootprint),
      (∀ i : Fin vc.part.stages.size,
        validateHwx vc.part.stages[i].compiled.hwx = .ok vc.part.stages[i].compiled.info ∧
        verifyHwxTasksWithFootprints vc.part.stages[i].compiled.hwx
          vc.part.stages[i].compiled.info true = .ok (stageSummaries i, stageFps i) ∧
        ScratchDepDistFresh (stageFps i)) ∧
      ∀ (env : Env UInt16) (ysCore : List (TensorVal UInt16)),
        (chainHasWStrip vc.part = true → EnvNonNaN env) →
        (((multiCoreDagDesc g2 hCore).needsInputNeNorm || chainNeedsInputNeNorm vc.part) = true →
          EnvNeNorm env) →
        evalCoreFp16Outputs g0 env = some ysCore →
        ∃ (inSurfs : Array (Machine.Surface UInt16))
          (outSurfs : Array (Machine.Surface UInt16)),
          multiCoreInputSurfaces g2 hCore env = some inSurfs ∧
          (∀ (stageTraces : Array (List MicroOp)) (hTrSz : stageTraces.size = vc.part.stages.size),
            (∀ i : Fin vc.part.stages.size,
              ∃ stEnd : ConcState,
                ConcTrace (stageFps i) initConcState (stageTraces[i.val]'(hTrSz.symm ▸ i.isLt)) stEnd ∧
                allDone (stageFps i).size stEnd) →
            runChainConcurrent vc.part inSurfs stageTraces = .ok outSurfs) ∧
          ∃ (hLen : ysCore.length = (multiCoreDagOuts g2 hCore).size)
            (hOutSz : outSurfs.size = (multiCoreDagOuts g2 hCore).size),
            ∀ (oi : Fin (multiCoreDagOuts g2 hCore).size),
              let outSpec := (multiCoreDagOuts g2 hCore)[oi]
              let yCore := ysCore[oi.val]'(hLen.symm ▸ oi.isLt)
              ∃ (hsh : logicalToDims? yCore.shape = some outSpec.dims),
                ∀ (ch : Fin outSpec.dims.c) (r : Fin outSpec.dims.h) (col : Fin outSpec.dims.w),
                  elem outSpec.dims (outSurfs[oi.val]'(hOutSz.symm ▸ oi.isLt)) ch r col =
                    some (yCore.data ⟨flatIdx4D outSpec.dims ch.val r.val col.val,
                      flatIdx4D_lt_of_logicalToDims hsh ch r col⟩)

end Vane.Spec
