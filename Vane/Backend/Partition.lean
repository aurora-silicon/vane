module

public import Vane.Backend.SyncAndEmit.Types
import Vane.Backend.MemoryPlan.TilePlan
import Vane.Backend.SyncAndEmit

public section

namespace Vane.Backend.Partition

open Vane.Binary
open Vane.TaskStream
open Vane.Tiling
open Vane.Hwx
open Vane.Program
open Vane.View
open Vane.IR
open Vane.Ane
open Vane.Machine
open Vane.Backend.SyncAndEmit

-- ============================================================================
-- Partition Mode & Multi-Stage Chain Data Structures
-- ============================================================================

/-- Multi-HWX DAG partitioning mode (`--partition <off|auto|N>`). -/
inductive PartitionMode where
  | off
  | auto
  | stages (n : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

namespace PartitionMode

def parse? (s : String) : Option PartitionMode :=
  match s.trimAscii.toString.toLower with
  | "off" => some .off
  | "auto" => some .auto
  | raw =>
    match raw.toNat? with
    | some n => if n >= 1 then some (.stages n) else none
    | none => none

end PartitionMode

/-- Non-nested leaf source for one logical runtime input inside a packed physical input surface. -/
inductive StageInputLeafRef where
  /-- Whole-graph runtime input at index `index` (`0 .. runtimeInputs.size - 1`). -/
  | graphInput (index : Nat)
  /-- Logical output `outputIdx` packed inside earlier stage `stageIdx` (`"stage_{stageIdx}"`). -/
  | stageOutput (stageIdx : Nat) (outputIdx : Nat)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- One packed logical runtime input slot inside a stage's shared packed physical input surface. -/
structure StageInputSlot where
  src : StageInputLeafRef
  offsetBytes : Nat
  byteSize : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Reference for one physical input surface of a partitioned stage. -/
inductive StageInputRef where
  /-- Whole-graph runtime input at index `index` (`0 .. runtimeInputs.size - 1`). -/
  | graphInput (index : Nat)
  /-- Logical output `outputIdx` packed inside earlier stage `stageIdx` (`"stage_{stageIdx}"`). -/
  | stageOutput (stageIdx : Nat) (outputIdx : Nat)
  /-- Bundled static constant surface slice `[constOffsetBytes, constOffsetBytes + byteSize)`
      inside `constants.bin`, loaded once into the stage's physical constant input surface. -/
  | staticConst (constOffsetBytes : Nat) (byteSize : Nat)
  /-- Multiple logical runtime inputs packed into one 64B-aligned physical HWX input surface
      of total byte span `physBytes`. -/
  | packed (physBytes : Nat) (slots : Array StageInputSlot)
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Metadata for one logical output tensor produced by a partitioned stage. -/
structure StageOutputInfo where
  vid : ValueId
  name : String
  shape : Shape4D
  deriving Repr, BEq, Inhabited

/-- Metadata for one whole-graph runtime input surface in `chain.json`. -/
structure ChainInputInfo where
  name : String
  bytes : Nat
  shape : Shape4D
  deriving Repr, BEq, Inhabited

/-- Mapping from one whole-graph output to its producing `(stageIdx, outputIdx)` in `chain.json`. -/
structure ChainOutputRef where
  name : String
  stageIdx : Nat
  stageName : String
  outputIdx : Nat
  deriving Repr, BEq, Inhabited

/-- Pre-compilation sliced stage extracted from a contiguous topological slice `[startIdx, endIdx)`. -/
structure SlicedStage where
  stageIdx : Nat
  name : String
  startIdx : Nat
  endIdx : Nat
  program : AneProgram
  inputRefs : Array StageInputRef
  outputs : Array StageOutputInfo
  deriving BEq, Inhabited

/-- One compiled and formally verified HWX stage inside a partitioned chain. -/
structure CompiledStage where
  stageIdx : Nat
  name : String
  startIdx : Nat
  endIdx : Nat
  slicedProgram : AneProgram
  aneProgram : AneProgram
  compiled : CompiledMachineProgram
  inputRefs : Array StageInputRef
  outputs : Array StageOutputInfo

/-- Complete partitioned compilation result (1 stage monolithic or K >= 2 chained stages). -/
structure PartitionedProgram where
  target : Target
  inputs : Array ChainInputInfo
  stages : Array CompiledStage
  outputs : Array ChainOutputRef
  /-- Concatenated 64B-aligned static constant surfaces (`constants.bin`) across all stages;
      empty (`ByteArray.empty`) when no stage uses bundled static constants. -/
  constantsBlob : ByteArray := ByteArray.empty

-- ============================================================================
-- Surface Byte Helpers & Precomputed DAG Metadata
-- ============================================================================

/-- Maximum logical runtime inputs per partitioned HWX stage (`MemoryPlan` packs any `> avail`
    runtime inputs into 1 shared packed physical input surface so physical inputs stay `<= 3`). -/
def maxStageInputs : Nat := 16

/-- Convert a non-nested `StageInputLeafRef` to an unpacked `StageInputRef`. -/
def StageInputLeafRef.toInputRef : StageInputLeafRef → StageInputRef
  | .graphInput gi => .graphInput gi
  | .stageOutput st out => .stageOutput st out

/-- Build physical runtime `StageInputRef`s for `stageProg` from its ordered logical runtime leaf
    references `logicalRtRefs`, matching `Vane.Spec.packRuntimeInputPlan` exactly.
    - When `logicalRtRefs.size <= avail` (`avail = 2` if `stageProg` has static constants, else `3`),
      emits 1:1 unpacked refs (`StageInputLeafRef.toInputRef`) with zero packing overhead.
    - When `logicalRtRefs.size > avail`, emits `avail - 1` dedicated refs followed by one
      `.packed physBytes slots` ref.
    (Static constant `.staticConst` ref is appended afterwards by `attachStageConstantsBlob`.) -/
def packStageRuntimeInputRefs (stageProg : AneProgram)
    (logicalRtRefs : Array StageInputLeafRef) : Except String (Array StageInputRef) := do
  let plan ← Vane.Backend.MemoryPlan.computeRuntimeInputPackPlan stageProg
  if !plan.isPacked then
    pure (logicalRtRefs.map StageInputLeafRef.toInputRef)
  else
    let mut out : Array StageInputRef := Array.mkEmpty (plan.dedicatedRtIdxs.length + 1)
    for rtIdx in plan.dedicatedRtIdxs do
      match logicalRtRefs[rtIdx]? with
      | some leaf => out := out.push leaf.toInputRef
      | none => throw s!"packStageRuntimeInputRefs: dedicated rtIdx {rtIdx} out of bounds ({logicalRtRefs.size})"
    let mut slots : Array StageInputSlot := Array.mkEmpty plan.packedSlots.length
    for sl in plan.packedSlots do
      match logicalRtRefs[sl.rtIdx]? with
      | some leaf =>
        slots := slots.push {
          src := leaf
          offsetBytes := sl.byteOff
          byteSize := Vane.Spec.surfSpan sl.inp.dims
        }
      | none => throw s!"packStageRuntimeInputRefs: packed rtIdx {sl.rtIdx} out of bounds ({logicalRtRefs.size})"
    let physBytes := Vane.Spec.surfSpan plan.packedSurfDims
    pure (out.push (.packed physBytes slots))

/-- Exact 64B-row-aligned FP16 HWX surface byte span (`N * C * H * alignUp(2*W, 64)`),
    matching `makeFp16Surface.span` and `MemoryPlan.packOutputSlots.byteSize`. -/
def alignedSurfaceBytes4D (sh : Shape4D) : Nat :=
  let rowStride := alignUp (2 * sh.w) dmaLineBytes
  sh.n * sh.c * sh.h * rowStride

/-- Check whether a packed multi-output byte total fits within ABI v3 HWX output surface geometry
    (`MemoryPlan.computeHwxOutShape`: `totalLines = bytes / 64 <= 65535 * 65535`). -/
def packedOutBytesFitSurface (totalBytes : Nat) : Bool :=
  totalBytes > 0 && totalBytes % dmaLineBytes == 0 && (totalBytes / dmaLineBytes) <= 65535 * 65535

/-- Return `true` iff cutting immediately after `nodes[cut - 1]` does not split an atomic
    multi-slice `neMatmul` (`totalM > m`) group away from its subsequent slices / `matmul_join`. -/
def isCutAllowedByAtomicOps (prog : AneProgram) (cut : Nat) : Bool :=
  if cut == 0 || cut >= prog.graph.nodes.size then false
  else
    match prog.graph.nodes[cut - 1]!.op with
    | .neMatmul _ m _ _ _ _ _ _ totalM => !(totalM > m)
    | _ => true

private def lookupAssoc {α : Type} (arr : Array (ValueId × α)) (v : ValueId) : Option α :=
  (arr.find? fun p => p.1 == v).map Prod.snd

/-- Precomputed per-node and per-value DAG metadata reused across partitioning and slicing. -/
structure DagMeta where
  n : Nat
  vidType : Array (ValueId × TensorType)
  vidShape : Array (ValueId × Shape4D)
  vidName : Array (ValueId × String)
  /-- ValueId → producing node index (absent for graph inputs). -/
  vidProdNode : Array (ValueId × Nat)
  /-- ValueId → original graph input index (absent for node outputs). -/
  vidGraphIn : Array (ValueId × Nat)
  /-- Node index → primary output ValueId. -/
  nodeOutVid : Array ValueId
  /-- Node index → aligned FP16 surface byte size of node output. -/
  nodeOutBytes : Array Nat
  /-- Node index → `true` iff node is a `.dmaView` whose `minDramBytes` exceeds its aligned output
      surface size (requiring a padded BAR 3 scratch buffer, so it cannot be materialized as a
      stage output surface). -/
  nodeRequiresScratchPad : Array Bool
  /-- Node index → max consumer node index (`n` if graph output, `j` if unconsumed). -/
  maxCons : Array Nat
  /-- `expireAt[c]` lists node indices `j < c` whose last consumer is node `c` (not graph outputs). -/
  expireAt : Array (Array Nat)

/-- Precompute `O(n)` DAG metadata (`DagMeta`) for reuse across bisection, DP, and slicing. -/
def buildDagMeta (prog : AneProgram) : Except String DagMeta := do
  let g := prog.graph
  let n := g.nodes.size
  let mut vidType : Array (ValueId × TensorType) := Array.mkEmpty (g.inputs.size + n)
  let mut vidShape : Array (ValueId × Shape4D) := Array.mkEmpty (g.inputs.size + n)
  let mut vidName : Array (ValueId × String) := Array.mkEmpty (g.inputs.size + n)
  let mut vidGraphIn : Array (ValueId × Nat) := Array.mkEmpty g.inputs.size
  let mut vidProdNode : Array (ValueId × Nat) := Array.mkEmpty n
  let mut nodeOutVid : Array ValueId := Array.mkEmpty n
  let mut nodeOutBytes : Array Nat := Array.mkEmpty n
  let mut nodeRequiresScratchPad : Array Bool := Array.mkEmpty n

  for ii in [:g.inputs.size] do
    let (vid, nm, ty) := g.inputs[ii]!
    let sh ← tensorTypeToShape4D ty s!"partition: input '{nm}'"
    vidType := vidType.push (vid, ty)
    vidShape := vidShape.push (vid, sh)
    vidName := vidName.push (vid, nm)
    vidGraphIn := vidGraphIn.push (vid, ii)

  for ni in [:n] do
    let nd := g.nodes[ni]!
    if nd.outputs.size != 1 then
      throw s!"partition: node[{ni}] ('{nd.name}') has {nd.outputs.size} outputs (expected 1)"
    let (ov, oty) := nd.outputs[0]!
    let sh ← tensorTypeToShape4D oty s!"partition: node '{nd.name}'"
    let nm := if nd.name.isEmpty then s!"n{ni}" else nd.name
    let outBytes := alignedSurfaceBytes4D sh
    let reqScratchPad : Bool := match nd.op with
      | .dmaView desc _ => desc.minDramBytes > outBytes
      | _ => false
    vidType := vidType.push (ov, oty)
    vidShape := vidShape.push (ov, sh)
    vidName := vidName.push (ov, nm)
    vidProdNode := vidProdNode.push (ov, ni)
    nodeOutVid := nodeOutVid.push ov
    nodeOutBytes := nodeOutBytes.push outBytes
    nodeRequiresScratchPad := nodeRequiresScratchPad.push reqScratchPad

  let mut maxCons : Array Nat := Array.ofFn (n := n) fun i => i.val
  for ov in g.outputs do
    match lookupAssoc vidProdNode ov with
    | some pIdx => maxCons := maxCons.set! pIdx n
    | none => pure ()

  for ci in [:n] do
    let nd := g.nodes[ci]!
    for iv in nd.inputs do
      if let some pIdx := lookupAssoc vidProdNode iv then
        if pIdx < ci && ci > maxCons[pIdx]! then
          maxCons := maxCons.set! pIdx ci

  let mut expireAt : Array (Array Nat) := Array.replicate n #[]
  for j in [:n] do
    let mc := maxCons[j]!
    if mc > j && mc < n then
      expireAt := expireAt.set! mc (expireAt[mc]!.push j)

  pure {
    n := n
    vidType := vidType
    vidShape := vidShape
    vidName := vidName
    vidProdNode := vidProdNode
    vidGraphIn := vidGraphIn
    nodeOutVid := nodeOutVid
    nodeOutBytes := nodeOutBytes
    nodeRequiresScratchPad := nodeRequiresScratchPad
    maxCons := maxCons
    expireAt := expireAt
  }

def isStaticInputVid (prog : AneProgram) (v : ValueId) : Bool :=
  prog.staticConsts.any fun p => p.1 == v

/-- Runtime-only graph inputs of `prog` (excluding bundled static constant inputs). -/
def runtimeGraphInputs (prog : AneProgram) : Array (ValueId × String × TensorType) :=
  prog.graph.inputs.filter fun e => !isStaticInputVid prog e.1

/-- Build whole-graph `ChainInputInfo` array from runtime inputs of `prog` with exact 64B-aligned byte spans. -/
def buildChainInputs (prog : AneProgram) : Except String (Array ChainInputInfo) := do
  let rtInps := runtimeGraphInputs prog
  let mut out : Array ChainInputInfo := Array.mkEmpty rtInps.size
  for ii in [:rtInps.size] do
    let (_, nm, ty) := rtInps[ii]!
    let sh ← tensorTypeToShape4D ty s!"partition: input[{ii}] '{nm}'"
    let name := if nm.isEmpty then s!"in{ii}" else nm
    out := out.push { name := name, bytes := alignedSurfaceBytes4D sh, shape := sh }
  pure out

-- ============================================================================
-- Pure Contiguous Topological Stage Slicer (`sliceAneStage` / `sliceAllStages`)
-- ============================================================================

/-- Compute all `ValueId`s produced inside `prog.graph.nodes[startIdx : endIdx]` that are either
    in `prog.graph.outputs` or consumed by any node at index `>= endIdx` (deterministic unique order). -/
def computeStageOutputIds (prog : AneProgram) (startIdx endIdx : Nat) : Array ValueId := Id.run do
  let g := prog.graph
  let hi := min endIdx g.nodes.size
  if startIdx >= hi then return #[]
  let mut consumedLater : Array ValueId := #[]
  for ci in [hi : g.nodes.size] do
    for iv in g.nodes[ci]!.inputs do
      if !consumedLater.contains iv then
        consumedLater := consumedLater.push iv
  let mut outs : Array ValueId := #[]
  for ni in [startIdx : hi] do
    for (ov, _) in g.nodes[ni]!.outputs do
      if (g.outputs.contains ov || consumedLater.contains ov) && !outs.contains ov then
        outs := outs.push ov
  return outs

private def ensureUniqueName (used : Array String) (base : String) (fallbackIdx : Nat) : String :=
  let cand := if base.isEmpty then s!"out_{fallbackIdx}" else base
  if !used.contains cand then cand
  else
    let rec go (k : Nat) (fuel : Nat) : String :=
      match fuel with
      | 0 => s!"{cand}_{fallbackIdx}"
      | fuel' + 1 =>
        let nm := s!"{cand}_{k}"
        if !used.contains nm then nm else go (k + 1) fuel'
    go fallbackIdx (used.size + 2)

/-- Extract a standalone `AneProgram` for contiguous topological slice `[startIdx, endIdx)`,
    preserving `nodeMeta` 1:1, `defaultPlacement`, and clearing `donations`. External references
    become stage inputs with canonical names independent of stage numbering. -/
def sliceAneStageProgram
    (prog : AneProgram) (startIdx endIdx : Nat)
    (stageOuts : Array ValueId := computeStageOutputIds prog startIdx endIdx)
    (dm? : Option DagMeta := none) :
    Except String (AneProgram × Array ValueId × Array StageOutputInfo) := do
  let g := prog.graph
  if startIdx >= endIdx || endIdx > g.nodes.size then
    throw s!"sliceAneStage: invalid node range [{startIdx}, {endIdx}) for graph of {g.nodes.size} nodes"

  let dm ← match dm? with
    | some m => pure m
    | none => buildDagMeta prog
  let mut producedInStage : Array ValueId := Array.mkEmpty (endIdx - startIdx)
  for ni in [startIdx : endIdx] do
    for (ov, _) in g.nodes[ni]!.outputs do
      producedInStage := producedInStage.push ov

  let mut stageRtInVids : Array ValueId := #[]
  let mut stageStInVids : Array ValueId := #[]
  for ni in [startIdx : endIdx] do
    for iv in g.nodes[ni]!.inputs do
      if !producedInStage.contains iv then
        if isStaticInputVid prog iv then
          if !stageStInVids.contains iv then
            stageStInVids := stageStInVids.push iv
        else
          if !stageRtInVids.contains iv then
            stageRtInVids := stageRtInVids.push iv

  let hasStatic := !stageStInVids.isEmpty
  if stageRtInVids.size > maxStageInputs || (stageRtInVids.isEmpty && !hasStatic) then
    throw s!"sliceAneStage [{startIdx}, {endIdx}): stage has {stageRtInVids.size} runtime inputs (hasStatic={hasStatic}; limit: <= {maxStageInputs} runtime inputs and >= 1 physical input)"

  let allStageInVids := stageRtInVids ++ stageStInVids
  let mut stageSsaInputs : Array (ValueId × String × TensorType) := Array.mkEmpty allStageInVids.size
  let mut usedInNames : Array String := Array.mkEmpty allStageInVids.size
  for ii in [:allStageInVids.size] do
    let iv := allStageInVids[ii]!
    let some ty := lookupAssoc dm.vidType iv
      | throw s!"sliceAneStage [{startIdx}, {endIdx}): missing type for external value %{iv}"
    let rawNm := (lookupAssoc dm.vidName iv).getD s!"v{iv}"
    let nm := ensureUniqueName usedInNames rawNm ii
    usedInNames := usedInNames.push nm
    stageSsaInputs := stageSsaInputs.push (iv, nm, ty)

  let mut stageStaticConsts : Array (ValueId × Array UInt16) := Array.mkEmpty stageStInVids.size
  for sv in stageStInVids do
    let some entry := prog.staticConsts.find? fun p => p.1 == sv
      | throw s!"sliceAneStage [{startIdx}, {endIdx}): missing static constant payload for %{sv}"
    stageStaticConsts := stageStaticConsts.push entry

  let mut dedupOuts : Array ValueId := Array.mkEmpty stageOuts.size
  for ov in stageOuts do
    if !dedupOuts.contains ov then
      dedupOuts := dedupOuts.push ov
  if dedupOuts.isEmpty then
    throw s!"sliceAneStage [{startIdx}, {endIdx}): stage has 0 outputs"

  let mut outInfos : Array StageOutputInfo := Array.mkEmpty dedupOuts.size
  let mut usedOutNames : Array String := Array.mkEmpty dedupOuts.size
  let mut totalOutBytes : Nat := 0
  for oi in [:dedupOuts.size] do
    let ov := dedupOuts[oi]!
    if !producedInStage.contains ov then
      throw s!"sliceAneStage [{startIdx}, {endIdx}): output value %{ov} is not produced inside slice"
    if let some pIdx := lookupAssoc dm.vidProdNode ov then
      if dm.nodeRequiresScratchPad[pIdx]! then
        throw s!"sliceAneStage [{startIdx}, {endIdx}): output value %{ov} (node '{g.nodes[pIdx]!.name}') requires scratch padding beyond its aligned surface size and cannot be materialized as a stage output"
    let some sh := lookupAssoc dm.vidShape ov
      | throw s!"sliceAneStage [{startIdx}, {endIdx}): missing shape for output value %{ov}"
    let rawNm := match g.outputs.findIdx? (· == ov) with
      | some goi =>
        let gNm := prog.outputNames.getD goi ""
        if !gNm.isEmpty then gNm else (lookupAssoc dm.vidName ov).getD s!"out_{oi}"
      | none => (lookupAssoc dm.vidName ov).getD s!"out_{oi}"
    let nm := ensureUniqueName usedOutNames rawNm oi
    usedOutNames := usedOutNames.push nm
    totalOutBytes := totalOutBytes + alignedSurfaceBytes4D sh
    outInfos := outInfos.push { vid := ov, name := nm, shape := sh }

  if !packedOutBytesFitSurface totalOutBytes then
    throw s!"sliceAneStage [{startIdx}, {endIdx}): packed output size {totalOutBytes}B exceeds ABI v3 output surface limits"

  let stageNodes := g.nodes.extract startIdx endIdx
  let stageMeta := (Array.range (endIdx - startIdx)).map fun k => prog.getNodeMeta (startIdx + k)

  let stageProg : AneProgram := {
    graph := {
      target := g.target
      inputs := stageSsaInputs
      nodes := stageNodes
      outputs := dedupOuts
    }
    inputShortNames := #[]
    outputNames := outInfos.map (·.name)
    outputShortNames := #[]
    defaultPlacement := prog.defaultPlacement
    nodeMeta := stageMeta
    donations := #[]
    stripCount := 1
    stripHeight := 0
    stripAxis := 2
    outputLogicalShapes := outInfos.map fun o => o.shape.toArray
    staticConsts := stageStaticConsts
  }
  pure (stageProg, stageRtInVids, outInfos)

/-- Slice a single stage and resolve each external runtime input to either a whole-graph runtime
    input index or a prior stage's `(stageIdx, outputIdx)` using `priorStageOutputs`.
    Static constant surface references (`.staticConst`) are appended once `constantsBlob` offsets
    are assigned after stage compilation. -/
def sliceAneStage
    (prog : AneProgram) (stageIdx startIdx endIdx : Nat)
    (priorStageOutputs : Array (ValueId × Nat × Nat))
    (stageOuts : Array ValueId := computeStageOutputIds prog startIdx endIdx)
    (dm? : Option DagMeta := none) :
    Except String SlicedStage := do
  let (stageProg, stageRtInVids, outInfos) ← sliceAneStageProgram prog startIdx endIdx stageOuts dm?
  let rtGraphInps := runtimeGraphInputs prog
  let mut logicalRtRefs : Array StageInputLeafRef := Array.mkEmpty stageRtInVids.size
  for iv in stageRtInVids do
    match rtGraphInps.findIdx? (fun e => e.1 == iv) with
    | some gIdx =>
      logicalRtRefs := logicalRtRefs.push (.graphInput gIdx)
    | none =>
      match priorStageOutputs.find? (fun e => e.1 == iv) with
      | some (_, srcStage, srcOut) =>
        logicalRtRefs := logicalRtRefs.push (.stageOutput srcStage srcOut)
      | none =>
        throw s!"stage_{stageIdx}: external value %{iv} not found in graph inputs or prior stage outputs"
  let inputRefs ← packStageRuntimeInputRefs stageProg logicalRtRefs
  pure {
    stageIdx := stageIdx
    name := s!"stage_{stageIdx}"
    startIdx := startIdx
    endIdx := endIdx
    program := stageProg
    inputRefs := inputRefs
    outputs := outInfos
  }

/-- Slice an `AneProgram` along strictly increasing cut boundaries `bounds = #[0, c_1, ..., n]`
    into `K = bounds.size - 1` wired `SlicedStage`s and final `ChainOutputRef` mappings. -/
def sliceAllStages (prog : AneProgram) (bounds : Array Nat) (dm? : Option DagMeta := none) :
    Except String (Array SlicedStage × Array ChainOutputRef) := do
  let n := prog.graph.nodes.size
  if bounds.size < 2 then
    throw s!"partition: invalid bounds length {bounds.size} (expected >= 2)"
  if bounds[0]! != 0 || bounds[bounds.size - 1]! != n then
    throw s!"partition: bounds must start at 0 and end at {n}"
  for i in [:bounds.size - 1] do
    if bounds[i]! >= bounds[i + 1]! then
      throw s!"partition: bounds not strictly increasing at index {i} ({bounds[i]!} >= {bounds[i + 1]!})"

  let dm ← match dm? with
    | some m => pure m
    | none => buildDagMeta prog
  let k := bounds.size - 1
  let mut stages : Array SlicedStage := Array.mkEmpty k
  let mut priorOuts : Array (ValueId × Nat × Nat) := #[]

  for si in [:k] do
    let lo := bounds[si]!
    let hi := bounds[si + 1]!
    let stageOuts := computeStageOutputIds prog lo hi
    let sliced ← sliceAneStage prog si lo hi priorOuts stageOuts (some dm)
    for oi in [:sliced.outputs.size] do
      priorOuts := priorOuts.push (sliced.outputs[oi]!.vid, si, oi)
    stages := stages.push sliced

  let mut chainOuts : Array ChainOutputRef := Array.mkEmpty prog.graph.outputs.size
  for goi in [:prog.graph.outputs.size] do
    let ov := prog.graph.outputs[goi]!
    match priorOuts.find? (fun e => e.1 == ov) with
    | none =>
      throw s!"partition: graph output[{goi}] (%{ov}) is not produced by any node (pass-through inputs cannot be split across stages)"
    | some (_, stIdx, outIdx) =>
      let rawNm := prog.outputNames.getD goi ""
      let outNm := if !rawNm.isEmpty then rawNm
        else if prog.graph.outputs.size == 1 then "y" else s!"y{goi}"
      chainOuts := chainOuts.push {
        name := outNm
        stageIdx := stIdx
        stageName := s!"stage_{stIdx}"
        outputIdx := outIdx
      }

  pure (stages, chainOuts)

-- ============================================================================
-- Cut Selection: Optimal Bisection & Exact DP K-Way Partitioning
-- ============================================================================

/-- Fast dense lookup arrays derived from `DagMeta` for O(1) cut evaluation inside bisection. -/
private structure FastCutTables where
  prodOf : Array (Option Nat)
  isStatic : Array Bool
  vidBytes : Array Nat

private def buildFastCutTables (prog : AneProgram) (dm : DagMeta) : FastCutTables := Id.run do
  let mut maxVid : Nat := 0
  for (vid, _, _) in prog.graph.inputs do
    if vid + 1 > maxVid then maxVid := vid + 1
  for ov in dm.nodeOutVid do
    if ov + 1 > maxVid then maxVid := ov + 1
  let mut prodOf : Array (Option Nat) := Array.replicate maxVid none
  let mut isStatic : Array Bool := Array.replicate maxVid false
  let mut vidBytes : Array Nat := Array.replicate maxVid 0
  for (vid, sh) in dm.vidShape do
    if vid < maxVid then
      vidBytes := vidBytes.set! vid (alignedSurfaceBytes4D sh)
  for (vid, pIdx) in dm.vidProdNode do
    if vid < maxVid then
      prodOf := prodOf.set! vid (some pIdx)
  for (sv, _) in prog.staticConsts do
    if sv < maxVid then
      isStatic := isStatic.set! sv true
  return { prodOf := prodOf, isStatic := isStatic, vidBytes := vidBytes }

private def evalIntervalFast (prog : AneProgram) (dm : DagMeta) (ft : FastCutTables)
    (lo hi : Nat) : Option (Nat × Nat × Nat) := Id.run do
  if lo >= hi || hi > dm.n then return none
  if lo > 0 && !isCutAllowedByAtomicOps prog lo then return none
  if hi < dm.n && !isCutAllowedByAtomicOps prog hi then return none
  if dm.maxCons[hi - 1]! < hi then return none

  let mut rtInVids : Array ValueId := #[]
  let mut hasStaticIn : Bool := false
  for ni in [lo : hi] do
    for iv in prog.graph.nodes[ni]!.inputs do
      let inSlice := match ft.prodOf.getD iv none with
        | some pIdx => lo <= pIdx && pIdx < hi
        | none => false
      if !inSlice then
        if ft.isStatic.getD iv false then
          hasStaticIn := true
        else if !rtInVids.contains iv then
          rtInVids := rtInVids.push iv
        if rtInVids.size > maxStageInputs then return none
  let avail := if hasStaticIn then 2 else 3
  let physIn :=
    if rtInVids.isEmpty then (if hasStaticIn then 1 else 0)
    else min rtInVids.size avail + (if hasStaticIn then 1 else 0)
  if physIn == 0 then return none

  let mut outCount : Nat := 0
  let mut outBytes : Nat := 0
  for ni in [lo : hi] do
    if dm.maxCons[ni]! >= hi then
      if dm.nodeRequiresScratchPad[ni]! then return none
      outCount := outCount + 1
      outBytes := outBytes + dm.nodeOutBytes[ni]!
  if outCount == 0 || !packedOutBytesFitSurface outBytes then return none
  return some (physIn, outCount, outBytes)

/-- Compute total aligned FP16 tensor bytes crossing `cut` from `[lo, cut)` (including all live
    outputs of `[lo, cut)` plus any non-static prior/graph-input tensors consumed on BOTH sides
    of `cut`, so cutting right after a tiny consumer of a large prior activation is not rewarded). -/
private def crossCutBytesFast (prog : AneProgram) (ft : FastCutTables)
    (lo cut hi leftOutBytes : Nat) : Nat := Id.run do
  let mut usedLeftPrior : Array ValueId := #[]
  for ni in [lo : cut] do
    for iv in prog.graph.nodes[ni]!.inputs do
      if !ft.isStatic.getD iv false then
        let isPrior := match ft.prodOf.getD iv none with
          | some pIdx => pIdx < lo
          | none => true
        if isPrior && !usedLeftPrior.contains iv then
          usedLeftPrior := usedLeftPrior.push iv
  if usedLeftPrior.isEmpty then
    return leftOutBytes
  let mut seenShared : Array ValueId := #[]
  let mut sharedBytes : Nat := 0
  for ci in [cut : hi] do
    for iv in prog.graph.nodes[ci]!.inputs do
      if usedLeftPrior.contains iv && !seenShared.contains iv then
        seenShared := seenShared.push iv
        sharedBytes := sharedBytes + ft.vidBytes.getD iv 0
  return leftOutBytes + sharedBytes

private def evalCutCandidate (prog : AneProgram) (dm : DagMeta) (ft : FastCutTables)
    (lo hi cut : Nat) (best? : Option (Nat × Nat × Nat)) : Option (Nat × Nat × Nat) :=
  if isCutAllowedByAtomicOps prog cut && dm.maxCons[cut - 1]! >= cut then
    match evalIntervalFast prog dm ft lo cut, evalIntervalFast prog dm ft cut hi with
    | some (_, _, leftOutBytes), some _ =>
      let cBytes := crossCutBytesFast prog ft lo cut hi leftOutBytes
      let leftLen := cut - lo
      let rightLen := hi - cut
      let imbal := if leftLen >= rightLen then leftLen - rightLen else rightLen - leftLen
      let isBetter := match best? with
        | none => true
        | some (_, bBytes, bImbal) =>
          cBytes < bBytes || (cBytes == bBytes && imbal < bImbal)
      if isBetter then some (cut, cBytes, imbal) else best?
    | _, _ => best?
  else
    best?

private def chooseBestBisectCutWithCap (prog : AneProgram) (dm : DagMeta) (ft : FastCutTables)
    (lo hi : Nat) (taskCap? : Option Nat := none) : Option Nat := Id.run do
  if hi <= lo + 1 || hi > dm.n then
    return none
  if dm.maxCons[hi - 1]! < hi then
    return none
  let len := hi - lo
  let margin := max 1 (len / 4)
  let balLo := lo + margin
  let balHi := hi - margin
  -- Tier 1: When `len` exceeds the per-stage task cap, align the cut with the minimum stage
  -- count `k = ceil(len / cap)` (`kL = k / 2`, `kR = k - kL`) intersected with the balanced
  -- window `[balLo, balHi]` so both halves stay balanced and achieve minimum stage count.
  if let some cap := taskCap? then
    if cap > 0 && len > cap then
      let k := (len + cap - 1) / cap
      let kL := k / 2
      let kR := k - kL
      let capLo := max (lo + 1) (hi - kR * cap)
      let capHi := min (hi - 1) (lo + kL * cap)
      let wLo := max balLo capLo
      let wHi := min balHi capHi
      if wLo <= wHi then
        let mut bestCap? : Option (Nat × Nat × Nat) := none
        for cut in [wLo : wHi + 1] do
          bestCap? := evalCutCandidate prog dm ft lo hi cut bestCap?
        if let some (c, _, _) := bestCap? then
          return some c
  -- Tier 2: Prefer balanced cuts inside `[lo + max 1 (len/4), hi - max 1 (len/4)]` to prevent
  -- degenerate 1-node/tail splits.
  let mut best? : Option (Nat × Nat × Nat) := none
  for cut in [balLo : balHi + 1] do
    best? := evalCutCandidate prog dm ft lo hi cut best?
  if let some (c, _, _) := best? then
    return some c
  -- Tier 3: Fallback to the outer ranges only when no valid cut exists inside the balanced window.
  for cut in [lo + 1 : balLo] do
    best? := evalCutCandidate prog dm ft lo hi cut best?
  for cut in [balHi + 1 : hi] do
    best? := evalCutCandidate prog dm ft lo hi cut best?
  return best?.map fun (c, _, _) => c

private def chooseBestBisectCutWithMeta (prog : AneProgram) (dm : DagMeta) (lo hi : Nat) :
    Option Nat :=
  chooseBestBisectCutWithCap prog dm (buildFastCutTables prog dm) lo hi none

/-- Choose the lowest-byte-volume valid bisection cut `cut ∈ (lo, hi)` (breaking ties by
    preferring balanced node counts nearest the midpoint `(lo + hi) / 2`).
    Pass precomputed `dm?` to reuse `DagMeta` across repeated bisection calls. -/
def chooseBestBisectCut (prog : AneProgram) (lo hi : Nat) (dm? : Option DagMeta := none) :
    Except String (Option Nat) := do
  let dm ← match dm? with
    | some m => pure m
    | none => buildDagMeta prog
  pure (chooseBestBisectCutWithMeta prog dm lo hi)

/-- Exact `O(k * n^2)` dynamic program finding the minimum-boundary-byte `k`-stage topological
    partition of `prog` (breaking ties by sum of squared deviations from balanced size `n / k`).
    All stages satisfy `1 <= inputs <= 3`, `1 <= outputs`, ABI v3 packed output limits, no
    scratch-padded `.dmaView` live stage outputs, and atomic multi-slice matmul grouping. -/
private def findBestKWayPartitionDP (prog : AneProgram) (dm : DagMeta) (k : Nat) :
    Except String (Array Nat) := do
  let n := dm.n
  if k == 0 then throw "partition: stage count must be >= 1"
  if k == 1 then return #[0, n]
  if n < k then throw s!"partition: requested {k} stages, but graph only has {n} nodes"

  -- Precompute all valid stages `(lo, hi)` with incremental `O(1)` output tracking and early break
  -- when `stageInputs.size > maxStageInputs`.
  -- `validFrom[lo]` holds `(hi, outBytes, sqDev)` for each valid stage `[lo, hi)`.
  let mut validFrom : Array (Array (Nat × Nat × Nat)) := Array.replicate n #[]
  for lo in [:n] do
    if lo > 0 && !isCutAllowedByAtomicOps prog lo then
      continue
    let mut rtInVids : Array ValueId := #[]
    let mut hasStaticIn : Bool := false
    let mut outCount : Nat := 0
    let mut outBytes : Nat := 0
    let mut liveScratchPadCount : Nat := 0
    let mut edges : Array (Nat × Nat × Nat) := #[]
    for hi in [lo + 1 : n + 1] do
      let cur := hi - 1
      let nd := prog.graph.nodes[cur]!
      let mut tooManyInputs := false
      for iv in nd.inputs do
        let inSlice := match lookupAssoc dm.vidProdNode iv with
          | some pIdx => lo <= pIdx && pIdx < cur
          | none => false
        if !inSlice then
          if isStaticInputVid prog iv then
            hasStaticIn := true
          else if !rtInVids.contains iv then
            rtInVids := rtInVids.push iv
          if rtInVids.size > maxStageInputs then
            tooManyInputs := true
      if tooManyInputs then
        break
      for ej in dm.expireAt[cur]! do
        if ej >= lo then
          outCount := outCount - 1
          outBytes := outBytes - dm.nodeOutBytes[ej]!
          if dm.nodeRequiresScratchPad[ej]! then
            liveScratchPadCount := liveScratchPadCount - 1
      if dm.maxCons[cur]! >= hi then
        outCount := outCount + 1
        outBytes := outBytes + dm.nodeOutBytes[cur]!
        if dm.nodeRequiresScratchPad[cur]! then
          liveScratchPadCount := liveScratchPadCount + 1
      let hiCutOk := hi == n || isCutAllowedByAtomicOps prog hi
      let tailLive := dm.maxCons[cur]! >= hi
      let avail := if hasStaticIn then 2 else 3
      let physIn :=
        if rtInVids.isEmpty then (if hasStaticIn then 1 else 0)
        else min rtInVids.size avail + (if hasStaticIn then 1 else 0)
      if hiCutOk && tailLive && liveScratchPadCount == 0 && physIn > 0 && outCount >= 1 && packedOutBytesFitSurface outBytes then
        let len := hi - lo
        let diff := if k * len >= n then k * len - n else n - k * len
        let sqDev := diff * diff
        edges := edges.push (hi, outBytes, sqDev)
    validFrom := validFrom.set! lo edges

  -- `dp[s][pos]` = `some (totalOutBytes, totalSqDev, prevLo)` for `s` stages covering `[0, pos)`.
  let mut dp : Array (Array (Option (Nat × Nat × Nat))) :=
    Array.replicate (k + 1) (Array.replicate (n + 1) none)
  dp := dp.set! 0 ((dp[0]!).set! 0 (some (0, 0, 0)))

  for s in [1 : k + 1] do
    let prevRow := dp[s - 1]!
    let mut curRow : Array (Option (Nat × Nat × Nat)) := Array.replicate (n + 1) none
    for lo in [:n] do
      if let some (pBytes, pSq, _) := prevRow[lo]! then
        for (hi, eBytes, eSq) in validFrom[lo]! do
          -- Require enough remaining nodes for remaining stages `k - s`
          if n - hi >= k - s then
            let cBytes := pBytes + eBytes
            let cSq := pSq + eSq
            let isBetter := match curRow[hi]! with
              | none => true
              | some (bBytes, bSq, _) =>
                cBytes < bBytes || (cBytes == bBytes && cSq < bSq)
            if isBetter then
              curRow := curRow.set! hi (some (cBytes, cSq, lo))
    dp := dp.set! s curRow

  if dp[k]![n]!.isNone then
    throw s!"partition: no valid {k}-stage topological partition satisfies 1..{maxStageInputs} inputs per stage"

  -- Reconstruct cut boundaries backwards from `(k, n)` to `(0, 0)`
  let mut revBounds : Array Nat := #[n]
  let mut curPos := n
  for step in [:k] do
    let s := k - step
    match dp[s]![curPos]! with
    | some (_, _, prevLo) =>
      revBounds := revBounds.push prevLo
      curPos := prevLo
    | none =>
      throw s!"partition: internal DP reconstruction error at stage {s}, pos {curPos}"

  let mut bounds : Array Nat := Array.mkEmpty revBounds.size
  for i in [:revBounds.size] do
    bounds := bounds.push revBounds[revBounds.size - 1 - i]!
  pure bounds

/-- Greedy recursive bisection fallback for very large graphs (`n > 512`) under fixed `.stages k`. -/
private def findBestKWayPartitionGreedy (prog : AneProgram) (dm : DagMeta) (k : Nat) :
    Except String (Array Nat) := do
  let n := dm.n
  if k == 0 then throw "partition: stage count must be >= 1"
  if k == 1 then return #[0, n]
  if n < k then throw s!"partition: requested {k} stages, but graph only has {n} nodes"

  let mut intervals : Array (Nat × Nat) := #[(0, n)]
  for _ in [:k - 1] do
    -- Split the largest splittable interval at its lowest-byte-volume valid cut
    let mut chosenIdx? : Option (Nat × Nat × Nat) := none  -- (idx, len, cut)
    for idx in [:intervals.size] do
      let (lo, hi) := intervals[idx]!
      let len := hi - lo
      if len >= 2 then
        if let some cut ← chooseBestBisectCut prog lo hi (some dm) then
          let isBetter := match chosenIdx? with
            | none => true
            | some (_, bestLen, _) => len > bestLen
          if isBetter then
            chosenIdx? := some (idx, len, cut)
    let some (idx, _, cut) := chosenIdx?
      | throw s!"partition: cannot split graph into {k} valid stages (stuck at {intervals.size} stages)"
    let (lo, hi) := intervals[idx]!
    let mut nextIntervals : Array (Nat × Nat) := Array.mkEmpty (intervals.size + 1)
    for j in [:intervals.size] do
      if j == idx then
        nextIntervals := nextIntervals.push (lo, cut)
        nextIntervals := nextIntervals.push (cut, hi)
      else
        nextIntervals := nextIntervals.push intervals[j]!
    intervals := nextIntervals

  let mut bounds : Array Nat := #[0]
  for (_, hi) in intervals do
    bounds := bounds.push hi
  pure bounds

/-- Find optimal `k`-stage topological partition cut boundaries `#[0, c_1, ..., n]`. -/
def findKWayPartitionBounds (prog : AneProgram) (k : Nat) (dm? : Option DagMeta := none) :
    Except String (Array Nat) := do
  let dm ← match dm? with
    | some m => pure m
    | none => buildDagMeta prog
  if dm.n <= 512 then
    findBestKWayPartitionDP prog dm k
  else
    findBestKWayPartitionGreedy prog dm k

-- ============================================================================
-- Compilation Drivers (`compilePartitionedAneProgramWithMaxTasks` / `compilePartitionedAneProgram`)
-- ============================================================================

/-- Concatenate per-stage `staticConstBytes` into a single 64B-aligned `constantsBlob` and
    append `.staticConst off bytes` to `st.inputRefs` for every stage that has static constants. -/
private def attachStageConstantsBlob (stages : Array CompiledStage) :
    Array CompiledStage × ByteArray := Id.run do
  let mut blob := ByteArray.empty
  let mut out : Array CompiledStage := Array.mkEmpty stages.size
  for st in stages do
    let cb := st.compiled.machine.staticConstBytes
    if cb.isEmpty then
      out := out.push st
    else
      let padLen := (dmaLineBytes - (blob.size % dmaLineBytes)) % dmaLineBytes
      if padLen > 0 then
        blob := blob ++ ByteArray.mk (Array.replicate padLen 0)
      let off := blob.size
      blob := blob ++ cb
      out := out.push { st with inputRefs := st.inputRefs.push (.staticConst off cb.size) }
  (out, blob)

private def buildMonolithicPartitioned
    (prog : AneProgram) (finalAne : AneProgram) (cm : CompiledMachineProgram) :
    Except String PartitionedProgram := do
  let chainInputs ← buildChainInputs prog
  let g := prog.graph
  let mut outInfos : Array StageOutputInfo := Array.mkEmpty g.outputs.size
  let mut chainOuts : Array ChainOutputRef := Array.mkEmpty g.outputs.size
  let meta? := (buildDagMeta prog).toOption
  for oi in [:g.outputs.size] do
    let ov := g.outputs[oi]!
    let sh : Shape4D :=
      match cm.machine.outputs[oi]? with
      | some slot => slot.shape
      | none =>
        match meta?.bind (fun m => lookupAssoc m.vidShape ov) with
        | some s => s
        | none => { n := 1, c := 1, h := 1, w := 1 }
    let rawNm := prog.outputNames.getD oi ""
    let nm :=
      if !rawNm.isEmpty then rawNm
      else match cm.machine.outputs[oi]? with
        | some slot => if !slot.name.isEmpty then slot.name else if g.outputs.size == 1 then "y" else s!"y{oi}"
        | none => if g.outputs.size == 1 then "y" else s!"y{oi}"
    outInfos := outInfos.push { vid := ov, name := nm, shape := sh }
    chainOuts := chainOuts.push { name := nm, stageIdx := 0, stageName := "stage_0", outputIdx := oi }

  let rtCount := (runtimeGraphInputs prog).size
  let baseRefs ← packStageRuntimeInputRefs prog ((Array.range rtCount).map StageInputLeafRef.graphInput)
  let st : CompiledStage := {
    stageIdx := 0
    name := "stage_0"
    startIdx := 0
    endIdx := g.nodes.size
    slicedProgram := prog
    aneProgram := finalAne
    compiled := cm
    inputRefs := baseRefs
    outputs := outInfos
  }
  let (finalStages, blob) := attachStageConstantsBlob #[st]
  pure {
    target := g.target
    inputs := chainInputs
    stages := finalStages
    outputs := chainOuts
    constantsBlob := blob
  }

private def checkStageTaskCap (cm : CompiledMachineProgram) (maxTasks? : Option Nat) :
    Except String Unit :=
  match maxTasks? with
  | none => pure ()
  | some cap =>
    if cm.verifySummary.total > cap then
      throw s!"stage has {cm.verifySummary.total} tasks, exceeding maxTasks cap {cap}"
    else
      pure ()

private def validatePartitionableForMultiStage (prog : AneProgram) : Except String DagMeta := do
  let g := prog.graph
  if g.nodes.isEmpty then
    throw "partition: cannot partition a graph with 0 nodes"
  let dm ← buildDagMeta prog
  for oi in [:g.outputs.size] do
    let ov := g.outputs[oi]!
    if (lookupAssoc dm.vidProdNode ov).isNone then
      throw s!"partition: graph output[{oi}] (%{ov}) is a pass-through graph input with no producing node"
  pure dm

private def assemblePartitionedProgram
    (prog : AneProgram) (dm : DagMeta) (bounds : Array Nat)
    (resolveStage : SlicedStage → Except String (AneProgram × CompiledMachineProgram)) :
    Except String PartitionedProgram := do
  let chainInputs ← buildChainInputs prog
  let (slicedStages, chainOuts) ← sliceAllStages prog bounds (some dm)
  let mut compiledStages : Array CompiledStage := Array.mkEmpty slicedStages.size
  for st in slicedStages do
    let (finalAne, cm) ← resolveStage st
    compiledStages := compiledStages.push {
      stageIdx := st.stageIdx
      name := st.name
      startIdx := st.startIdx
      endIdx := st.endIdx
      slicedProgram := st.program
      aneProgram := finalAne
      compiled := cm
      inputRefs := st.inputRefs
      outputs := st.outputs
    }
  let (finalStages, blob) := attachStageConstantsBlob compiledStages
  pure {
    target := prog.graph.target
    inputs := chainInputs
    stages := finalStages
    outputs := chainOuts
    constantsBlob := blob
  }

private def compileStageList
    (prog : AneProgram) (dm : DagMeta) (bounds : Array Nat)
    (stripMode : StripMode) (allowSequenceWStrip : Bool)
    (maxTasks? : Option Nat) : Except String PartitionedProgram :=
  assemblePartitionedProgram prog dm bounds fun st => do
    let (finalAne, cm) ← match compileAneProgram st.program stripMode allowSequenceWStrip with
      | .ok res => pure res
      | .error err =>
        throw s!"partition: {st.name} (nodes [{st.startIdx}, {st.endIdx})) failed to compile: {err}"
    checkStageTaskCap cm maxTasks?
    pure (finalAne, cm)

/-- Partition and compile an `AneProgram` with an optional per-stage task cap (`maxTasks?`).
    - `.off`: compile monolithically (`1` stage).
    - `.auto`: try monolithic compilation first (zero regression if it fits within hardware & `maxTasks?`);
      if it fails, recursively bisect failing stages at the lowest-byte-volume valid cut until every
      stage compiles and passes formal `verifyHwxTasksSummary` + translation validation!
    - `.stages k`: find an optimal `k`-stage topological partition and compile all `k` stages. -/
def compilePartitionedAneProgramWithMaxTasks
    (prog : AneProgram)
    (mode : PartitionMode)
    (stripMode : StripMode := .off)
    (allowSequenceWStrip : Bool := true)
    (maxTasks? : Option Nat := none) : Except String PartitionedProgram := do
  match mode with
  | .off =>
    let (finalAne, cm) ← compileAneProgram prog stripMode allowSequenceWStrip
    checkStageTaskCap cm maxTasks?
    buildMonolithicPartitioned prog finalAne cm

  | .stages k =>
    if k == 0 then
      throw "partition: stage count must be >= 1"
    if k == 1 then
      let (finalAne, cm) ← compileAneProgram prog stripMode allowSequenceWStrip
      checkStageTaskCap cm maxTasks?
      buildMonolithicPartitioned prog finalAne cm
    else
      let dm ← validatePartitionableForMultiStage prog
      let bounds ← findKWayPartitionBounds prog k (some dm)
      compileStageList prog dm bounds stripMode allowSequenceWStrip maxTasks?

  | .auto =>
    -- 1. Try monolithic compilation first (zero regression for graphs that already fit!)
    let monoAttempt : Except String (AneProgram × CompiledMachineProgram) := do
      let (finalAne, cm) ← compileAneProgram prog stripMode allowSequenceWStrip
      checkStageTaskCap cm maxTasks?
      pure (finalAne, cm)
    match monoAttempt with
    | .ok (finalAne, cm) =>
      return ← buildMonolithicPartitioned prog finalAne cm
    | .error monoErr =>
      let n := prog.graph.nodes.size
      if n < 2 then
        throw monoErr
      let dm ← match validatePartitionableForMultiStage prog with
        | .ok dm => pure dm
        | .error pErr =>
          throw s!"monolithic compilation failed ({monoErr}); auto-partition cannot partition graph ({pErr})"

      -- 2. Recursively bisect failing intervals at the lowest-byte-volume valid balanced cut.
      --    Fuel `2 * n` strictly bounds total splits (at most `n - 1` splits + `n` compilations).
      let ft := buildFastCutTables prog dm
      let hasAnyConv := prog.graph.nodes.any fun nd =>
        match nd.op with
        | .neConv .. => true
        | _ => false
      let bisectCap : Nat := match maxTasks? with
        | none => if hasAnyConv then 255 else 256
        | some cap => if hasAnyConv && cap > 1 then cap - 1 else cap
      let mut intervals : Array (Nat × Nat) := #[(0, n)]
      let mut cache : Array ((Nat × Nat) × AneProgram × CompiledMachineProgram) := #[]
      let mut failedIntervals : Array (Nat × Nat) := #[(0, n)]
      let lookupCache := fun (c : Array ((Nat × Nat) × AneProgram × CompiledMachineProgram))
          (iv : Nat × Nat) =>
        (c.find? fun e => e.1 == iv).map Prod.snd

      let mut done := false
      for _ in [:2 * n + 1] do
        -- Find first uncompiled interval
        let mut nextIdx? : Option Nat := none
        for idx in [:intervals.size] do
          if (lookupCache cache intervals[idx]!).isNone then
            nextIdx? := some idx
            break
        match nextIdx? with
        | none =>
          done := true
          break
        | some idx =>
          let (lo, hi) := intervals[idx]!
          let stageAttempt : Except String (AneProgram × CompiledMachineProgram) :=
            if lo == 0 && hi == n then
              .error monoErr
            else do
              let (stageProg, _, _) ← sliceAneStageProgram prog lo hi (computeStageOutputIds prog lo hi) (some dm)
              let (finalAne, cm) ← compileAneProgram stageProg stripMode allowSequenceWStrip
              checkStageTaskCap cm maxTasks?
              pure (finalAne, cm)
          match stageAttempt with
          | .ok (finalAne, cm) =>
            cache := cache.push ((lo, hi), finalAne, cm)
          | .error stageErr =>
            if !failedIntervals.contains (lo, hi) then
              failedIntervals := failedIntervals.push (lo, hi)
            if hi - lo <= 1 then
              throw s!"auto-partition: single-node stage [{lo}, {hi}) failed to compile: {stageErr}"
            match chooseBestBisectCutWithCap prog dm ft lo hi (some bisectCap) with
            | none =>
              throw s!"auto-partition: no valid cut inside nodes [{lo}, {hi}) satisfies 1..{maxStageInputs} inputs (last error: {stageErr})"
            | some cut =>
              let mut nextIntervals : Array (Nat × Nat) := Array.mkEmpty (intervals.size + 1)
              for j in [:intervals.size] do
                if j == idx then
                  nextIntervals := nextIntervals.push (lo, cut)
                  nextIntervals := nextIntervals.push (cut, hi)
                else
                  nextIntervals := nextIntervals.push intervals[j]!
              intervals := nextIntervals

      if !done then
        throw s!"auto-partition: exceeded bisection budget for graph of {n} nodes"

      -- 3. Post-bisection adjacent-stage coalescing pass: greedily merge the smallest-task
      --    adjacent pair `[a, b) + [b, c)` whenever `[a, c)` is valid and compiles cleanly
      --    within task/L2/surface budgets. Never increases stage count and skips any interval
      --    already known to fail or exceeding the effective per-stage task cap.
      let effTaskCap : Nat := maxTasks?.getD 256
      let ftCoal := ft
      let coalBudget := 3 * intervals.size + 1
      for _ in [:coalBudget] do
        if intervals.size <= 1 then
          break
        -- Pick eligible adjacent pair with smallest `(tasksL + tasksR, min tasksL tasksR)`.
        let mut bestPair? : Option (Nat × Nat × Nat × Nat × Nat) := none
        for idx in [:intervals.size - 1] do
          let (lo, mid) := intervals[idx]!
          let (_, hi) := intervals[idx + 1]!
          if !failedIntervals.contains (lo, hi) then
            match lookupCache cache (lo, mid), lookupCache cache (mid, hi) with
            | some (_, cmL), some (_, cmR) =>
              let tL := cmL.verifySummary.total
              let tR := cmR.verifySummary.total
              let estTasks := tL + tR
              let minSide := min tL tR
              if estTasks <= effTaskCap && (evalIntervalFast prog dm ftCoal lo hi).isSome then
                let isBetter := match bestPair? with
                  | none => true
                  | some (_, _, _, bSum, bMin) =>
                    estTasks < bSum || (estTasks == bSum && minSide < bMin)
                if isBetter then
                  bestPair? := some (idx, lo, hi, estTasks, minSide)
            | _, _ => pure ()
        match bestPair? with
        | none => break
        | some (mergeIdx, lo, hi, _, _) =>
          let mergedAttempt : Except String (AneProgram × CompiledMachineProgram) :=
            match lookupCache cache (lo, hi) with
            | some cached => pure cached
            | none => do
              let (stageProg, _, _) ← sliceAneStageProgram prog lo hi (computeStageOutputIds prog lo hi) (some dm)
              let (finalAne, cm) ← compileAneProgram stageProg stripMode allowSequenceWStrip
              checkStageTaskCap cm maxTasks?
              pure (finalAne, cm)
          match mergedAttempt with
          | .ok (finalAne, cm) =>
            if (lookupCache cache (lo, hi)).isNone then
              cache := cache.push ((lo, hi), finalAne, cm)
            let mut nextIntervals : Array (Nat × Nat) := Array.mkEmpty (intervals.size - 1)
            for j in [:intervals.size] do
              if j == mergeIdx then
                nextIntervals := nextIntervals.push (lo, hi)
              else if j == mergeIdx + 1 then
                pure ()
              else
                nextIntervals := nextIntervals.push intervals[j]!
            intervals := nextIntervals
          | .error _ =>
            failedIntervals := failedIntervals.push (lo, hi)

      -- Assemble final wired `PartitionedProgram` from cached compiled stages
      let mut bounds : Array Nat := #[0]
      for (_, hi) in intervals do
        bounds := bounds.push hi
      assemblePartitionedProgram prog dm bounds fun st => do
        let some (finalAne, cm) := lookupCache cache (st.startIdx, st.endIdx)
          | throw s!"auto-partition: internal error: missing compiled stage [{st.startIdx}, {st.endIdx})"
        pure (finalAne, cm)

/-- Partition and compile an `AneProgram` under `mode` (`.off`, `.auto`, or `.stages k`). -/
def compilePartitionedAneProgram
    (prog : AneProgram)
    (mode : PartitionMode)
    (stripMode : StripMode := .off)
    (allowSequenceWStrip : Bool := true) : Except String PartitionedProgram :=
  compilePartitionedAneProgramWithMaxTasks prog mode stripMode allowSequenceWStrip none

-- ============================================================================
-- `chain.json` Manifest Renderer (`vane-runner run-chain` Schema v1)
-- ============================================================================

private def hexDigitLower (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat (48 + d) else Char.ofNat (87 + d)

private def escapeJsonStr (s : String) : String :=
  s.foldl (fun acc c =>
    match c with
    | '"' => acc ++ "\\\""
    | '\\' => acc ++ "\\\\"
    | '\n' => acc ++ "\\n"
    | '\r' => acc ++ "\\r"
    | '\t' => acc ++ "\\t"
    | _ =>
      let code := c.toNat
      if code < 0x20 then
        let hi := hexDigitLower (code / 16)
        let lo := hexDigitLower (code % 16)
        ((acc ++ "\\u00").push hi).push lo
      else
        acc.push c
  ) ""

/-- Render `chain.json` matching `vane-runner run-chain` schema v1 exactly. -/
def renderChainManifestJson (part : PartitionedProgram) : String :=
  let inputItems := part.inputs.toList.map fun inp =>
    "    {\"name\": \"" ++ escapeJsonStr inp.name ++ "\", \"bytes\": " ++ toString inp.bytes ++ "}"
  let renderPackedSlot (sl : StageInputSlot) : String :=
    match sl.src with
    | .graphInput gi =>
      "{\"from\": \"input\", \"index\": " ++ toString gi ++
      ", \"dst_offset\": " ++ toString sl.offsetBytes ++
      ", \"bytes\": " ++ toString sl.byteSize ++ "}"
    | .stageOutput srcStage srcOut =>
      let outField := if srcOut == 0 then "" else ", \"output\": " ++ toString srcOut
      "{\"from\": \"stage\", \"stage\": \"stage_" ++ toString srcStage ++ "\"" ++
      outField ++
      ", \"dst_offset\": " ++ toString sl.offsetBytes ++
      ", \"bytes\": " ++ toString sl.byteSize ++ "}"
  let stageItems := part.stages.toList.map fun st =>
    let refItems := st.inputRefs.toList.map fun
      | .graphInput idx =>
        "        {\"from\": \"input\", \"index\": " ++ toString idx ++ "}"
      | .stageOutput srcStage srcOut =>
        "        {\"from\": \"stage\", \"stage\": \"stage_" ++ toString srcStage ++
        "\", \"output\": " ++ toString srcOut ++ "}"
      | .staticConst off sz =>
        "        {\"from\": \"const\", \"offset\": " ++ toString off ++
        ", \"bytes\": " ++ toString sz ++ "}"
      | .packed _ slots =>
        "        {\"from\": \"packed\", \"slots\": [" ++
        String.intercalate ", " (slots.toList.map renderPackedSlot) ++ "]}"
    let stNm := escapeJsonStr st.name
    "    {\n" ++
    "      \"name\": \"" ++ stNm ++ "\",\n" ++
    "      \"hwx\": \"" ++ stNm ++ "/program.hwx\",\n" ++
    "      \"manifest\": \"" ++ stNm ++ "/manifest.json\",\n" ++
    "      \"inputs\": [\n" ++
    String.intercalate ",\n" refItems ++ "\n" ++
    "      ]\n" ++
    "    }"
  let outputItems := part.outputs.toList.map fun o =>
    "    {\"name\": \"" ++ escapeJsonStr o.name ++
    "\", \"stage\": \"" ++ escapeJsonStr o.stageName ++
    "\", \"output\": " ++ toString o.outputIdx ++ "}"
  let constLines :=
    if part.constantsBlob.isEmpty then ""
    else
      "  \"constants\": \"constants.bin\",\n" ++
      "  \"constants_bytes\": " ++ toString part.constantsBlob.size ++ ",\n"
  "{\n" ++
  "  \"version\": 1,\n" ++
  constLines ++
  "  \"inputs\": [\n" ++
  String.intercalate ",\n" inputItems ++ "\n" ++
  "  ],\n" ++
  "  \"stages\": [\n" ++
  String.intercalate ",\n" stageItems ++ "\n" ++
  "  ],\n" ++
  "  \"outputs\": [\n" ++
  String.intercalate ",\n" outputItems ++ "\n" ++
  "  ]\n" ++
  "}\n"

end Vane.Backend.Partition
