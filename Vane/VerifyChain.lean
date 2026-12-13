module

public import Vane.Backend.Partition
public import Vane.Spec.DagAneDesc
import Vane.Backend.ValidateStripDag
import Vane.Backend.ValidateWStripDag

public section

/-!
# Multi-Stage Chain Translation Validator & Sealed `VerifiedChain`

Independent computable translation validator (`validatePartitionedChain`) verifying that a
`PartitionedProgram` faithfully partitions, slices, wires, and compiles an `AneProgram` into
a DAG of independently HWX-verified stages, together with a type-sealed `VerifiedChain` wrapper
whose constructor is private to this module.

Does NOT touch `Vane/Verify.lean`, keeping the HWX static-safety TCB import closure strictly
unchanged.
-/

namespace Vane.VerifyChain

open Vane.TaskStream
open Vane.Hwx
open Vane.Verify
open Vane.View
open Vane.IR
open Vane.Ane
open Vane.Backend.SyncAndEmit
open Vane.Backend.Partition
open Vane.Backend.ValidateDag
open Vane.Backend.ValidateStripDag
open Vane.Backend.ValidateWStripDag
open Vane.Spec

/-- Pure structural equality on `Target`. -/
def targetEq : Target → Target → Bool
  | .h16, .h16 => true
  | .h17, .h17 => true
  | _, _ => false

/-- Pure structural equality on `SurfaceDirection`. -/
def surfaceDirEq : SurfaceDirection → SurfaceDirection → Bool
  | .input, .input => true
  | .output, .output => true
  | _, _ => false

/-- Pure structural equality on `Option α` parameterized by element comparator `eq`. -/
def optEqWith {α : Type} (eq : α → α → Bool) : Option α → Option α → Bool
  | none, none => true
  | some x, some y => eq x y
  | _, _ => false

/-- Pure structural equality on `List α` parameterized by element comparator `eq`. -/
def listEqWith {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | x :: xs, y :: ys => eq x y && listEqWith eq xs ys
  | _, _ => false

/-- Pure structural equality on `Array α` parameterized by element comparator `eq`. -/
def arrayEqWith {α : Type} (eq : α → α → Bool) (a b : Array α) : Bool :=
  a.size == b.size && listEqWith eq a.toList b.toList

/-- Pure structural equality comparing every field of `SectionInfo`. -/
def sectionInfoEq (a b : SectionInfo) : Bool :=
  a.ordinal == b.ordinal &&
  a.sectName == b.sectName &&
  a.segName == b.segName &&
  a.addr == b.addr &&
  a.size == b.size &&
  a.offset == b.offset &&
  a.align == b.align &&
  a.reloff == b.reloff &&
  a.nreloc == b.nreloc &&
  a.flags == b.flags

/-- Pure structural equality comparing every field of `ValidatedSurface`. -/
def validatedSurfaceEq (a b : ValidatedSurface) : Bool :=
  a.shortName == b.shortName &&
  a.symbolName == b.symbolName &&
  surfaceDirEq a.direction b.direction &&
  a.n == b.n &&
  a.channels == b.channels &&
  a.height == b.height &&
  a.width == b.width &&
  a.rowStride == b.rowStride &&
  a.planeStride == b.planeStride &&
  a.batchStride == b.batchStride &&
  a.span == b.span &&
  sectionInfoEq a.sect b.sect &&
  a.vmSize == b.vmSize

/-- Pure structural equality comparing every field of `TaskStreamInfo`. -/
def taskStreamInfoEq (a b : TaskStreamInfo) : Bool :=
  a.prologue == b.prologue &&
  a.taskCount == b.taskCount &&
  a.recordCount == b.recordCount &&
  a.recordLimit == b.recordLimit &&
  a.barSlots == b.barSlots &&
  a.payloadSites == b.payloadSites

/-- Pure structural equality comparing every field of `HwxInfo`. -/
def hwxInfoEq (a b : HwxInfo) : Bool :=
  targetEq a.target b.target &&
  sectionInfoEq a.textSection b.textSection &&
  sectionInfoEq a.constSection b.constSection &&
  optEqWith sectionInfoEq a.kernelSection b.kernelSection &&
  optEqWith sectionInfoEq a.scratchSection b.scratchSection &&
  a.scratchVmSize == b.scratchVmSize &&
  a.scratchUsable == b.scratchUsable &&
  arrayEqWith validatedSurfaceEq a.surfaces b.surfaces &&
  a.programDescOffset == b.programDescOffset &&
  a.programDescSize == b.programDescSize &&
  a.programDescBytes.data == b.programDescBytes.data &&
  a.barTableOffset == b.barTableOffset &&
  taskStreamInfoEq a.taskStream b.taskStream &&
  a.records == b.records &&
  a.workHint == b.workHint &&
  a.relocCount == b.relocCount &&
  a.relocPatchOffsets == b.relocPatchOffsets &&
  a.ident == b.ident &&
  a.noteVersion == b.noteVersion

/-- Cumulative packed byte offset of logical output `oi` inside a stage's packed HWX output
    surface, computed directly from `outs : Array StageOutputInfo`. -/
def stagePackedOutOffset (outs : Array StageOutputInfo) (oi : Nat) : Nat :=
  let rec go (j acc : Nat) : Nat :=
    if h : j < min oi outs.size then
      have hj : j < outs.size := Nat.lt_of_lt_of_le h (Nat.min_le_right _ _)
      go (j + 1) (acc + surfSpan (shape4DToDims outs[j].shape))
    else acc
  termination_by min oi outs.size - j
  go 0 0

/-- Guard helper returning `.ok ()` iff `cond = true`. -/
def guardChain (cond : Bool) (msg : String) : Except String Unit :=
  if cond then .ok () else .error msg

/-- `true` iff every `ValueId` in `vids` is distinct. -/
def allUniqueVids : List ValueId → Bool
  | [] => true
  | v :: rest => !rest.contains v && allUniqueVids rest

/-- `true` iff some `(ov, oty)` in `outs` has `ov == vid` and 4D shape equal to `sh`. -/
def nodeOutputsMatchShape (outs : List (ValueId × TensorType)) (vid : ValueId) (sh : Shape4D) : Bool :=
  match outs with
  | [] => false
  | (ov, oty) :: rest =>
    let hit : Bool :=
      if ov == vid then
        match tensorTypeToShape4D oty "verifyChain: node output" with
        | .ok osh => decide (osh = sh)
        | .error _ => false
      else false
    hit || nodeOutputsMatchShape rest vid sh

/-- `true` iff some node at index `ni ∈ [lo, hi)` produces `vid` with 4D shape `sh`. -/
def findNodeOutputShape (nodes : Array (IRNode AneOp)) (lo hi : Nat) (vid : ValueId)
    (sh : Shape4D) : Bool :=
  let rec go (ni : Nat) : Bool :=
    if h : ni < hi then
      let hit : Bool :=
        if hN : ni < nodes.size then
          nodeOutputsMatchShape nodes[ni].outputs.toList vid sh
        else false
      hit || go (ni + 1)
    else false
  termination_by hi - ni
  go lo

/-- Validate whole-graph inputs `ii .. prog.graph.inputs.size - 1` match `part.inputs` in shape
    and 64B-aligned FP16 surface byte span. -/
def validateChainInputsAux (prog : AneProgram) (part : PartitionedProgram) (ii : Nat) :
    Except String Unit :=
  if h : ii < prog.graph.inputs.size then do
    let (_, nm, ty) := prog.graph.inputs[ii]
    let sh ← tensorTypeToShape4D ty s!"verifyChain: input[{ii}] '{nm}'"
    guardChain (sh.n == 1)
      s!"verifyChain: input[{ii}] '{nm}' requires batch N=1 (got N={sh.n})"
    if hp : ii < part.inputs.size then
      let ci := part.inputs[ii]
      guardChain (ci.shape == sh)
        s!"verifyChain: input[{ii}] shape mismatch ({repr ci.shape} != {repr sh})"
      guardChain (ci.bytes == alignedSurfaceBytes4D sh)
        s!"verifyChain: input[{ii}] byte span {ci.bytes} != alignedSurfaceBytes4D {alignedSurfaceBytes4D sh}"
      validateChainInputsAux prog part (ii + 1)
    else
      .error s!"verifyChain: missing part.inputs[{ii}]"
  else .ok ()
termination_by prog.graph.inputs.size - ii

/-- Validate every input reference `j .. st.inputRefs.size - 1` of stage `i`, enforcing strict
    DAG acyclicity (`srcStage < i`), bounds, `ValueId` identity, and shape/type fidelity. -/
def validateStageInputRefsAux (prog : AneProgram) (part : PartitionedProgram)
    (i : Nat) (st : CompiledStage) (j : Nat) : Except String Unit :=
  if hj : j < st.inputRefs.size then do
    if hIn : j < st.slicedProgram.graph.inputs.size then
      let sIn := st.slicedProgram.graph.inputs[j]
      match st.inputRefs[j] with
      | .graphInput gi =>
        if hgi : gi < prog.graph.inputs.size then
          let gIn := prog.graph.inputs[gi]
          guardChain (sIn.1 == gIn.1)
            s!"verifyChain: {st.name}.inputRefs[{j}] ValueId %{sIn.1} != graphInput[{gi}] %{gIn.1}"
          guardChain (decide (sIn.2.2 = gIn.2.2))
            s!"verifyChain: {st.name}.inputRefs[{j}] type mismatch vs graphInput[{gi}]"
          validateStageInputRefsAux prog part i st (j + 1)
        else
          .error s!"verifyChain: {st.name}.inputRefs[{j}] graphInput index {gi} out of bounds ({prog.graph.inputs.size})"
      | .stageOutput srcStage srcOut =>
        if hsrc : srcStage < i ∧ srcStage < part.stages.size then
          let prodSt := part.stages[srcStage]
          if hso : srcOut < prodSt.outputs.size then
            let prodOut := prodSt.outputs[srcOut]
            guardChain (sIn.1 == prodOut.vid)
              s!"verifyChain: {st.name}.inputRefs[{j}] ValueId %{sIn.1} != stage_{srcStage}.outputs[{srcOut}] %{prodOut.vid}"
            let sInSh ← tensorTypeToShape4D sIn.2.2
              s!"verifyChain: {st.name}.inputRefs[{j}]"
            guardChain (decide (sInSh = prodOut.shape))
              s!"verifyChain: {st.name}.inputRefs[{j}] shape {repr sInSh} != stage_{srcStage}.outputs[{srcOut}] {repr prodOut.shape}"
            validateStageInputRefsAux prog part i st (j + 1)
          else
            .error s!"verifyChain: {st.name}.inputRefs[{j}] stage_{srcStage} output index {srcOut} out of bounds ({prodSt.outputs.size})"
        else
          .error s!"verifyChain: {st.name}.inputRefs[{j}] non-acyclic or out-of-bounds stage ref {srcStage} (stage {i})"
    else
      .error s!"verifyChain: {st.name} slicedProgram.graph.inputs shorter than inputRefs at {j}"
  else .ok ()
termination_by st.inputRefs.size - j

/-- Validate every output `oi .. st.outputs.size - 1` of stage `st` is produced by some node
    inside `[st.startIdx, st.endIdx)` with matching 4D shape. -/
def validateStageOutputsAux (prog : AneProgram) (st : CompiledStage) (oi : Nat) :
    Except String Unit :=
  if h : oi < st.outputs.size then do
    let o := st.outputs[oi]
    guardChain (o.shape.n == 1)
      s!"verifyChain: {st.name}.outputs[{oi}] requires batch N=1 (got N={o.shape.n})"
    guardChain (findNodeOutputShape prog.graph.nodes st.startIdx st.endIdx o.vid o.shape)
      s!"verifyChain: {st.name}.outputs[{oi}] (%{o.vid}) not produced with matching shape in [{st.startIdx}, {st.endIdx})"
    validateStageOutputsAux prog st (oi + 1)
  else .ok ()
termination_by st.outputs.size - oi

/-- Validate that `st.compiled.machine.outputs` matches `st.outputs` in 4D shape (`N = 1`),
    cumulative packed byte offset (`stagePackedOutOffset`), and 64B-aligned byte size
    (`alignedSurfaceBytes4D`). -/
def validateStageMachineOutputsAux (st : CompiledStage) (oi : Nat) : Except String Unit :=
  if h : oi < st.outputs.size then do
    if hm : oi < st.compiled.machine.outputs.size then
      let o := st.outputs[oi]
      let mo := st.compiled.machine.outputs[oi]
      guardChain (o.shape.n == 1)
        s!"verifyChain: {st.name}.compiled.machine.outputs[{oi}] requires batch N=1 (got N={o.shape.n})"
      guardChain (mo.shape == o.shape)
        s!"verifyChain: {st.name}.compiled.machine.outputs[{oi}] shape mismatch ({repr mo.shape} != {repr o.shape})"
      guardChain (mo.byteOffset == stagePackedOutOffset st.outputs oi)
        s!"verifyChain: {st.name}.compiled.machine.outputs[{oi}] byteOffset {mo.byteOffset} != expected {stagePackedOutOffset st.outputs oi}"
      guardChain (mo.byteSize == alignedSurfaceBytes4D o.shape)
        s!"verifyChain: {st.name}.compiled.machine.outputs[{oi}] byteSize {mo.byteSize} != alignedSurfaceBytes4D {alignedSurfaceBytes4D o.shape}"
      validateStageMachineOutputsAux st (oi + 1)
    else
      .error s!"verifyChain: {st.name}.compiled.machine.outputs missing index {oi}"
  else .ok ()
termination_by st.outputs.size - oi

/-- Independently verify one stage's HWX binary through:
    1. Mach-O container validation (`validateHwx`) and exact structural equality against
       `st.compiled.info` (`hwxInfoEq`) plus target match against `st.slicedProgram.graph.target`,
    2. TCB static safety + footprint extraction (`verifyHwxTasksWithFootprints ... true`),
    3. BAR 3 scratch `depDist` freshness (`validateScratchDepDistFresh`),
    4. `neMatmul` scratch kernel `keepLive` safety (`validateNeMatmulKeepLive`), and
    5. Strip-appropriate strict semantic translation validation (`validateMultiDagHwx`,
       `validateMultiStripDagHwx`, or `validateWStripDagHwx`) against `st.slicedProgram`. -/
def validateStageHwx (st : CompiledStage) : Except String Unit := do
  let parsedInfo ← validateHwx st.compiled.hwx
  guardChain (hwxInfoEq parsedInfo st.compiled.info)
    s!"stage {st.stageIdx}: compiled.info does not match parsed HWX header"
  guardChain (parsedInfo.target == st.slicedProgram.graph.target)
    s!"stage {st.stageIdx}: HWX target mismatch"
  let (summary, _) ← verifyHwxTasksWithFootprints st.compiled.hwx parsedInfo true
  validateScratchDepDistFresh st.compiled.hwx parsedInfo
  validateNeMatmulKeepLive st.compiled.hwx parsedInfo
  if st.aneProgram.stripCount == 1 then
    validateMultiDagHwx st.slicedProgram st.compiled.hwx parsedInfo true
  else if st.aneProgram.stripAxis == 2 && st.aneProgram.stripCount > 1 &&
          summary.total > st.slicedProgram.graph.nodes.size then
    validateMultiStripDagHwx st.slicedProgram st.aneProgram st.compiled.hwx parsedInfo true
  else if st.aneProgram.stripAxis == 3 && st.aneProgram.stripCount > 1 &&
          summary.total > st.slicedProgram.graph.nodes.size then
    validateWStripDagHwx st.slicedProgram st.aneProgram st.compiled.hwx parsedInfo true
  else
    .error s!"verifyChain: {st.name}: unsupported strip/task configuration (stripAxis={st.aneProgram.stripAxis}, stripCount={st.aneProgram.stripCount}, total={summary.total}, nodes={st.slicedProgram.graph.nodes.size})"

/-- Validate stages `i .. part.stages.size - 1`: contiguous topological cover, exact slice
    fidelity (both syntactic `AneOp` nodes and exact zero-`Float` `DagAneNode` slice match),
    acyclic input wiring, produced unique stage outputs, machine output slot manifest fidelity,
    and verified stage HWX. -/
def validateStagesAux (prog : AneProgram) (part : PartitionedProgram)
    (fullDNodes : Array DagAneNode) (i : Nat) : Except String Unit :=
  if h : i < part.stages.size then do
    let st := part.stages[i]
    guardChain (st.stageIdx == i)
      s!"verifyChain: stage[{i}] has stageIdx={st.stageIdx}"
    guardChain (st.name == s!"stage_{i}")
      s!"verifyChain: stage[{i}] has name '{st.name}' (expected 'stage_{i}')"
    guardChain (st.startIdx < st.endIdx)
      s!"verifyChain: {st.name} has empty/inverted node range [{st.startIdx}, {st.endIdx})"
    guardChain (st.endIdx <= prog.graph.nodes.size)
      s!"verifyChain: {st.name} endIdx {st.endIdx} exceeds node count {prog.graph.nodes.size}"
    if hNext : i + 1 < part.stages.size then
      guardChain (st.endIdx == part.stages[i + 1].startIdx)
        s!"verifyChain: gap/overlap between {st.name} endIdx={st.endIdx} and stage_{i + 1} startIdx={part.stages[i + 1].startIdx}"
    guardChain (st.slicedProgram.graph.target == prog.graph.target)
      s!"verifyChain: {st.name} target mismatch"
    guardChain (st.slicedProgram.graph.nodes == prog.graph.nodes.extract st.startIdx st.endIdx)
      s!"verifyChain: {st.name} slicedProgram nodes do not match prog.graph.nodes[{st.startIdx}:{st.endIdx}]"
    guardChain (st.inputRefs.size > 0)
      s!"verifyChain: {st.name} must have at least one input"
    guardChain (st.slicedProgram.graph.inputs.size == st.inputRefs.size)
      s!"verifyChain: {st.name} slicedProgram input count {st.slicedProgram.graph.inputs.size} != inputRefs {st.inputRefs.size}"
    guardChain (st.slicedProgram.graph.outputs == st.outputs.map (·.vid))
      s!"verifyChain: {st.name} slicedProgram outputs do not match stage output ValueIds"
    guardChain (allUniqueVids (st.outputs.map (·.vid)).toList)
      s!"verifyChain: {st.name} has duplicate output ValueIds"
    guardChain (st.compiled.machine.outputs.size == st.outputs.size)
      s!"verifyChain: {st.name} compiled.machine.outputs count {st.compiled.machine.outputs.size} != stage outputs {st.outputs.size}"
    validateStageInputRefsAux prog part i st 0
    validateStageOutputsAux prog st 0
    validateStageMachineOutputsAux st 0
    validateStageHwx st
    match extractMultiDagAne? st.slicedProgram with
    | none =>
      .error s!"verifyChain: {st.name} slicedProgram failed MultiDagAne extraction"
    | some stDesc =>
      guardChain (decide (stDesc.nodes = fullDNodes.extract st.startIdx st.endIdx))
        s!"verifyChain: {st.name} extracted DagAneNodes do not match full program slice [{st.startIdx}, {st.endIdx})"
      validateStagesAux prog part fullDNodes (i + 1)
  else .ok ()
termination_by part.stages.size - i

/-- Validate whole-graph output wiring `goi .. prog.graph.outputs.size - 1`. -/
def validateChainOutputsAux (prog : AneProgram) (part : PartitionedProgram) (goi : Nat) :
    Except String Unit :=
  if h : goi < prog.graph.outputs.size then do
    if hp : goi < part.outputs.size then
      let o := part.outputs[goi]
      if hs : o.stageIdx < part.stages.size then
        let st := part.stages[o.stageIdx]
        guardChain (o.stageName == st.name)
          s!"verifyChain: output[{goi}] stageName '{o.stageName}' != '{st.name}'"
        if ho : o.outputIdx < st.outputs.size then
          guardChain (st.outputs[o.outputIdx].vid == prog.graph.outputs[goi])
            s!"verifyChain: output[{goi}] ValueId %{st.outputs[o.outputIdx].vid} != graph output %{prog.graph.outputs[goi]}"
          validateChainOutputsAux prog part (goi + 1)
        else
          .error s!"verifyChain: output[{goi}] outputIdx {o.outputIdx} out of bounds for {st.name} ({st.outputs.size})"
      else
        .error s!"verifyChain: output[{goi}] stageIdx {o.stageIdx} out of bounds ({part.stages.size})"
    else
      .error s!"verifyChain: missing part.outputs[{goi}]"
  else .ok ()
termination_by prog.graph.outputs.size - goi

/-- Computable translation validator for a partitioned multi-stage chain `part` against the
    original unpartitioned `prog : AneProgram`. Checks:
    1. Target equality,
    2. Non-empty stage list (`stages.size >= 1`),
    3. Exact whole-graph inputs (count, 4D shapes, 64B-aligned FP16 byte spans),
    4. Exact contiguous topological cover `[0, prog.graph.nodes.size)` with canonical names,
    5. Exact per-stage slice fidelity (`slicedProgram` nodes, inputs/refs, strict DAG acyclicity
       `srcStage < i`, unique produced outputs with matching shapes, and exact `DagAneNode` slice),
    6. Exact whole-graph output wiring (`part.outputs` → `prog.graph.outputs`),
    7. Independent HWX verification + strict semantic translation validation on every stage. -/
def validatePartitionedChain (prog : AneProgram) (part : PartitionedProgram) : Except String Unit := do
  guardChain (part.target == prog.graph.target)
    s!"verifyChain: target mismatch ({part.target.name} != {prog.graph.target.name})"
  guardChain (prog.graph.outputs.size >= 1)
    "verifyChain: chain has zero outputs"
  if hNonEmpty : part.stages.size >= 1 then
    guardChain (part.inputs.size == prog.graph.inputs.size)
      s!"verifyChain: input count mismatch ({part.inputs.size} != {prog.graph.inputs.size})"
    validateChainInputsAux prog part 0
    guardChain (part.stages[0].startIdx == 0)
      s!"verifyChain: stage_0 startIdx={part.stages[0].startIdx} (expected 0)"
    guardChain (part.stages[part.stages.size - 1].endIdx == prog.graph.nodes.size)
      s!"verifyChain: last stage endIdx={part.stages[part.stages.size - 1].endIdx} (expected {prog.graph.nodes.size})"
    let some fullInps := extractDagInputs prog.graph.inputs.toList
      | .error "verifyChain: failed to extract modelled fp16 4D graph inputs"
    let some (fullDNodes, _) := extractDagNodes (dagInputShapeEnv fullInps) prog.graph.nodes.toList
      | .error "verifyChain: failed to extract modelled DagAneNodes for full program"
    validateStagesAux prog part fullDNodes.toArray 0
    guardChain (part.outputs.size == prog.graph.outputs.size)
      s!"verifyChain: output count mismatch ({part.outputs.size} != {prog.graph.outputs.size})"
    validateChainOutputsAux prog part 0
  else
    .error "verifyChain: partitioned program has 0 stages"

/-- `true` iff every view/slice/concat/matmulJoin node in `nodes` consumes only values already
    known `neNorm`-normalized in `normed`, AND every output in `outIds` is guaranteed
    `neNorm`-normalized unconditionally (for arbitrary raw inputs). -/
def dagOutputsUncondNorm (normed : List ValueId) (outIds : List ValueId) :
    List DagAneNode → Bool
  | [] => outIds.all (normed.contains ·)
  | nd :: rest =>
    match nd with
    | .reshape inId outId inD outD false =>
      if inD == outD then
        let normed' := if normed.contains inId then outId :: normed else normed
        dagOutputsUncondNorm normed' outIds rest
      else
        normed.contains inId && dagOutputsUncondNorm (outId :: normed) outIds rest
    | .transpose inId outId _ _ perm =>
      if perm == #[0, 1, 2, 3] then
        let normed' := if normed.contains inId then outId :: normed else normed
        dagOutputsUncondNorm normed' outIds rest
      else
        normed.contains inId && dagOutputsUncondNorm (outId :: normed) outIds rest
    | .cSlice inId outId _ _ _ =>
      normed.contains inId && dagOutputsUncondNorm (outId :: normed) outIds rest
    | .cConcat inIds outId _ _ =>
      inIds.all (normed.contains ·) && dagOutputsUncondNorm (outId :: normed) outIds rest
    | .slice4D inId outId _ _ _ _ _ _ _ =>
      normed.contains inId && dagOutputsUncondNorm (outId :: normed) outIds rest
    | .hwConcat inIds outId _ _ _ =>
      inIds.all (normed.contains ·) && dagOutputsUncondNorm (outId :: normed) outIds rest
    | .matmulJoin inIds outId _ _ _ _ =>
      inIds.all (normed.contains ·) && dagOutputsUncondNorm (outId :: normed) outIds rest
    | _ =>
      dagOutputsUncondNorm (nd.outId :: normed) outIds rest

/-- `true` iff stage `st` directly consumes at least one whole-graph input (`.graphInput`). -/
def stageHasGraphInput (st : CompiledStage) : Bool :=
  st.inputRefs.any fun
    | .graphInput _ => true
    | .stageOutput _ _ => false

/-- `true` iff any stage in `part` was compiled with sequence W-stripping (`stripAxis = 3`),
    requiring non-NaN whole-graph inputs. -/
def chainHasWStrip (part : PartitionedProgram) : Bool :=
  part.stages.any fun st => st.aneProgram.stripAxis == 3

/-- `true` iff any stage in `part` both reads a raw whole-graph input AND is not unconditionally
    `neNorm`-output-normalizing (e.g. a raw-input view/slice/concat/pack_out). Stages that only
    consume earlier stages' outputs inherit `neNorm` automatically without requiring it on raw
    graph inputs. -/
def chainNeedsInputNeNorm (part : PartitionedProgram) : Bool :=
  part.stages.any fun st =>
    stageHasGraphInput st &&
    match extractMultiDagAne? st.slicedProgram with
    | some desc => !dagOutputsUncondNorm [] (desc.outputs.toList.map (·.id)) desc.nodes.toList
    | none => true

/-- Type-sealed verified multi-stage chain: can only be constructed by passing
    `validatePartitionedChain prog part = .ok ()` inside `verifyAndSealChain`. -/
structure VerifiedChain where
  private mk ::
  prog : AneProgram
  part : PartitionedProgram
  valid : validatePartitionedChain prog part = .ok ()

/-- Independently validate `part` against `prog` and seal into a `VerifiedChain`. -/
def verifyAndSealChain (prog : AneProgram) (part : PartitionedProgram) :
    Except String VerifiedChain :=
  match h : validatePartitionedChain prog part with
  | .ok () => .ok ⟨prog, part, h⟩
  | .error err => .error err

/-- Partition, compile, and formally translation-validate an `AneProgram` with an optional
    per-stage task cap (`maxTasks?`), returning a sealed `VerifiedChain`. -/
def compileVerifiedPartitionedAneProgramWithMaxTasks
    (prog : AneProgram)
    (mode : PartitionMode)
    (stripMode : StripMode := .off)
    (allowSequenceWStrip : Bool := true)
    (maxTasks? : Option Nat := none) : Except String VerifiedChain := do
  let part ← compilePartitionedAneProgramWithMaxTasks prog mode stripMode allowSequenceWStrip maxTasks?
  verifyAndSealChain prog part

/-- Partition, compile, and formally translation-validate an `AneProgram`, returning a sealed
    `VerifiedChain`. -/
def compileVerifiedPartitionedAneProgram
    (prog : AneProgram)
    (mode : PartitionMode)
    (stripMode : StripMode := .off)
    (allowSequenceWStrip : Bool := true) : Except String VerifiedChain :=
  compileVerifiedPartitionedAneProgramWithMaxTasks prog mode stripMode allowSequenceWStrip none

end Vane.VerifyChain
