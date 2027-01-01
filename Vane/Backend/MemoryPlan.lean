module

public import Vane.Backend.MemoryPlan.TilePlan
import Vane.Backend.MemoryPlan.Prep
import Vane.Backend.MemoryPlan.Build
import Vane.Pool.Tiling

public section

namespace Vane.Backend.MemoryPlan

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Alloc
open Vane.Tiling
open Vane.Quant
open Vane.Program
open Vane.Verify
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Conv
open Vane.View
open Vane.Matmul
open Vane.IR
open Vane.Ane
open Vane.Machine

/-- Run L3 bufferization, zero-copy subview resolution, exact live-interval analysis,
    `Vane.Alloc.allocate` L2 rolling/ping-pong slot packing, selective L2↔DRAM BAR 3 spilling,
    and ABI v3 single-output-surface multi-output packing on a value-semantic `AneProgram`,
    emitting a `MachineProgram` with explicit `MemoryPlanWitness`. -/
def planMemory (prog : AneProgram) : Except String MachineProgram := do
  let prep ← prepareAnePlanTasks prog
  let g := prog.graph
  let shMap := prep.shMap
  let outSlots := prep.outSlots
  let readSubviewOf := prep.readSubviewOf
  let sharedParents := prep.sharedParents
  let prepTasks := prep.prepTasks
  let directMultiOutMap := prep.directMultiOutMap
  -- Rebind `getSh` to read the finalized `shMap` (including `pack_out` and `unpack_in` virtual vids)
  let getSh := fun (v : ValueId) (ctx : String) => do
    match lookupAssoc shMap v with
    | some s => pure s
    | none => throw s!"MemoryPlan ({ctx}): missing shape for %{v}"

  let n := prepTasks.size
  if n == 0 || n > 256 then
    throw s!"MemoryPlan: expanded task count {n} out of hardware range 1..256"
  for ti in [:n] do
    if prepTasks[ti]!.op.usesKernel && ti >= 255 then
      throw s!"node '{prepTasks[ti]!.name}' (taskId={ti}) uses __KERN_0, which requires taskId < 255"

  -- Map each logical ValueId to either `.inl inputSurfIdx` or `.inr repTaskIdx`
  -- (for shared parents written by multiple subview tasks, `repTaskIdx` is the first writer's task index)
  let mut vidToOwner : Array (ValueId × Sum Nat Nat) := #[]
  for ii in [:g.inputs.size] do
    vidToOwner := vidToOwner.push (g.inputs[ii]!.1, .inl ii)
  for ti in [:n] do
    let pt := prepTasks[ti]!
    let keyVid := pt.parentVid?.getD pt.outVid
    if (lookupAssoc vidToOwner keyVid).isNone then
      vidToOwner := vidToOwner.push (keyVid, .inr ti)
    if pt.parentVid?.isSome && (lookupAssoc vidToOwner pt.outVid).isNone then
      vidToOwner := vidToOwner.push (pt.outVid, .inr ti)
  for (slVid, parentInVid, _, _) in readSubviewOf do
    if let some owner := lookupAssoc vidToOwner parentInVid then
      vidToOwner := vidToOwner.push (slVid, owner)

  -- Map each task `ti` to its logical output index `0..g.outputs.size-1` (when writing to the HWX output surface)
  let mut taskOutSurfIdx : Array (Option Nat) := Array.replicate n none
  if g.outputs.size == 1 then
    for ti in [:n] do
      let pt := prepTasks[ti]!
      if let some oi := pt.stripOutputIdx? then
        taskOutSurfIdx := taskOutSurfIdx.set! ti (some oi)
      else
        let keyVid := pt.parentVid?.getD pt.outVid
        if g.outputs[0]! == keyVid then
          taskOutSurfIdx := taskOutSurfIdx.set! ti (some 0)
  else
    taskOutSurfIdx := directMultiOutMap

  -- Verify every declared logical output slot has at least one writer task
  for oi in [:g.outputs.size] do
    if !taskOutSurfIdx.any (· == some oi) then
      throw s!"MemoryPlan: logical output[{oi}] ('{outSlots[oi]!.name}') has no writer task"

  -- Ensure final task writes to the HWX output surface (required by Vane.Verify S1/S2)
  if taskOutSurfIdx[n - 1]!.isNone then
    throw s!"MemoryPlan: final task {n - 1} ('{prepTasks[n - 1]!.name}') does not write to an output surface"

  -- Compute exact live intervals `[firstTask, lastTask]` for every non-output intermediate logical buffer
  let mut firstTaskOf : Array Nat := Array.ofFn (n := n) fun i => i.val
  let mut lastTaskOf : Array Nat := Array.replicate n 0
  let mut isRepBuf : Array Bool := Array.replicate n false
  let mut repOfTask : Array Nat := Array.ofFn (n := n) fun i => i.val
  let mut bufShapeOf : Array Shape4D := Array.ofFn (n := n) fun i => prepTasks[i.val]!.outShape
  let mut bufMinDramOf : Array Nat := Array.ofFn (n := n) fun i => prepTasks[i.val]!.minDramBytes

  for ti in [:n] do
    let pt := prepTasks[ti]!
    let keyVid := pt.parentVid?.getD pt.outVid
    let rep := match lookupAssoc vidToOwner keyVid with
      | some (.inr r) => r
      | _ => ti
    repOfTask := repOfTask.set! ti rep
    if rep == ti && taskOutSurfIdx[ti]!.isNone then
      isRepBuf := isRepBuf.set! rep true
      let fullSh ← getSh keyVid pt.name
      bufShapeOf := bufShapeOf.set! rep fullSh
    if rep != ti then
      firstTaskOf := firstTaskOf.set! rep (min firstTaskOf[rep]! ti)
      lastTaskOf := lastTaskOf.set! rep (max lastTaskOf[rep]! ti)
    bufMinDramOf := bufMinDramOf.set! rep (max bufMinDramOf[rep]! pt.minDramBytes)

    for iv in pt.inputs do
      -- Follow readSubviewOf if present
      let effIv := match readSubviewOf.find? fun e => e.1 == iv with
        | some (_, par, _, _) => par
        | none => iv
      if let some (.inr prodRep) := lookupAssoc vidToOwner effIv then
        lastTaskOf := lastTaskOf.set! prodRep (max lastTaskOf[prodRep]! ti)

  -- Check every non-output intermediate logical buffer is consumed (no dead L2 writes!)
  for rep in [:n] do
    if isRepBuf[rep]! && lastTaskOf[rep]! <= rep then
      throw s!"intermediate node '{prepTasks[rep]!.logicalId}' (task {rep}) is never consumed by any later node"

  -- Partition intermediate buffers into pinnedL2, autoL2, dramIds
  let mut pinnedL2 : Array Nat := #[]
  let mut autoL2 : Array Nat := #[]
  let mut dramIds : Array Nat := #[]

  for rep in [:n] do
    if !isRepBuf[rep]! then continue
    let pt := prepTasks[rep]!
    let effMode := pt.outPlacement.getD prog.defaultPlacement
    let eligible := isLogicalBufL2Eligible g.target prepTasks vidToOwner sharedParents rep
    match effMode with
    | .dram => dramIds := dramIds.push rep
    | .l2 =>
      if !eligible then
        throw s!"node '{pt.name}': forced L2 placement is ineligible (size >= 2 MiB, view/shared-output op, or broadcast/cropped consumer)"
      pinnedL2 := pinnedL2.push rep
    | .auto =>
      if eligible then autoL2 := autoL2.push rep
      else dramIds := dramIds.push rep

  -- Pre-validate conv LUT payloads once (deterministic)
  let mut taskLutPayloads : Array (Option LutPayload) := Array.mkEmpty n
  for ti in [:n] do
    let lp? ← match prepTasks[ti]!.op with
      | .neConv _ _ _ _ _ _ _ _ weight _ (.lut lspec) _ _ _ _ _ _ =>
        if let .quant q := weight then
          if !quantFormatSupportsLut q.format lspec then
            throw s!"node '{prepTasks[ti]!.name}': fused LUT activation '{lspec.name}' is not supported with {q.format.name} weights"
        some <$> buildLutTable lspec
      | .neAct (.act (.lut lspec)) _ _ => some <$> buildLutTable lspec
      | _ => pure none
    taskLutPayloads := taskLutPayloads.push lp?

  -- Precompute sparse 3x3 s=2 non-zero weight prefix sums once so L2 spill retries do not rescan weights.
  let mut taskSparseNzPrefixes : Array (Option (Array Nat)) := Array.mkEmpty n
  for ti in [:n] do
    let pfx? ← match prepTasks[ti]!.op with
      | .neConv kh kw sh sw _ mode cin cout (.fp16 wBytes) _ _ _ _ _ hx vy edgePad =>
        if !(hx > 1 || vy > 1) && !edgePad && kh == 3 && kw == 3 && sh == 2 && sw == 2 then
          match mode.toConv3x3Mode? with
          | some cm =>
            let cinW := if cm == .depthwise && cin != 1 then 1 else cin
            some <$> fp16WeightNonZeroPrefix wBytes cout cinW 9
          | none => pure none
        else
          pure none
      | _ => pure none
    taskSparseNzPrefixes := taskSparseNzPrefixes.push pfx?

  -- Helper: try planning all `n` tasks against a candidate `placedL2`
  let tryPlanAll (placedL2 : List PlacedBuf) : Except (Nat × String) (Array MachineTilePlan × Nat) := do
    let mut plans : Array MachineTilePlan := Array.mkEmpty n
    let mut taskLiveRanges : Array (List Range) := Array.mkEmpty n
    let mut peakL2 : Nat := topOf placedL2
    let isVidL2 := fun (v : ValueId) =>
      if readSubviewOf.any (fun e => e.1 == v) then false
      else match lookupAssoc vidToOwner v with
        | some (.inr r) => (lookupPlaced placedL2 r).isSome
        | _ => false

    for t in [:n] do
      let pt := prepTasks[t]!
      let mut liveRanges := liveAt placedL2 t
      if (pt.src1Win.colOffset > 0 || pt.src1Win.fullW > 0) && pt.src1Win.fullH == 0 && pt.inputs.size > 0 then
        if let some (.inr srcRep) := lookupAssoc vidToOwner pt.inputs[0]! then
          match lookupPlaced placedL2 srcRep with
          | some p =>
            if pt.src1Win.colOffset > 0 then
              let cropOff := 2 * pt.src1Win.colOffset
              if p.base + cropOff + p.bytes > l2CapacityBytes then
                throw (t, s!"node '{pt.name}': cropped L2 read [{toHex (p.base + cropOff)}, {toHex (p.base + cropOff + p.bytes)}) exceeds 2 MiB L2")
              liveRanges := { base := p.base + cropOff, bytes := p.bytes } :: liveRanges
          | none =>
            throw (t, s!"node '{pt.name}': horizontally cropped internal src1 must stay L2-resident (cannot spill to DRAM scratch)")
      let resIsL2 := taskOutSurfIdx[t]!.isNone && (lookupPlaced placedL2 repOfTask[t]!).isSome
      let lp? := taskLutPayloads[t]!
      let planRes : Except String MachineTilePlan := match pt.op with
        | .neConv kh kw sh sw pad mode cin cout weight bias _ _ _ _ hx vy edgePad => do
          let inSh ← getSh pt.inputs[0]! pt.name
          let cMode ← match mode.toConv3x3Mode? with
            | some cm => pure cm
            | none => throw s!"node '{pt.name}': grouped conv mode '{mode.name}' is not supported"
          let inH := if pt.src1Win.fullH > 0 then
            -- Input surface window height equals expected input height for this strip
            if kh == 1 && kw == 1 then pt.outShape.h
            else match pad with
              | .strip ptop pbot => pt.outShape.h + 2 - ptop - pbot
              | .explicit ptop _ pbot _ => pt.outShape.h + 2 - ptop - pbot
              | _ => inSh.h
            else inSh.h
          let inW := if pt.src1Win.fullW > 0 then
            if kh == 1 && kw == 1 then pt.outShape.w
            else match pad with
              | .explicit _ pleft _ pright => pt.outShape.w + 2 - pleft - pright
              | _ => pt.outShape.w
            else inSh.w
          let cs : ConvSpec :=
            if kh == 1 && kw == 1 && sh == 1 && sw == 1 then
              { kernelSize := 1, mode := cMode, h := inH, w := inW,
                cin := cin, cout := cout, stride := 1, pad := pad,
                hx := hx, vy := vy, edgePad := edgePad }
            else if kh == 3 && kw == 3 && sh == sw then
              { kernelSize := 3, mode := cMode, h := inH, w := inW,
                cin := cin, cout := cout, stride := sh, pad := pad,
                hx := hx, vy := vy, edgePad := edgePad }
            else
              { kernelSize := max kh kw, mode := cMode, h := inH, w := inW,
                cin := cin, cout := cout, stride := max sh sw, pad := pad,
                kh? := some kh, kw? := some kw, sy? := some sh, sx? := some sw,
                hx := hx, vy := vy, edgePad := edgePad }
          if let .quant _ := weight then
            if cs.isPhaseConv then
              throw s!"node '{pt.name}': phase-conv (hx={hx}, vy={vy}) requires fp16 weights"
            if cs.edgePad then
              throw s!"node '{pt.name}': edge-replicate padding requires fp16 weights"
          let srcIsL2 := isVidL2 pt.inputs[0]!
          let extraLut := if lp?.isSome then lutTableBytes else 0
          let shiftBits? := lp?.bind (·.inputShiftBits)
          let scalarBiasMode := cs.effMode == Conv3x3Mode.dense && cs.cout == 1 && !cs.isPhaseConv
          let hasEffBias := bias.isSome || shiftBits?.isSome
          let biasInKernel := match weight with
            | .quant _ => bias.isSome
            | .fp16 _ => hasEffBias && !scalarBiasMode
          let qp? := match weight with
            | .quant q => some (quantChunkParamsFor q cs.cout bias.isSome lp?.isSome)
            | .fp16 _ => none
          let sparseNzPrefix? := taskSparseNzPrefixes[t]!
          let cp ← chooseConvTaskPlan g.target cs extraLut biasInKernel srcIsL2 resIsL2 liveRanges qp? sparseNzPrefix?
          pure (.neConv cp lp? biasInKernel)
        | .neAct kind _ _ => do
          let inSh ← getSh pt.inputs[0]! pt.name
          let inDims : TensorDims := { c := inSh.c, h := pt.outShape.h, w := pt.outShape.w }
          let srcIsL2 := isVidL2 pt.inputs[0]!
          match kind with
          | .act _ =>
            let ap ← chooseNeActTaskPlan g.target inDims.c inDims.h inDims.w srcIsL2 resIsL2 liveRanges
            pure (.neAct ap lp?)
          | .channelReduce _ =>
            let fullInDims := shape4DToDims inSh
            let np ← chooseNeChannelReduceTilingForL2 g.target fullInDims srcIsL2 resIsL2 liveRanges
            pure (.neChannelReduce np)
          | .nePool op kh kw sh sw pad excl =>
            let pspec : PoolSpec := {
              target := g.target, op := op, dims := shape4DToDims inSh,
              kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl
            }
            let (_, gh, gw) ← resolvePoolBackend pspec
            let np ← chooseNePoolTilingForL2 g.target inSh.c gh gw srcIsL2 resIsL2 liveRanges
            pure (.nePool np gh gw)
        | .neMatmul _ m k nCols _ _ _ _ _ => do
          let srcIsL2 := isVidL2 pt.inputs[1]!
          let mp ← chooseMatmulTaskPlan g.target m k nCols srcIsL2 resIsL2 liveRanges
          pure (.neMatmul mp)
        | .dmaView desc _ => do
          let cp := pt.explicitViewCopy?.getD desc.toViewCopy
          let srcIsL2 := isVidL2 pt.inputs[0]!
          let vp ← chooseDmaViewTaskPlan g.target cp srcIsL2 resIsL2 liveRanges
          pure (.dmaView vp cp srcIsL2 resIsL2)
        | .pe peOp _ => do
          match peOp with
          | .unary _ =>
            let outDims := shape4DToDims pt.outShape
            let srcIsL2 := isVidL2 pt.inputs[0]!
            let pp ← choosePeTaskPlan g.target outDims outDims none srcIsL2 false resIsL2 liveRanges
            pure (.pe pp)
          | .binary _ rev =>
            let d1Full ← getSh pt.inputs[0]! pt.name
            let d2Full ← getSh pt.inputs[1]! pt.name
            let outDims := shape4DToDims pt.outShape
            -- Respect strip height/width when reading surface window on stripped DAG
            let d1 : TensorDims := {
              c := d1Full.c
              h := if pt.src1Win.fullH > 0 then outDims.h else d1Full.h
              w := if pt.src1Win.fullW > 0 then outDims.w else d1Full.w
            }
            let d2 : TensorDims := {
              c := d2Full.c
              h := if pt.src2Win.fullH > 0 then outDims.h else d2Full.h
              w := if pt.src2Win.fullW > 0 then outDims.w else d2Full.w
            }
            let (hw1, hw2, v1, v2) := if rev then (d2, d1, pt.inputs[1]!, pt.inputs[0]!) else (d1, d2, pt.inputs[0]!, pt.inputs[1]!)
            let s1L2 := isVidL2 v1
            let s2L2 := isVidL2 v2
            let pp ← choosePeTaskPlan g.target outDims hw1 (some hw2) s1L2 s2L2 resIsL2 liveRanges
            pure (.pe pp)
          | .pool op kh kw sh sw pad excl =>
            let inSh ← getSh pt.inputs[0]! pt.name
            let pspec : PoolSpec := {
              target := g.target, op := op, dims := shape4DToDims inSh,
              kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl
            }
            let (_, gh, gw) ← resolvePoolBackend pspec
            let srcIsL2 := isVidL2 pt.inputs[0]!
            let pp ← choosePePoolTilingForL2 g.target inSh.c gh gw srcIsL2 resIsL2 liveRanges
            pure (.pePool pp gh gw)
          | .reduce _ axes _ =>
            let inSh ← getSh pt.inputs[0]! pt.name
            let ax := peReduceAxes inSh.c inSh.h axes.reduceC axes.reduceH
            let srcIsL2 := isVidL2 pt.inputs[0]!
            let pr ← choosePeReduceTilingForL2 g.target inSh.w ax srcIsL2 resIsL2 liveRanges
            pure (.peReduce pr)
      match planRes with
      | .ok pl =>
        peakL2 := max peakL2 pl.l2Peak
        plans := plans.push pl
        taskLiveRanges := taskLiveRanges.push liveRanges
      | .error msg =>
        throw (t, msg)

    -- Rotate temporary L2 staging into strictly disjoint banks across maximal consecutive
    -- independent NE conv runs (no L2 or DRAM RAW dependency inside the run) only when the
    -- entire run fits in 2 MiB L2 without wrap-around. Under M4/M5's `stepHB` (no `poNe`),
    -- wrapping rotation still requires `waitNe5` from the wrap point onward, whereas a
    -- non-wrapping run eliminates all intra-run `waitNe5` barriers without inflating L2
    -- footprint on long waves.
    let isRotNeConv (j : Nat) : Bool :=
      match plans[j]! with
      | .neConv _ _ _ =>
        let ptj := prepTasks[j]!
        let sL2 := isVidL2 ptj.inputs[0]!
        let rL2 := taskOutSurfIdx[j]!.isNone && (lookupPlaced placedL2 repOfTask[j]!).isSome
        !sL2 || !rL2
      | _ => false
    let mut runStart : Nat := 0
    for _ in [:n] do
      if runStart >= n then break
      if !isRotNeConv runStart then
        runStart := runStart + 1
      else
        let mut runEnd := runStart + 1
        let mut runOutVids : Array ValueId := #[prepTasks[runStart]!.outVid]
        if let some pv := prepTasks[runStart]!.parentVid? then
          runOutVids := runOutVids.push pv
        for j in [runStart + 1 : n] do
          if !isRotNeConv j then break
          let ptj := prepTasks[j]!
          -- Split the run on any RAW dependency (L2 or DRAM, including read-subview aliases) on an earlier task in this run.
          let (rootIn0, _) := resolveReadAlias readSubviewOf ptj.inputs[0]!
          if runOutVids.contains ptj.inputs[0]! || runOutVids.contains rootIn0 then break
          runOutVids := runOutVids.push ptj.outVid
          if let some pv := ptj.parentVid? then
            runOutVids := runOutVids.push pv
          runEnd := j + 1
        if runEnd - runStart >= 2 then
          let mut runLive : List Range := []
          for j in [runStart : runEnd] do
            runLive := taskLiveRanges[j]! ++ runLive
          let mut usedTemp : List Range := []
          let mut rotated : Array MachineTilePlan := Array.mkEmpty (runEnd - runStart)
          let mut allFit := true
          for j in [runStart : runEnd] do
            match plans[j]! with
            | .neConv cp lp? biasInKernel =>
              let ptj := prepTasks[j]!
              let sL2 := isVidL2 ptj.inputs[0]!
              let rL2 := taskOutSurfIdx[j]!.isNone && (lookupPlaced placedL2 repOfTask[j]!).isSome
              match convStageBasesForTh g.target cp.shape cp.tiling sL2 rL2 (usedTemp ++ runLive) cp.tiling.tileHeight with
              | some (sb, rb, _) =>
                let srcSz := if sL2 then 0 else alignUp (srcL2BytesConv cp.shape cp.tiling) dmaLineBytes
                let resSz :=
                  if rL2 then 0
                  else if cp.direct then alignUp (neDirectResBytes cp.tiling.f cp.tiling.fat cp.tiling.wu (effOcgConv cp.shape cp.tiling) * cp.shape.phases) dmaLineBytes
                  else alignUp (cp.tiling.tileHeight * cp.shape.vy * resRowStrideConv cp.shape cp.tiling) dmaLineBytes
                let pk := max (maxEndOfRanges taskLiveRanges[j]!)
                  (max (if sL2 then 0 else sb + srcSz) (if rL2 then 0 else rb + resSz))
                if !sL2 then usedTemp := { base := sb, bytes := srcSz } :: usedTemp
                if !rL2 then usedTemp := { base := rb, bytes := resSz } :: usedTemp
                rotated := rotated.push (.neConv { cp with srcStageBase := sb, resStageBase := rb, l2TaskPeak := pk } lp? biasInKernel)
              | none =>
                allFit := false
                break
            | other =>
              rotated := rotated.push other
          if allFit then
            for k in [:rotated.size] do
              let pl := rotated[k]!
              plans := plans.set! (runStart + k) pl
              peakL2 := max peakL2 pl.l2Peak
        runStart := runEnd
    pure (plans, peakL2)

  -- Count consumer reads per representative buffer so re-promotion prioritizes highest DRAM traffic savings.
  let mut useCountOf : Array Nat := Array.replicate n 0
  for ti in [:n] do
    for iv in prepTasks[ti]!.inputs do
      let effIv := match readSubviewOf.find? fun e => e.1 == iv with
        | some (_, par, _, _) => par
        | none => iv
      if let some (.inr prodRep) := lookupAssoc vidToOwner effIv then
        useCountOf := useCountOf.set! prodRep (useCountOf[prodRep]! + 1)

  let buildL2LiveBufs (ids : Array Nat) : List LiveBuf :=
    ids.toList.map fun rep => {
      id := rep
      bytes := l2ResidentBytes4D bufShapeOf[rep]!
      first := firstTaskOf[rep]!
      last := lastTaskOf[rep]!
      priority := lastTaskOf[rep]! - firstTaskOf[rep]!
    }

  -- Selective L2 <-> DRAM spilling loop (total, bounded by `autoL2.size + 1` iterations!)
  let mut curAutoL2 := autoL2
  let mut spilledAutoL2 : Array Nat := #[]
  let mut placedL2 : List PlacedBuf := []
  let mut taskPlans : Array MachineTilePlan := #[]
  let mut peakL2 : Nat := 0
  let mut solved := false
  let mut lastErr : String := "memory planning failed"

  for _ in [:autoL2.size + 1] do
    let l2Ids := pinnedL2 ++ curAutoL2
    let trialPlaced := allocateL2Buffers (buildL2LiveBufs l2Ids)
    let l2Top := topOf trialPlaced
    let attempt : Except (Option Nat × String) (Array MachineTilePlan × Nat) :=
      if l2Top > l2CapacityBytes then
        .error (none, s!"live L2-resident buffers reach {l2Top}B > {l2CapacityBytes}B (2 MiB)")
      else
        match tryPlanAll trialPlaced with
        | .ok res => .ok res
        | .error (failTask, msg) => .error (some failTask, msg)

    match attempt with
    | .ok (ps, pk) =>
      placedL2 := trialPlaced
      taskPlans := ps
      peakL2 := pk
      solved := true
      break
    | .error (failTask?, msg) =>
      lastErr := msg
      if curAutoL2.isEmpty then
        if !pinnedL2.isEmpty then
          throw s!"forced L2 placement exceeds 2 MiB capacity: {msg}"
        else
          throw s!"graph compilation failed even with all intermediates in DRAM: {msg}"
      -- Selective spill: track actual placed overflow (`p.hi > l2CapacityBytes`) so fragmentation
      -- cliffs spill only buffers live during the overflow rather than unrelated tensors.
      let liveAuto : Array Nat := match failTask? with
        | some ft => curAutoL2.filter fun rep => firstTaskOf[rep]! <= ft && ft <= lastTaskOf[rep]!
        | none => #[]
      let overCapTasks : Array Bool :=
        if failTask?.isSome then Array.replicate n false
        else Id.run do
          let mut flags : Array Bool := Array.replicate n false
          for p in trialPlaced do
            if p.hi > l2CapacityBytes then
              for t in [p.first : p.last + 1] do
                if t < n then
                  flags := flags.set! t true
          return flags
      let overAuto : Array Nat :=
        if failTask?.isSome then #[]
        else curAutoL2.filter fun rep => Id.run do
          for t in [firstTaskOf[rep]! : lastTaskOf[rep]! + 1] do
            if t < n && overCapTasks[t]! then return true
          return false
      let pool : Array Nat :=
        if !liveAuto.isEmpty then liveAuto
        else if !overAuto.isEmpty then overAuto
        else curAutoL2
      let overCapHits : Nat → Nat :=
        if failTask?.isSome then fun _ => 0
        else fun cand => Id.run do
          let mut cnt := 0
          for t in [firstTaskOf[cand]! : lastTaskOf[cand]! + 1] do
            if t < n && overCapTasks[t]! then cnt := cnt + 1
          return cnt
      let spillCost := fun (rep : Nat) =>
        let bytes := l2ResidentBytes4D bufShapeOf[rep]!
        let life := max 1 (lastTaskOf[rep]! - firstTaskOf[rep]!)
        bytes * life
      let mut victim := pool[0]!
      let mut bestHits := overCapHits victim
      let mut bestCost := spillCost victim
      for cand in pool do
        let h := overCapHits cand
        let c := spillCost cand
        if h > bestHits || (h == bestHits && (c > bestCost || (c == bestCost && cand > victim))) then
          victim := cand
          bestHits := h
          bestCost := c
      curAutoL2 := curAutoL2.filter fun x => x != victim
      spilledAutoL2 := spilledAutoL2.push victim
      dramIds := dramIds.push victim

  if !solved then
    throw s!"MemoryPlan: failed to fit within 2 MiB L2: {lastErr}"

  -- Greedy DRAM-traffic-ordered re-promotion pass: recover auto-L2 candidates spilled before a
  -- larger conflicting tensor was evicted, keeping every accepted plan verified by `tryPlanAll`.
  if !spilledAutoL2.isEmpty then
    let dramTrafficOf (rep : Nat) : Nat :=
      dramScratchBytes4D bufShapeOf[rep]! * (1 + useCountOf[rep]!)
    let sortedSpilled := spilledAutoL2.toList.mergeSort fun a b =>
      let ta := dramTrafficOf a
      let tb := dramTrafficOf b
      if ta != tb then ta > tb else a < b
    for cand in sortedSpilled do
      let trialAuto := curAutoL2.push cand
      let trialPlaced := allocateL2Buffers (buildL2LiveBufs (pinnedL2 ++ trialAuto))
      if topOf trialPlaced <= l2CapacityBytes then
        match tryPlanAll trialPlaced with
        | .ok (ps, pk) =>
          curAutoL2 := trialAuto
          placedL2 := trialPlaced
          taskPlans := ps
          peakL2 := pk
          dramIds := dramIds.filter fun x => x != cand
        | .error _ => pure ()

  -- Pack spilled DRAM intermediates into BAR 3 scratch via `Vane.Alloc.allocate` for interval reuse!
  let dramLiveBufs : List LiveBuf := dramIds.toList.map fun rep => {
    id := rep
    bytes := max (dramScratchBytes4D bufShapeOf[rep]!) bufMinDramOf[rep]!
    first := firstTaskOf[rep]!
    last := lastTaskOf[rep]!
    priority := lastTaskOf[rep]! - firstTaskOf[rep]!
  }
  let (placedScratch, scratchBytes) := allocateScratchBuffers dramLiveBufs

  buildMachineProgram prog prep taskOutSurfIdx isRepBuf repOfTask bufShapeOf
    placedL2 taskPlans peakL2 placedScratch scratchBytes

end Vane.Backend.MemoryPlan
