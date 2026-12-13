module

public import Vane.Ane.Types

public section

namespace Vane.Backend.ChannelSplit

open Vane.Binary
open Vane.TaskStream
open Vane.Register
open Vane.Tiling
open Vane.Quant
open Vane.Lut
open Vane.Conv
open Vane.View
open Vane.IR
open Vane.Ane

-- ============================================================================
-- L2 Pass: General SOK Output-Channel Splitting on `SSAGraph AneOp`
-- ============================================================================

/-- Partition `cout` output channels into `numSlices` balanced contiguous slice widths
    differing by at most 1 (`base + 1` for the first `cout % numSlices` slices, then `base`). -/
def balancedSlices (cout numSlices : Nat) : List Nat :=
  let base := cout / numSlices
  let rem := cout % numSlices
  (List.range numSlices).map fun i => base + if i < rem then 1 else 0

/-- Extract the weight group identifier of an `AneOp` (`0` if weightless / ungrouped). -/
def opWeightGroupId : AneOp → Nat
  | .neConv _ _ _ _ _ _ _ _ _ _ _ _ wg _ _ _ _ => wg
  | .neAct _ _ wg => wg
  | _ => 0

/-- Maximum existing `weightGroupId` across all nodes in an `SSAGraph AneOp`. -/
def maxExistingWeightGroupId (g : SSAGraph AneOp) : Nat :=
  g.nodes.foldl (fun acc nd => max acc (opWeightGroupId nd.op)) 0

/-- Check whether any candidate `(logNE, fat, f, ocg)` single-task tiling satisfies `fitsProbe`
    and OCG safety. -/
private def convSingleTaskFits (target : Target) (sh : ConvSpec) (fitsProbe : Tiling → Bool) :
    Bool := Id.run do
  let maxF := min 4 (ceilLog2 sh.cout)
  for logNE in #[4, 3, 2, 1, 0] do
    for fat in #[0, 1] do
      for step in [:maxF + 1] do
        let f := maxF - step
        if f + fat <= logNE && (logNE - f - fat) <= 3 then
          if let some ocg := chooseConvOcg? target sh f then
            let probe : Tiling := {
              logNE := logNE, f := f, fat := fat, ocg := ocg,
              shPref := 0, shMax := 0, tileHeight := 1
            }
            if fitsProbe probe && (validateConvOcgSafety target sh probe).isOk then
              return true
  return false

/-- Binary-search the largest single-task output channel count `bestDc ∈ [1, cout]` satisfying
    `fits`, and partition `cout` into balanced slices of width `≤ bestDc`. -/
private def chooseOutputSlicesByFit (cout : Nat) (fits : Nat → Bool) (errMsg : String) :
    Except String (Array Nat) := do
  if fits cout then
    return #[cout]
  let mut bestDc : Nat := 0
  let mut lo : Nat := 1
  let mut hi : Nat := cout
  for _ in [:20] do
    if lo > hi then break
    let mid := (lo + hi) / 2
    if fits mid then
      bestDc := mid
      lo := mid + 1
    else
      if mid == 0 then break
      hi := mid - 1
  if bestDc == 0 then
    throw errMsg
  let numSlices := ceilDiv cout bestDc
  pure (balancedSlices cout numSlices).toArray

/-- Compute SOK channel slices for a general dense fp16 conv when single-task chunks exceed 64 KiB or coverage. -/
private def chooseConvDenseOutputSlices
    (target : Target) (fullSh : ConvSpec) (extraLutBytes : Nat) (hasEffBias : Bool) :
    Except String (Array Nat) :=
  chooseOutputSlicesByFit fullSh.cout
    (fun c =>
      let sh : ConvSpec := { fullSh with cout := c }
      convSingleTaskFits target sh fun probe =>
        (checkConvDenseChunks64K sh probe extraLutBytes (hasEffBias && c > 1)).isOk &&
        (validateConvCoverageSafety target sh probe).isOk)
    s!"SOK conv{fullSh.kh}x{fullSh.kw} split: even Cout=1 exceeds 64 KiB kernel chunk cap for Cin={fullSh.cin}"

/-- Compute SOK channel slices for a sparse `3x3 s=(2,2)` dense fp16 conv using exact
    weight-data-dependent per-group chunk sizes (`<= 64 KiB`) and single-round coverage (`<= 256`). -/
private def chooseConvSparseOutputSlices
    (target : Target) (fullSh : ConvSpec) (wBytes : ByteArray)
    (extraLutBytes : Nat) (hasEffBias : Bool) : Except String (Array Nat) := do
  let cout := fullSh.cout
  let nzPrefix ← fp16WeightNonZeroPrefix wBytes cout fullSh.cinW fullSh.taps
  let sliceFits (c0 dc : Nat) : Bool :=
    let sh : ConvSpec := { fullSh with cout := dc }
    convSingleTaskFits target sh fun probe =>
      (checkConvSparseChunks64K sh probe nzPrefix c0 extraLutBytes (hasEffBias && dc > 1)).isOk &&
      (validateConvCoverageSafety target sh probe).isOk
  if sliceFits 0 cout then
    return #[cout]
  if cout <= 1 then
    throw s!"SOK sparse conv3x3 s=2 split: even Cout=1 exceeds 64 KiB kernel chunk cap for Cin={fullSh.cin}"
  let partitionFits (slices : Array Nat) : Bool := Id.run do
    let starts := prefixStarts slices.toList
    for si in [:slices.size] do
      if !sliceFits starts[si]! slices[si]! then
        return false
    return true
  -- Binary-search the largest worst-case (all-nonzero) slice width `bestDcWorst ∈ [1, min cout 256]`
  -- to establish a guaranteed-safe upper bound `hiSlices` in O(log 256) checks.
  let worstFits (dc : Nat) : Bool :=
    let sh : ConvSpec := { fullSh with cout := dc }
    let nzPerCh := fullSh.cinW * fullSh.taps
    convSingleTaskFits target sh fun probe =>
      (checkConvSparseChunks64KWith sh probe (fun _ n => n * nzPerCh) extraLutBytes (hasEffBias && dc > 1)).isOk &&
      (validateConvCoverageSafety target sh probe).isOk
  let mut bestDcWorst : Nat := 0
  let mut lo : Nat := 1
  let mut hi : Nat := min cout 256
  for _ in [:10] do
    if lo > hi then break
    let mid := (lo + hi) / 2
    if worstFits mid then
      bestDcWorst := mid
      lo := mid + 1
    else
      if mid == 0 then break
      hi := mid - 1
  let loSlices := max 2 (ceilDiv cout 256)
  let hiSlices := if bestDcWorst > 0 then max loSlices (ceilDiv cout bestDcWorst) else cout
  if hiSlices - loSlices <= 32 then
    for k in [loSlices : hiSlices + 1] do
      let slices := (balancedSlices cout k).toArray
      if partitionFits slices then
        return slices
  else
    let mut bestK : Option Nat := none
    let mut sLo := loSlices
    let mut sHi := hiSlices
    for _ in [:20] do
      if sLo > sHi then break
      let mid := (sLo + sHi) / 2
      let slices := (balancedSlices cout mid).toArray
      if partitionFits slices then
        bestK := some mid
        if mid == 0 then break
        sHi := mid - 1
      else
        sLo := mid + 1
    if let some k := bestK then
      return (balancedSlices cout k).toArray
    if bestDcWorst > 0 then
      let fallback := (balancedSlices cout hiSlices).toArray
      if partitionFits fallback then
        return fallback
  throw s!"SOK sparse conv3x3 s=2 split: even Cout=1 exceeds 64 KiB kernel chunk cap for Cin={fullSh.cin}"

/-- Compute SOK channel slices for a quantized `3x3` dense stride-1 conv when single-task chunks exceed 64 KiB. -/
private def chooseConv3x3OutputSlicesQuant
    (target : Target) (h w cin cout : Nat) (q : QuantWeightSpec) (hasBias : Bool)
    (hasLut : Bool := false) : Except String (Array Nat) :=
  let fullSh : ConvSpec := {
    kernelSize := 3, mode := .dense, h := h, w := w, cin := cin, cout := cout, stride := 1, pad := .same
  }
  chooseOutputSlicesByFit cout
    (fun c =>
      let sh : ConvSpec := { fullSh with cout := c }
      let qp := quantChunkParamsFor q c hasBias hasLut
      convSingleTaskFits target sh fun probe =>
        (checkConvQuantChunks64K sh probe qp).isOk)
    s!"SOK quantized conv3x3 split: even Cout=1 exceeds 64 KiB kernel chunk cap for Cin={cin}"

/-- Validate exact scales and pin global `forcedBiasShift?` before SOK output-channel slicing
    when exact `storedScales` are pre-populated (including all `--strict-verified` graphs),
    while preserving per-slice `pexp` and `biasShift` packing for non-strict / direct inputs
    where `storedScales` is empty. -/
private def prepareQuantForSokSplit (q : QuantWeightSpec) (cout : Nat) (bias : Option ByteArray) :
    Except String QuantWeightSpec := do
  if !q.format.isInteger then
    pure q
  else
    let q ← q.materializeExactScales
    match bias with
    | none => pure q
    | some bBytes =>
      let mut rawH : Array UInt16 := Array.mkEmpty cout
      for o in [:cout] do
        rawH := rawH.push (← readU16LE bBytes (2 * o))
      let (bShift, _) ← foldQuantBiasesExact q.storedScales q.scalePexp rawH q.forcedBiasShift?
      pure { q with forcedBiasShift? := some bShift }

/-- Compute `(extraLutBytes, hasEffBias)` for an fp16 `neConv` node. -/
private def fp16ConvLutBudget (act : ConvActivation) (bias : Option ByteArray) :
    Except String (Nat × Bool) := do
  let lutPayload? ← match act with
    | .lut lspec => some <$> buildLutTable lspec
    | _ => pure none
  let shiftBits? := lutPayload?.bind (·.inputShiftBits)
  pure (if lutPayload?.isSome then lutTableBytes else 0, bias.isSome || shiftBits?.isSome)

/-- Validate quantized conv LUT compatibility and weight byte layout prior to SOK slice selection. -/
private def validateQuantConvForSok (ndName opLbl : String) (q : QuantWeightSpec)
    (act : ConvActivation) (cout cin taps : Nat) : Except String Unit := do
  if let .lut lspec := act then
    if !quantFormatSupportsLut q.format lspec then
      throw s!"node '{ndName}' ({opLbl}): fused LUT activation '{lspec.name}' is not supported with {q.format.name} weights"
  validateQuantWeightSpec q cout cin taps

/-- Mutable accumulation state threaded across `channelSplitPass`. -/
private structure SokEmitState where
  nodes : Array (IRNode AneOp)
  nodeMeta : Array AneNodeMeta
  shMap : Array (ValueId × Shape4D)
  nextVid : ValueId
  nextWgId : Nat

/-- Determine whether a `neConv` node needs SOK splitting and, if so, return
    `(slices, slicePad, aliasable)`. Returns `none` when ineligible or a single task fits. -/
private def planSokSlices?
    (target : Target) (isGraphOut : Bool) (ndName opLbl : String)
    (inSh : Shape4D) (kh kw sh sw cin cout : Nat) (pad : PadMode) (mode : ConvMode)
    (weight : WeightData) (bias : Option ByteArray) (act : ConvActivation)
    (hx vy : Nat) (edgePad : Bool) :
    Except String (Option (Array Nat × PadMode × Bool)) := do
  if !(hx == 1 && vy == 1 && !edgePad && mode == .dense) then
    return none
  let (slices, slicePad, aliasable) ←
    if kh == 1 && kw == 1 && sh == 1 && sw == 1 then
      let slices ← match weight with
        | .quant q =>
          validateQuantConvForSok ndName opLbl q act cout cin 1
          chooseConv1x1OutputSlicesQuant target inSh.h inSh.w cin cout q bias.isSome act.isLut
        | .fp16 _ =>
          let (extraLutBytes, hasEffBias) ← fp16ConvLutBudget act bias
          chooseConv1x1OutputSlices target inSh.h inSh.w cin cout extraLutBytes hasEffBias
      pure (slices, .same, true)
    else
      -- For non-1x1 convs, output surfaces require `cout == s.channels`, so aliasable is false when writing directly to an output surface
      let aliasable := !isGraphOut
      match weight with
      | .fp16 wBytes =>
        let fullSh : ConvSpec :=
          if kh == 3 && kw == 3 && sh == sw then
            { kernelSize := 3, mode := .dense, h := inSh.h, w := inSh.w,
              cin := cin, cout := cout, stride := sh, pad := pad }
          else
            { kernelSize := max kh kw, mode := .dense, h := inSh.h, w := inSh.w,
              cin := cin, cout := cout, stride := max sh sw, pad := pad,
              kh? := some kh, kw? := some kw, sy? := some sh, sx? := some sw }
        let (extraLutBytes, hasEffBias) ← fp16ConvLutBudget act bias
        let slices ←
          if fullSh.isSparse then
            chooseConvSparseOutputSlices target fullSh wBytes extraLutBytes hasEffBias
          else
            chooseConvDenseOutputSlices target fullSh extraLutBytes hasEffBias
        pure (slices, pad, aliasable)
      | .quant q =>
        if kh == 3 && kw == 3 && sh == 1 && sw == 1 then
          validateQuantConvForSok ndName opLbl q act cout cin 9
          let slices ← chooseConv3x3OutputSlicesQuant target inSh.h inSh.w cin cout q bias.isSome act.isLut
          pure (slices, pad, aliasable)
        else
          return none
  if slices.size <= 1 then
    return none
  return some (slices, slicePad, aliasable)

/-- Validate fp16/quant weight & bias byte lengths, emit `slices.size` parallel SOK conv slices
    with globally fresh `weightGroupId`s, and append the `sok_concat` `dmaView` join node. -/
private def emitSokSplit
    (st : SokEmitState)
    (ndName : String) (ndMeta : AneNodeMeta)
    (inVid outVid : ValueId) (outTy : TensorType) (outSh : Shape4D)
    (kh kw sh sw cin cout : Nat) (slicePad : PadMode)
    (weight : WeightData) (bias : Option ByteArray) (act : ConvActivation)
    (tiling : Option ConvTilePlan) (opLbl : String)
    (slices : Array Nat) (aliasable : Bool) :
    Except String SokEmitState := do
  let taps := kh * kw
  if let .fp16 wBytes := weight then
    if wBytes.size != 2 * cout * cin * taps then
      throw s!"node '{ndName}' ({opLbl}): weights byte size {wBytes.size} != expected {2 * cout * cin * taps}"
  if let some b := bias then
    if b.size != 2 * cout then
      throw s!"node '{ndName}' ({opLbl}): bias byte size {b.size} != expected {2 * cout}"
  let sliceWeight : Nat → Nat → Except String WeightData ← match weight with
    | .fp16 wBytes =>
      pure fun c0 dc =>
        pure (.fp16 (wBytes.extract (2 * c0 * cin * taps) (2 * (c0 + dc) * cin * taps)))
    | .quant q =>
      let qPrep ← prepareQuantForSokSplit q cout bias
      pure fun c0 dc =>
        .quant <$> sliceQuantWeightSpec qPrep c0 dc cin taps
  let starts := prefixStarts slices.toList
  let mut nodes := st.nodes
  let mut nodeMeta := st.nodeMeta
  let mut shMap := st.shMap
  let mut nextVid := st.nextVid
  let mut nextWgId := st.nextWgId
  let mut sliceVids : Array ValueId := Array.mkEmpty slices.size
  let mut sliceShapes : Array Shape4D := Array.mkEmpty slices.size
  let sliceMeta := { ndMeta with logicalId := ndName }
  for si in [:slices.size] do
    let c0 := starts[si]!
    let dc := slices[si]!
    let wSlice ← sliceWeight c0 dc
    let bSlice? := bias.map fun b => b.extract (2 * c0) (2 * (c0 + dc))
    let slVid := nextVid; nextVid := nextVid + 1
    let slSh : Shape4D := { outSh with c := dc }
    let slWg := nextWgId; nextWgId := nextWgId + 1
    nodes := nodes.push {
      name := s!"{ndName}_s{si}"
      op := .neConv kh kw sh sw slicePad .dense cin dc wSlice bSlice? act tiling slWg opLbl
      inputs := #[inVid]
      outputs := #[(slVid, shape4DToTensorType slSh)]
    }
    nodeMeta := nodeMeta.push sliceMeta
    shMap := shMap.push (slVid, slSh)
    sliceVids := sliceVids.push slVid
    sliceShapes := sliceShapes.push slSh
  let joinDesc := dmaViewSpecFromConcat sliceShapes 1 outSh (aliasable := aliasable)
  nodes := nodes.push {
    name := s!"{ndName}_sok_join"
    op := .dmaView joinDesc "sok_concat"
    inputs := sliceVids
    outputs := #[(outVid, outTy)]
  }
  nodeMeta := nodeMeta.push sliceMeta
  shMap := shMap.push (outVid, outSh)
  pure { nodes, nodeMeta, shMap, nextVid, nextWgId }

/-- Pure SSA SOK (Split-Output-Channels) pass on `AneProgram` (`SSAGraph AneOp`).
    Splits any wide-`Cout` or >64 KiB-chunk `neConv` node (1x1 fp16/quant, general dense fp16
    including 3x3 dense stride-2 sparse, and 3x3 dense stride-1 quant) into parallel channel
    slices (each assigned a globally fresh `weightGroupId`) + an `AneOp.dmaView` `concat(axis=1)`
    join node (`aliasable := true` for 1x1 and non-output non-1x1 so L3 `MemoryPlan` lowers it
    with zero copies!). -/
def channelSplitPass (prog : AneProgram) : Except String AneProgram := do
  let g := prog.graph
  let mut st : SokEmitState := {
    nodes := Array.mkEmpty g.nodes.size
    nodeMeta := Array.mkEmpty g.nodes.size
    shMap := #[]
    nextVid := g.nextValueId
    nextWgId := maxExistingWeightGroupId g + 1
  }
  for (vid, _, ty) in g.inputs do
    st := { st with shMap := st.shMap.push (vid, ← tensorTypeToShape4D ty "ChannelSplit input") }

  let lookupSh := fun (m : Array (ValueId × Shape4D)) (v : ValueId) => do
    match m.find? fun p => p.1 == v with
    | some (_, s) => pure s
    | none => throw s!"ChannelSplit: missing shape for SSA value %{v}"

  for idx in [:g.nodes.size] do
    let nd := g.nodes[idx]!
    let ndMeta := prog.getNodeMeta idx
    match nd.op with
    | .neConv kh kw sh sw pad mode cin cout weight bias act tiling _wgId opLbl hx vy edgePad =>
      if nd.inputs.size != 1 || nd.outputs.size != 1 then
        throw s!"ChannelSplit: neConv '{nd.name}' expects 1 input and 1 output"
      let inVid := nd.inputs[0]!
      let (outVid, outTy) := nd.outputs[0]!
      let inSh ← lookupSh st.shMap inVid
      let outSh ← tensorTypeToShape4D outTy s!"ChannelSplit '{nd.name}'"
      let plan? ← planSokSlices? g.target (g.outputs.contains outVid) nd.name opLbl
        inSh kh kw sh sw cin cout pad mode weight bias act hx vy edgePad
      match plan? with
      | some (slices, slicePad, aliasable) =>
        st ← emitSokSplit st nd.name ndMeta inVid outVid outTy outSh
          kh kw sh sw cin cout slicePad weight bias act tiling opLbl slices aliasable
      | none =>
        st := { st with
          nodes := st.nodes.push nd
          nodeMeta := st.nodeMeta.push ndMeta
          shMap := st.shMap.push (outVid, outSh) }

    | _ =>
      let mut shMap := st.shMap
      for (ov, oty) in nd.outputs do
        shMap := shMap.push (ov, ← tensorTypeToShape4D oty s!"ChannelSplit '{nd.name}'")
      st := { st with
        nodes := st.nodes.push nd
        nodeMeta := st.nodeMeta.push ndMeta
        shMap := shMap }

  pure { prog with graph := { g with nodes := st.nodes }, nodeMeta := st.nodeMeta }

end Vane.Backend.ChannelSplit
