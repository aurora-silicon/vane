module

public import Vane.Backend.ValidateCoreToAne
import Vane.IR.Passes.Quantize
import Vane.IR.Validate

public section

namespace Vane.Backend.LayoutSelect

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Register
open Vane.Tiling
open Vane.Quant
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Conv
open Vane.View
open Vane.Matmul
open Vane.IR
open Vane.Ane

-- ============================================================================
-- Options & 4D Canonicalization Helpers
-- ============================================================================

/-- Configuration options for L1b (`CoreOp`) → L2 (`AneOp`) layout selection. -/
structure LayoutSelectOptions where
  placement : EdgePlacementMode := .auto
  allowViewOps : Bool := true
  outputNames : Array String := #[]
  donations : Array (Nat × Nat) := #[]
  deriving BEq, Inhabited

/-- Compute right-aligned ONNX numpy-style broadcast shape of `a` and `b`. -/
def broadcastShapes (a b : Array Nat) : Except String (Array Nat) := do
  let outRank := max a.size b.size
  let mut out : Array Nat := Array.mkEmpty outRank
  for i in [:outRank] do
    let da := if i + a.size >= outRank then a[i + a.size - outRank]! else 1
    let db := if i + b.size >= outRank then b[i + b.size - outRank]! else 1
    if da != db && da != 1 && db != 1 then
      throw s!"incompatible ONNX broadcast shapes {a.toList} and {b.toList} at axis {i} ({da} vs {db})"
    out := out.push (max da db)
  pure out

/-- Convert a logical rank-N tensor shape (2D `[1,C]`, 3D `[H,M,K]`, or 4D `[1,C,H,W]`)
    into its canonical ANE 4D physical layout `[1, C, H, W]`. -/
def logicalToShape4D (dims : Array Nat) (ctx : String) : Except String Shape4D := do
  if dims.size == 4 then
    if dims[0]! != 1 then
      throw s!"{ctx}: batch dimension N={dims[0]!} != 1"
    pure { n := 1, c := dims[1]!, h := dims[2]!, w := dims[3]! }
  else if dims.size == 3 then
    pure { n := 1, c := dims[0]! * dims[1]!, h := 1, w := dims[2]! }
  else if dims.size == 2 then
    if dims[0]! != 1 then
      throw s!"{ctx}: batch dimension N={dims[0]!} != 1"
    pure { n := 1, c := dims[1]!, h := 1, w := 1 }
  else
    throw s!"{ctx}: unsupported logical tensor rank {dims.size} ({dims.toList})"

private def matmul4DShape (h m k : Nat) : Shape4D :=
  { n := 1, c := h, h := m, w := k }

private def matmulStackedShape (h m k : Nat) : Shape4D :=
  { n := 1, c := h * m, h := 1, w := k }

private def sanitizeName (raw : String) (used : Array String) : String × Array String :=
  let cleaned := String.ofList <| raw.toList.map fun c =>
    if (c >= 'a' && c <= 'z') || (c >= 'A' && c <= 'Z') || (c >= '0' && c <= '9') ||
       c == '_' || c == '-' then c else '_'
  let chars := cleaned.toList
  let trimmed := ((chars.dropWhile (· == '_')).reverse.dropWhile (· == '_')).reverse
  let base0 := String.ofList trimmed
  let base := if base0.isEmpty then "node" else base0
  if !used.contains base then
    (base, used.push base)
  else Id.run do
    for idx in [2 : used.size + 4] do
      let cand := s!"{base}_{idx}"
      if !used.contains cand then
        return (cand, used.push cand)
    let fallback := s!"{base}_{used.size + 4}"
    return (fallback, used.push fallback)

private def resolveBroadcast (shapeA shapeB : Array Nat) (ctx : String) :
    Except String (Array Nat × Shape4D) := do
  let outLogical ← match broadcastShapes shapeA shapeB with
    | .ok s => pure s
    | .error e => throw s!"{ctx}: {e}"
  let expectedVane ← logicalToShape4D outLogical ctx
  let vA ← logicalToShape4D shapeA ctx
  let vB ← logicalToShape4D shapeB ctx
  let dA : TensorDims := { c := vA.c, h := vA.h, w := vA.w }
  let dB : TensorDims := { c := vB.c, h := vB.h, w := vB.w }
  let outD ← broadcastDims dA dB
  let outVane : Shape4D := { n := 1, c := outD.c, h := outD.h, w := outD.w }
  if outVane != expectedVane then
    throw s!"{ctx}: ONNX broadcast {shapeA.toList} x {shapeB.toList} -> {outLogical.toList} is incompatible with ANE physical layout {outVane.toArray.toList}"
  let checkOp := fun (sh : Array Nat) (v : Shape4D) (side : String) => do
    if v.numElems == 1 then pure ()
    else if sh.size != outLogical.size then
      throw s!"{ctx}: {side} shape {sh.toList} cannot broadcast to {outLogical.toList} under ANE physical layout"
    else if outLogical.size == 3 then
      let hX := sh[0]!; let mX := sh[1]!
      let hO := outLogical[0]!; let mO := outLogical[1]!
      if !((hX == hO && mX == mO) || (hX == 1 && mX == 1)) then
        throw s!"{ctx}: 3D broadcast {shapeA.toList} x {shapeB.toList} requires matching (H, M) or (1, 1) on {side}"
    else pure ()
  checkOp shapeA vA "LHS"
  checkOp shapeB vB "RHS"
  pure (outLogical, outVane)

private def resolveConvPadMode (h w kh kw sh sw : Nat) (pads : Array Nat) (ctx : String) :
    Except String (PadMode × Nat × Nat) := do
  if pads.size != 4 then
    throw s!"{ctx}: conv pads must have length 4, got {pads.size}"
  let pt := pads[0]!; let pl := pads[1]!; let pb := pads[2]!; let pr := pads[3]!
  if pt >= kh || pl >= kw || pb >= kh || pr >= kw then
    throw s!"{ctx}: conv({kh}x{kw}) pads=[{pt},{pl},{pb},{pr}] must satisfy pt,pb < {kh} and pl,pr < {kw}"
  if h + pt + pb < kh || w + pl + pr < kw then
    throw s!"{ctx}: conv({kh}x{kw}) padded spatial dims ({h + pt + pb},{w + pl + pr}) < ({kh},{kw})"
  let onnxHo := (h + pt + pb - kh) / sh + 1
  let onnxWo := (w + pl + pr - kw) / sw + 1
  if onnxHo == 0 || onnxWo == 0 then
    throw s!"{ctx}: conv({kh}x{kw}) produced zero output dims ({onnxHo}x{onnxWo})"
  if kh == 2 && pt == 0 && (onnxHo - 1) * sh + 2 > h then
    throw s!"{ctx}: conv({kh}x{kw}) with pt=0 and bottom overhang is forbidden on H16"
  if kw == 2 && pl == 0 && (onnxWo - 1) * sw + 2 > w then
    throw s!"{ctx}: conv({kh}x{kw}) with pl=0 and right overhang is forbidden on H16"
  if h >= kh && w >= kw && pt == 0 && pl == 0 && pb == 0 && pr == 0 then
    let validHo := (h - kh) / sh + 1
    let validWo := (w - kw) / sw + 1
    if onnxHo == validHo && onnxWo == validWo then
      return (.valid, validHo, validWo)
  let sameHo := ceilDiv h sh
  let sameWo := ceilDiv w sw
  let padTotalH := if (sameHo - 1) * sh + kh > h then (sameHo - 1) * sh + kh - h else 0
  let padTotalW := if (sameWo - 1) * sw + kw > w then (sameWo - 1) * sw + kw - w else 0
  let ptS := padTotalH / 2
  let plS := padTotalW / 2
  let pbS := padTotalH - ptS
  let prS := padTotalW - plS
  if onnxHo == sameHo && onnxWo == sameWo && pt == ptS && pl == plS && pb == pbS && pr == prS then
    return (.same, sameHo, sameWo)
  return (.explicit pt pl pb pr, onnxHo, onnxWo)

private def ln2Const : Float := 0.6931471805599453

/-- Plan an intermediate T-mode 4D transpose into DRAM scratch when `kernelOutEnd > y.span`
    (matching `planMatmulScratchTranspose` semantics: reserves `reqScratch = alignUp (max y.span kernelOutEnd) 64`). -/
private def planTransposeScratch (x : Shape4D) (perm : Array Nat) : Except String (ViewPlan × Nat) := do
  match planTranspose x perm with
  | .ok vp => pure (vp, alignUp vp.outShape.span 64)
  | .error _ =>
    x.validate "transpose input"
    if perm.size != 4 then
      throw s!"transpose: perm must have length 4, got {perm.size}"
    let mut seen : Array Bool := Array.replicate 4 false
    for p in perm do
      if p >= 4 then throw s!"transpose: perm axis {p} out of range 0..3"
      if seen[p]! then throw s!"transpose: duplicate axis {p} in perm"
      seen := seen.set! p true
    let xArr := x.toArray
    let y ← Shape4D.ofArray #[xArr[perm[0]!]!, xArr[perm[1]!]!, xArr[perm[2]!]!, xArr[perm[3]!]!]
    y.validate "transpose output"
    if y.n != 1 then
      throw s!"transpose: output batch dimension must be 1, got {y.n}"
    if perm[3]! == 3 || (x.w == 1 && y.w == 1) then
      let vp ← planTranspose x perm
      return (vp, alignUp y.span 64)
    let xs := x.dramStrides
    let ys := y.dramStrides
    let aC := perm[3]!
    let posOf := fun (ax : Nat) => Id.run do
      for i in [:4] do
        if perm[i]! == ax then return i
      return 0
    let rem : Array Nat := (#[0, 1, 2] : Array Nat).filter (· != aC)
    let (aN, aH) :=
      if xArr[rem[0]!]! == 1 && xArr[rem[1]!]! > 1 && posOf rem[1]! < posOf 3 then (rem[1]!, rem[0]!)
      else (rem[0]!, rem[1]!)
    let tn := xArr[aN]!; let tc := xArr[aC]!; let th := xArr[aH]!; let tw := xArr[3]!
    if tc > 128 then
      throw s!"transpose T-mode ({x.n}x{x.c}x{x.h}x{x.w} -> {y.n}x{y.c}x{y.h}x{y.w}): channel count C={tc} exceeds single-task T-mode coverage bound 128"
    let inNSt := if tn > 1 then xs[aN]! else 0
    let inPSt := if tc > 1 then xs[aC]! else 0
    let inRSt := if th > 1 then xs[aH]! else 0
    let outNSt := if tn > 1 then ys[posOf aN]! else 0
    let outPSt := if tw > 1 then ys[posOf 3]! else 0
    let outRSt := if th > 1 then ys[posOf aH]! else 0
    let kernelOutEnd := alignUp (2 * tw + (th - 1) * outRSt + (tc - 1) * outPSt + (tn - 1) * outNSt) 64
    let reqScratch := alignUp (max y.span kernelOutEnd) 64
    let cp : ViewCopy := {
      n := tn, c := tc, h := th, w := tw, d := 1, inOff := 0
      inNStride := inNSt, inPlaneStride := inPSt, inRowStride := inRSt, outOff := 0
      outNStride := outNSt, outPlaneStride := outPSt, outRowStride := outRSt
      transposeCW := true, inBuf := 0, outBuf := 0
    }
    pure ({ opName := "transpose", inShapes := #[x], outShape := y, copies := #[cp] }, reqScratch)

-- ============================================================================
-- Layout Selection State Monad & Emission Helpers
-- ============================================================================

private structure LayoutState where
  target : Target
  allowViewOps : Bool
  graphOutputs : Array ValueId
  usedNames : Array String := #[]
  aneInputs : Array (ValueId × String × TensorType) := #[]
  staticInputDecls : Array (ValueId × String × TensorType) := #[]
  staticConsts : Array (ValueId × Array UInt16) := #[]
  staticCache : Array (ValueId × Shape4D × ValueId) := #[]
  valMap : Array (ValueId × ValueId) := #[]
  logTyMap : Array (ValueId × TensorType) := #[]
  sh4Map : Array (ValueId × Shape4D) := #[]
  constMap : Array (ValueId × TensorType × ConstPayload) := #[]
  deqMap : Array (ValueId × QuantFormat × ValueId) := #[]
  nextId : ValueId := 0
  aneNodes : Array (IRNode AneOp) := #[]
  nodeMeta : Array AneNodeMeta := #[]
  weightCount : Nat := 0
  weightBytes : Nat := 0
  nextWgId : Nat := 1

private abbrev LayoutM := StateT LayoutState (Except String)

private def freshName (raw : String) : LayoutM String :=
  modifyGet fun st =>
    let (nm, u') := sanitizeName raw st.usedNames
    (nm, { st with usedNames := u' })

private def allocVid : LayoutM ValueId :=
  modifyGet fun st => (st.nextId, { st with nextId := st.nextId + 1 })

private def allocWgId : LayoutM Nat :=
  modifyGet fun st => (st.nextWgId, { st with nextWgId := st.nextWgId + 1 })

private def recordWeights (count bytes : Nat) : LayoutM Unit :=
  modify fun st => { st with weightCount := st.weightCount + count, weightBytes := st.weightBytes + bytes }

private def pushAneNode (nm : String) (op : AneOp) (inps : Array ValueId) (outSh : Shape4D)
    (logicalNm : String := "") (outPlace? : Option EdgePlacementMode := none) : LayoutM ValueId :=
  modifyGet fun st =>
    let vid := st.nextId
    let nd : IRNode AneOp := {
      name := nm, op := op, inputs := inps, outputs := #[(vid, shape4DToTensorType outSh)]
    }
    let ndMeta : AneNodeMeta := {
      logicalId := if logicalNm.isEmpty then nm else logicalNm
      outPlacement := outPlace?
    }
    (vid, { st with
      aneNodes := st.aneNodes.push nd, nodeMeta := st.nodeMeta.push ndMeta
      sh4Map := st.sh4Map.push (vid, outSh), nextId := vid + 1 })

private def emitPeUnary (nm : String) (op : PeOp) (inVid : ValueId) (sh : Shape4D) : LayoutM ValueId :=
  pushAneNode nm (.pe (.unary op)) #[inVid] sh

private def emitNeAct (nm : String) (act : NeActSpec) (inVid : ValueId) (sh : Shape4D) : LayoutM ValueId := do
  let wg ← allocWgId
  pushAneNode nm (.neAct (.act act) none wg) #[inVid] sh

private def emitPlanView (nm : String) (inSh : Shape4D) (vp : ViewPlan) (label : String)
    (inVid : ValueId) (aliasable : Bool := false) : LayoutM ValueId :=
  pushAneNode nm (.dmaView (dmaViewSpecFromPlan inSh vp (aliasable := aliasable)) label) #[inVid] vp.outShape

private def registerVal (coreVid aneVid : ValueId) (logTy : TensorType) : LayoutM Unit :=
  modify fun st => { st with
    valMap := st.valMap.push (coreVid, aneVid)
    logTyMap := st.logTyMap.push (coreVid, logTy) }

private def lookupVal (v : ValueId) (ctx : String) : LayoutM ValueId := do
  let st ← get
  match st.valMap.find? (·.1 == v) with
  | some (_, av) => pure av
  | none =>
    if (st.deqMap.find? (·.1 == v)).isSome then
      throw s!"{ctx}: CoreOp.dequantize value %{v} can only be consumed as a Conv weight input"
    throw s!"{ctx}: unknown runtime SSA value %{v}"

private def lookupLogTy (v : ValueId) (ctx : String) : LayoutM TensorType := do
  match (← get).logTyMap.find? (·.1 == v) with
  | some (_, ty) => pure ty
  | none => throw s!"{ctx}: unknown SSA type for %{v}"

private def lookupValWithShape (v : ValueId) (ctx : String) : LayoutM (ValueId × TensorType × Shape4D) := do
  let av ← lookupVal v ctx
  let ty ← lookupLogTy v ctx
  let sh ← logicalToShape4D ty.shape ctx
  pure (av, ty, sh)

private def lookupConst (v : ValueId) : LayoutM (Option (TensorType × ConstPayload)) :=
  return ((← get).constMap.find? (·.1 == v)).map fun e => (e.2.1, e.2.2)

private def lookupDeq (v : ValueId) : LayoutM (Option (ValueId × QuantFormat × ValueId)) :=
  return (← get).deqMap.find? (·.1 == v)

/-- Bind an arbitrary 4D FP16 static constant tensor `[1, Cc, Hc, Wc]` into the bundled static
    constant input surface (`constants.bin`), deduplicated by `(coreVid, cSh)`.
    Emits ZERO compute/copy tasks and imposes ZERO quantization or `q15BiasRoundtripOk` loss. -/
private def bindStaticConst4D (cVid : ValueId) (cSh : Shape4D) (words : Array UInt16)
    (baseLabel : String) : LayoutM ValueId := do
  let expected := cSh.c * (cSh.h * cSh.w)
  if words.size != expected then
    throw s!"{baseLabel}: constant element count {words.size} != {cSh.c}*{cSh.h}*{cSh.w}"
  match (← get).staticCache.find? fun e => e.1 == cVid && e.2.1 == cSh with
  | some (_, _, existingAVid) => pure existingAVid
  | none =>
    let av ← allocVid
    let nm ← freshName baseLabel
    modify fun s => { s with
      staticInputDecls := s.staticInputDecls.push (av, nm, shape4DToTensorType cSh)
      staticConsts := s.staticConsts.push (av, words)
      sh4Map := s.sh4Map.push (av, cSh)
      staticCache := s.staticCache.push (cVid, cSh, av)
    }
    pure av

-- ============================================================================
-- Per-Op CoreOp → AneOp Lowering Helpers
-- ============================================================================

private def lowerConv (nd : IRNode CoreOp) (baseName ctx : String)
    (kh kw sh sw : Nat) (pads : Array Nat) (groups : Nat) (hasBias : Bool) (act : ConvActivation) :
    LayoutM Unit := do
  if nd.inputs.size < 2 || nd.outputs.size != 1 then
    throw s!"{ctx}: conv expects >= 2 inputs and 1 output"
  let xId := nd.inputs[0]!; let wId := nd.inputs[1]!
  let (outVid, outTy) := nd.outputs[0]!
  let xAVid ← lookupVal xId ctx
  let xTy ← lookupLogTy xId ctx
  if xTy.shape.size != 4 && xTy.shape.size != 2 then
    throw s!"{ctx}: conv requires 4D [1,C,H,W] or 2D [1,C] input, got rank {xTy.shape.size} ({xTy.shape.toList})"
  let xSh4 ← logicalToShape4D xTy.shape ctx
  let cin := xSh4.c; let h := xSh4.h; let w := xSh4.w

  let bBytes? ←
    if hasBias then
      if nd.inputs.size < 3 then throw s!"{ctx}: conv hasBias=true but missing bias input"
      let bId := nd.inputs[2]!
      let some (_, bPay) ← lookupConst bId | throw s!"{ctx}: conv bias %{bId} must be a constant"
      let bb ← bPay.toFp16Bytes s!"{baseName}_bias"
      recordWeights 1 bb.size
      pure (some bb)
    else pure none

  let (wTy, weightData) ←
    match ← lookupDeq wId with
    | some (_, fmt, qId) =>
      let some (qTy, .quant qSpec) ← lookupConst qId
        | throw s!"{ctx}: dequantize input %{qId} must be a quantized constant"
      if fmt != qSpec.format then
        throw s!"{ctx}: dequantize format '{fmt.name}' does not match quantized constant format '{qSpec.format.name}'"
      if qTy.shape.size != 4 then
        throw s!"{ctx}: quantized weight must be 4D, got {qTy.shape.toList}"
      if qTy.shape[2]! != kh || qTy.shape[3]! != kw then
        throw s!"{ctx}: quantized conv weight kernel dims [{qTy.shape[2]!},{qTy.shape[3]!}] != expected [{kh},{kw}]"
      let cout := qTy.shape[0]!; let cinW := qTy.shape[1]!
      let actOk := match act with
        | .none | .relu => true
        | .lut lspec => quantFormatSupportsLut qSpec.format lspec
      if groups == 1 && sh == 1 && sw == 1 && ((kh == 1 && kw == 1) || (kh == 3 && kw == 3)) && actOk then
        validateQuantWeightSpec qSpec cout cinW (kh * kw)
        recordWeights 1 qSpec.codes.size
        pure (qTy, WeightData.quant qSpec)
      else
        let bs ← dequantizeSpecToFp16 qSpec cout (cinW * kh * kw)
        recordWeights 1 bs.size
        pure (qTy, WeightData.fp16 bs)
    | none =>
      let some (wTy, wPay) ← lookupConst wId
        | throw s!"{ctx}: conv weight %{wId} must be a constant or dequantize(const)"
      let bs ← wPay.toFp16Bytes s!"{baseName}_weights"
      recordWeights 1 bs.size
      pure (wTy, WeightData.fp16 bs)

  if wTy.shape.size != 4 then
    throw s!"{ctx}: conv weight must be 4D [Cout,Cin/G,kH,kW], got {wTy.shape.toList}"
  if wTy.shape[2]! != kh || wTy.shape[3]! != kw then
    throw s!"{ctx}: conv weight kernel dims [{wTy.shape[2]!},{wTy.shape[3]!}] != expected [{kh},{kw}]"
  let cout := wTy.shape[0]!; let cinPerG := wTy.shape[1]!
  if groups == 0 || cin % groups != 0 || cout % groups != 0 || cin / groups != cinPerG then
    throw s!"{ctx}: incompatible Conv channels cin={cin} cout={cout} group={groups} weight_cin_per_g={cinPerG}"

  let wgId ← allocWgId
  let (padMode, mode, outSh, lbl) ←
    if kh == 1 && kw == 1 && sh == 1 && sw == 1 then
      if groups != 1 then throw s!"{ctx}: conv1x1 requires group=1, got {groups}"
      if pads != #[0, 0, 0, 0] then throw s!"{ctx}: conv1x1 requires pads [0,0,0,0], got {pads.toList}"
      let lbl := if xTy.shape.size == 2 then "linear" else "conv1x1"
      pure (PadMode.same, ConvMode.dense, ({ n := 1, c := cout, h := h, w := w } : Shape4D), lbl)
    else if 1 ≤ kh && kh ≤ 16 && 1 ≤ kw && kw ≤ 8 then
      if (sh != 1 && sh != 2) || (sw != 1 && sw != 2) then
        throw s!"{ctx}: conv{kh}x{kw} requires strides 1 or 2, got [{sh},{sw}]"
      let mode ←
        if groups == 1 then pure ConvMode.dense
        else if groups == cin && cout == cin then pure ConvMode.depthwise
        else throw s!"{ctx}: grouped conv{kh}x{kw} (group={groups}, cin={cin}, cout={cout}) is not supported"
      let (padMode, ho, wo) ← resolveConvPadMode h w kh kw sh sw pads ctx
      let lbl := if kh == 3 && kw == 3 then "conv3x3" else s!"conv{kh}x{kw}"
      pure (padMode, mode, ({ n := 1, c := cout, h := ho, w := wo } : Shape4D), lbl)
    else
      throw s!"{ctx}: unsupported Conv kernel size {kh}x{kw} (supported: 1..16 x 1..8)"
  let aOut ← pushAneNode baseName
    (.neConv kh kw sh sw padMode mode cin cout weightData bBytes? act none wgId lbl) #[xAVid] outSh
  registerVal outVid aOut outTy

private def choosePhaseConvSokSlices
    (target : Target) (fullSh : ConvSpec) (act : ConvActivation) (bias? : Option ByteArray)
    (ctx : String) : Except String (Array Nat) := do
  let lutPayload? ← match act with
    | .lut lspec => some <$> buildLutTable lspec
    | _ => pure none
  let extraLutBytes := if lutPayload?.isSome then lutTableBytes else 0
  let shiftBits? := lutPayload?.bind (·.inputShiftBits)
  let hasEffBias := bias?.isSome || shiftBits?.isSome
  let fits (dc : Nat) : Bool :=
    let sh : ConvSpec := { fullSh with cout := dc }
    let biasInK := hasEffBias && (dc > 1 || sh.isPhaseConv)
    (chooseConvTiling target sh extraLutBytes biasInK).isOk
  if fits fullSh.cout then
    return #[fullSh.cout]
  let mut bestDc : Nat := 0
  let mut lo : Nat := 1
  let mut hi : Nat := fullSh.cout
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
    throw s!"{ctx}: phaseConv SOK split failed (even Cout=1 exceeds 64 KiB kernel chunk / L2 cap for Cin={fullSh.cin}, hx={fullSh.hx}, vy={fullSh.vy})"
  let numSlices := ceilDiv fullSh.cout bestDc
  let base := fullSh.cout / numSlices
  let rem := fullSh.cout % numSlices
  let mut out : Array Nat := Array.mkEmpty numSlices
  for i in [:numSlices] do
    out := out.push (base + if i < rem then 1 else 0)
  pure out

private def lowerPhaseConv (nd : IRNode CoreOp) (baseName ctx : String)
    (kh kw sh sw : Nat) (pads : Array Nat) (groups hx vy : Nat)
    (edgePad hasBias : Bool) (act : ConvActivation) :
    LayoutM Unit := do
  let expIn := if hasBias then 3 else 2
  if nd.inputs.size != expIn || nd.outputs.size != 1 then
    throw s!"{ctx}: phaseConv expects {expIn} inputs and 1 output (got {nd.inputs.size} inputs, {nd.outputs.size} outputs)"
  if (hx != 1 && hx != 2) || (vy != 1 && vy != 2) then
    throw s!"{ctx}: phaseConv requires hx, vy in (1, 2), got hx={hx}, vy={vy}"
  let xId := nd.inputs[0]!; let wId := nd.inputs[1]!
  let (outVid, outTy) := nd.outputs[0]!
  let xAVid ← lookupVal xId ctx
  let xTy ← lookupLogTy xId ctx
  if xTy.shape.size == 4 && outTy.shape.size == 4 then
    if xTy.shape[0]! != 1 || outTy.shape[0]! != 1 then
      throw s!"{ctx}: phaseConv 4D requires batch N=1, got {xTy.shape.toList} -> {outTy.shape.toList}"
  else if xTy.shape.size == 3 && outTy.shape.size == 3 then
    if xTy.shape[0]! != 1 || outTy.shape[0]! != 1 then
      throw s!"{ctx}: phaseConv 3D requires batch N=1, got {xTy.shape.toList} -> {outTy.shape.toList}"
    if kh != 1 || sh != 1 || vy != 1 || pads.size != 4 || pads[0]! != 0 || pads[2]! != 0 then
      throw s!"{ctx}: phaseConv 3D requires kh=1, sy=1, vy=1, pt=0, pb=0 (got kh={kh}, sy={sh}, vy={vy}, pads={pads.toList})"
  else
    throw s!"{ctx}: phaseConv requires 4D [1,C,H,W] or 3D [1,C,W] input/output, got {xTy.shape.toList} -> {outTy.shape.toList}"

  let xSh4 ← logicalToShape4D xTy.shape ctx
  let outSh4 ← logicalToShape4D outTy.shape ctx
  let cin := xSh4.c; let h := xSh4.h; let w := xSh4.w
  let cout := outSh4.c
  let phases := hx * vy
  let totalLanes := cout * phases

  let bBytes? ←
    if hasBias then
      let bId := nd.inputs[2]!
      let some (bTy, bPay) ← lookupConst bId
        | throw s!"{ctx}: phaseConv bias %{bId} must be a constant"
      if bTy.shape != #[totalLanes] then
        throw s!"{ctx}: phaseConv bias shape {bTy.shape.toList} != expected [{totalLanes}]"
      let bb ← bPay.toFp16Bytes s!"{baseName}_bias"
      recordWeights 1 bb.size
      pure (some bb)
    else pure none

  if (← lookupDeq wId).isSome then
    throw s!"{ctx}: phaseConv does not support quantized weights"
  let some (wTy, wPay) ← lookupConst wId
    | throw s!"{ctx}: phaseConv weight %{wId} must be a constant"
  let wBytes ← wPay.toFp16Bytes s!"{baseName}_weights"
  recordWeights 1 wBytes.size

  if wTy.shape.size != 4 then
    throw s!"{ctx}: phaseConv weight must be 4D [Cout*vy*hx,Cin/G,kH,kW], got {wTy.shape.toList}"
  if wTy.shape[0]! != totalLanes || wTy.shape[2]! != kh || wTy.shape[3]! != kw then
    throw s!"{ctx}: phaseConv weight shape {wTy.shape.toList} incompatible with totalLanes={totalLanes}, k={kh}x{kw}"
  let cinPerG := wTy.shape[1]!

  let (padMode, mode, outSh, lbl) ←
    if kh == 1 && kw == 1 && sh == 1 && sw == 1 then
      if groups != 1 then throw s!"{ctx}: phaseConv 1x1 requires group=1, got {groups}"
      if pads != #[0, 0, 0, 0] then throw s!"{ctx}: phaseConv 1x1 requires pads [0,0,0,0], got {pads.toList}"
      if cinPerG != cin then
        throw s!"{ctx}: phaseConv 1x1 weight cin={cinPerG} != input cin={cin}"
      let lbl := s!"phase_conv1x1_{hx}x{vy}"
      pure (PadMode.same, ConvMode.dense, ({ n := 1, c := cout, h := h * vy, w := w * hx } : Shape4D), lbl)
    else if 1 ≤ kh && kh ≤ 16 && 1 ≤ kw && kw ≤ 8 then
      if (sh != 1 && sh != 2) || (sw != 1 && sw != 2) then
        throw s!"{ctx}: phaseConv {kh}x{kw} requires strides 1 or 2, got [{sh},{sw}]"
      let mode ←
        if groups == 1 then
          if cinPerG != cin then
            throw s!"{ctx}: dense phaseConv weight cin={cinPerG} != input cin={cin}"
          pure ConvMode.dense
        else if groups == cin && cout == cin && cin > 1 then
          if cinPerG != 1 then
            throw s!"{ctx}: depthwise phaseConv weight cinPerG={cinPerG} != 1"
          pure ConvMode.depthwise
        else
          throw s!"{ctx}: grouped phaseConv {kh}x{kw} (group={groups}, cin={cin}, cout={cout}) is not supported"
      let (padMode, ho, wo) ← resolveConvPadMode h w kh kw sh sw pads ctx
      let lbl := s!"phase_conv{kh}x{kw}_{hx}x{vy}"
      pure (padMode, mode, ({ n := 1, c := cout, h := ho * vy, w := wo * hx } : Shape4D), lbl)
    else
      throw s!"{ctx}: unsupported phaseConv kernel size {kh}x{kw} (supported: 1..16 x 1..8)"

  if outSh != outSh4 then
    throw s!"{ctx}: phaseConv output shape {outSh4.toArray.toList} != expected {outSh.toArray.toList}"
  if outSh.h > 65535 || outSh.w > 65535 then
    throw s!"{ctx}: phaseConv output spatial dims ({outSh.h}x{outSh.w}) exceed 65535"

  let slices ←
    if mode == .dense then
      let fullSh : ConvSpec :=
        if kh == 1 && kw == 1 && sh == 1 && sw == 1 then
          { kernelSize := 1, mode := .dense, h := h, w := w,
            cin := cin, cout := cout, stride := 1, pad := padMode,
            hx := hx, vy := vy, edgePad := edgePad }
        else if kh == 3 && kw == 3 && sh == sw then
          { kernelSize := 3, mode := .dense, h := h, w := w,
            cin := cin, cout := cout, stride := sh, pad := padMode,
            hx := hx, vy := vy, edgePad := edgePad }
        else
          { kernelSize := max kh kw, mode := .dense, h := h, w := w,
            cin := cin, cout := cout, stride := max sh sw, pad := padMode,
            kh? := some kh, kw? := some kw, sy? := some sh, sx? := some sw,
            hx := hx, vy := vy, edgePad := edgePad }
      choosePhaseConvSokSlices (← get).target fullSh act bBytes? ctx
    else
      pure #[cout]

  if slices.size <= 1 then
    let wgId ← allocWgId
    let aOut ← pushAneNode baseName
      (.neConv kh kw sh sw padMode mode cin cout (.fp16 wBytes) bBytes? act none wgId lbl hx vy edgePad)
      #[xAVid] outSh
    registerVal outVid aOut outTy
  else
    let taps := kh * kw
    let isGraphOut := (← get).graphOutputs.contains outVid
    let mut cOff : Nat := 0
    let mut sliceVids : Array ValueId := Array.mkEmpty slices.size
    let mut sliceShapes : Array Shape4D := Array.mkEmpty slices.size
    for si in [:slices.size] do
      let dc := slices[si]!
      let wSlice := wBytes.extract (2 * cOff * phases * cin * taps) (2 * (cOff + dc) * phases * cin * taps)
      let bSlice? := bBytes?.map fun b => b.extract (2 * cOff * phases) (2 * (cOff + dc) * phases)
      let slSh : Shape4D := { outSh with c := dc }
      let slWg ← allocWgId
      let sv ← pushAneNode (← freshName s!"{baseName}_s{si}")
        (.neConv kh kw sh sw padMode .dense cin dc (.fp16 wSlice) bSlice? act none slWg lbl hx vy edgePad)
        #[xAVid] slSh (logicalNm := baseName)
      sliceVids := sliceVids.push sv
      sliceShapes := sliceShapes.push slSh
      cOff := cOff + dc
    let joinDesc := dmaViewSpecFromConcat sliceShapes 1 outSh (aliasable := !isGraphOut)
    let aOut ← pushAneNode (← freshName s!"{baseName}_sok_join")
      (.dmaView joinDesc "concat") sliceVids outSh (logicalNm := baseName)
    registerVal outVid aOut outTy

private def emitMatmulCore (mmBase : String) (heads m k n : Nat) (trA trB : Bool)
    (scaleBits : UInt16) (effA effB : ValueId) : LayoutM ValueId := do
  let emitScratchTr (suffix label : String) (rows cols : Nat) (vid : ValueId) : LayoutM ValueId := do
    let (cp, sz) ← planMatmulScratchTranspose heads rows cols
    let trName ← freshName s!"{mmBase}_{suffix}"
    let trOutSh := matmulStackedShape heads cols rows
    let desc : DmaViewSpec := {
      inShape := matmulStackedShape heads rows cols, outShape := trOutSh
      transposeCW := cp.transposeCW, batchN := heads, minDramBytes := sz, explicitCopy? := some cp
    }
    pushAneNode trName (.dmaView desc label) #[vid] trOutSh (outPlace? := some .dram)
  let curA ← if trA then emitScratchTr "trA" "matmul_trA" k m effA else pure effA
  let curB ← if trB then emitScratchTr "trB" "matmul_trB" n k effB else pure effB
  let fullOut := matmulStackedShape heads m n
  let numSlices := ceilDiv m 16
  if numSlices == 1 then
    pushAneNode mmBase (.neMatmul heads m k n false false scaleBits 0 m) #[curA, curB] fullOut
  else
    let mut sliceVids : Array ValueId := Array.mkEmpty numSlices
    let mut sliceShapes : Array Shape4D := Array.mkEmpty numSlices
    for si in [:numSlices] do
      let m0 := si * 16; let mi := min 16 (m - m0)
      let slSh := matmulStackedShape heads mi n
      let sv ← pushAneNode s!"{mmBase}_s{si}"
        (.neMatmul heads mi k n false false scaleBits m0 m) #[curA, curB] slSh (logicalNm := mmBase)
      sliceVids := sliceVids.push sv; sliceShapes := sliceShapes.push slSh
    let concatDesc := { dmaViewSpecFromConcat sliceShapes 1 fullOut (aliasable := true) with batchN := heads }
    pushAneNode s!"{mmBase}_join" (.dmaView concatDesc "matmul_join") sliceVids fullOut (logicalNm := mmBase)

private def lowerMatmul (nd : IRNode CoreOp) (baseName ctx : String)
    (trA trB : Bool) (scaleBits : UInt16) : LayoutM Unit := do
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"{ctx}: matmul expects 2 inputs and 1 output"
  let aId := nd.inputs[0]!; let bId := nd.inputs[1]!
  let (outVid, outTy) := nd.outputs[0]!
  if (← lookupConst aId).isSome then
    throw s!"{ctx}: constant LHS with dynamic RHS in MatMul is not supported"
  let aAVid ← lookupVal aId ctx; let bAVid ← lookupVal bId ctx
  let aTy ← lookupLogTy aId ctx; let bTy ← lookupLogTy bId ctx
  if !f16IsFinite scaleBits || (scaleBits &&& 0x7fff) == 0 then
    throw s!"{ctx}: dynamic MatMul scale must be finite and non-zero in fp16"

  let validateHeadedDims (tag : String) (hA rA cA hB rB cB : Nat) : LayoutM (Nat × Nat × Nat × Nat) := do
    if hA != hB then throw s!"{ctx}: {tag} MatMul head count mismatch ({hA} != {hB})"
    let (m, ka) := if trA then (cA, rA) else (rA, cA)
    let (kb, n) := if trB then (cB, rB) else (rB, cB)
    if ka != kb then throw s!"{ctx}: {tag} MatMul inner dimension mismatch A.K={ka} != B.K={kb}"
    validateMatmulSpec { b := hA, m := m, k := ka, n := n, transposeA := trA, transposeB := trB, scaleBits := scaleBits }
    pure (hA, m, ka, n)

  let is4DMatchingOut : Bool :=
    aTy.shape.size == 4 && bTy.shape.size == 4 && outTy.shape.size == 4 &&
    aTy.shape[0]! == 1 && bTy.shape[0]! == 1 && aTy.shape[1]! == bTy.shape[1]! &&
    (let (m4, ka4) := if trA then (aTy.shape[3]!, aTy.shape[2]!) else (aTy.shape[2]!, aTy.shape[3]!)
     let (kb4, n4) := if trB then (bTy.shape[3]!, bTy.shape[2]!) else (bTy.shape[2]!, bTy.shape[3]!)
     ka4 == kb4 && outTy.shape == #[1, aTy.shape[1]!, m4, n4])

  if aTy.shape.size == 3 && bTy.shape.size == 3 then
    let (heads, m, ka, n) ← validateHeadedDims "3D"
      aTy.shape[0]! aTy.shape[1]! aTy.shape[2]! bTy.shape[0]! bTy.shape[1]! bTy.shape[2]!
    let aOut ← emitMatmulCore baseName heads m ka n trA trB scaleBits aAVid bAVid
    registerVal outVid aOut { shape := #[heads, m, n], dtype := outTy.dtype }
  else if aTy.shape.size == 4 && bTy.shape.size == 4 &&
          (aTy.shape[2]! > 1 || bTy.shape[2]! > 1 || is4DMatchingOut) then
    let aSh ← logicalToShape4D aTy.shape ctx; let bSh ← logicalToShape4D bTy.shape ctx
    let (heads, m, ka, n) ← validateHeadedDims "4D" aSh.c aSh.h aSh.w bSh.c bSh.h bSh.w
    let needPackA := aSh.h != 1; let needPackB := bSh.h != 1; let needUnpack := m != 1
    if (needPackA || needPackB || needUnpack) && !(← get).allowViewOps then
      throw s!"{ctx}: 4D MatMul [1,{heads},{aSh.h},{aSh.w}] x [1,{heads},{bSh.h},{bSh.w}] requires view reshape ops (--allow-view-ops=true)"
    let packInput (need : Bool) (inSh : Shape4D) (suffix : String) (inVid : ValueId) : LayoutM ValueId := do
      if !need then pure inVid
      else
        let vp ← planReshape inSh (matmulStackedShape heads inSh.h inSh.w)
        emitPlanView (← freshName s!"{baseName}_{suffix}") inSh vp "matmul_pack" inVid
    let effA ← packInput needPackA aSh "packA" aAVid
    let effB ← packInput needPackB bSh "packB" bAVid
    let aOut ←
      if needUnpack then
        let stackedOut := matmulStackedShape heads m n
        let vp ← planReshape stackedOut (matmul4DShape heads m n)
        let mmVid ← emitMatmulCore (← freshName s!"{baseName}_mm") heads m ka n trA trB scaleBits effA effB
        emitPlanView baseName stackedOut vp "reshape" mmVid
      else
        emitMatmulCore baseName heads m ka n trA trB scaleBits effA effB
    registerVal outVid aOut { shape := #[1, heads, m, n], dtype := outTy.dtype }
  else
    let aSh ← logicalToShape4D aTy.shape ctx; let bSh ← logicalToShape4D bTy.shape ctx
    if aTy.shape.size != 4 || bTy.shape.size != 4 || aSh.h != 1 || bSh.h != 1 then
      throw s!"{ctx}: dynamic MatMul requires matching 4D [1,H,M,K], 3D [H,M,K], or head-stacked [1,H*M,1,K] inputs (got {aTy.shape.toList} and {bTy.shape.toList})"
    let ca := aSh.c; let wa := aSh.w; let cb := bSh.c; let wb := bSh.w
    let (heads, m, k, n) ←
      if !trA && !trB then
        if wa == 0 || cb % wa != 0 then throw s!"{ctx}: head-stacked MatMul B.C={cb} not divisible by A.W={wa}"
        let h := cb / wa
        if h == 0 || ca % h != 0 then throw s!"{ctx}: head-stacked MatMul A.C={ca} not divisible by inferred heads={h}"
        pure (h, ca / h, wa, wb)
      else if trA && !trB then
        if ca != cb then throw s!"{ctx}: head-stacked MatMul (transposeA) requires A.C={ca} == B.C={cb}"
        pure (1, wa, ca, wb)
      else if !trA && trB then
        if wa != wb then throw s!"{ctx}: head-stacked MatMul (transposeB) requires A.W={wa} == B.W={wb}"
        pure (1, ca, wa, cb)
      else
        if ca != wb then throw s!"{ctx}: head-stacked MatMul (transposeA+B) requires A.C={ca} == B.W={wb} (heads=1)"
        pure (1, wa, ca, cb)
    validateMatmulSpec { b := heads, m := m, k := k, n := n, transposeA := trA, transposeB := trB, scaleBits := scaleBits }
    let outVane := matmulStackedShape heads m n
    let aOut ← emitMatmulCore baseName heads m k n trA trB scaleBits aAVid bAVid
    registerVal outVid aOut { shape := #[1, outVane.c, 1, outVane.w], dtype := outTy.dtype }

private def lowerElemUnary (nd : IRNode CoreOp) (baseName ctx : String) (uop : ElemUnaryOp) :
    LayoutM Unit := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"{ctx}: elemUnary expects 1 input and 1 output"
  let xAVid ← lookupVal nd.inputs[0]! ctx
  let (outVid, outTy) := nd.outputs[0]!
  let outSh ← logicalToShape4D outTy.shape ctx
  let emitPe (peOp : PeOp) : LayoutM ValueId := emitPeUnary baseName peOp xAVid outSh
  let v ← match uop with
    | .log =>
      let v0 ← emitNeAct (← freshName s!"{baseName}_log2") (.lut .log2) xAVid outSh
      emitPeUnary baseName (.scalarMul (floatToF16CanonicalZero ln2Const)) v0 outSh
    | .softplus =>
      let expNm ← freshName s!"{baseName}_exp"
      let addNm ← freshName s!"{baseName}_add1"
      let log2Nm ← freshName s!"{baseName}_log2"
      let v0 ← emitNeAct expNm (.lut .exp) xAVid outSh
      let v1 ← emitPeUnary addNm (.scalarAdd f16PosOne) v0 outSh
      let v2 ← emitNeAct log2Nm (.lut .log2) v1 outSh
      emitPeUnary baseName (.scalarMul (floatToF16CanonicalZero ln2Const)) v2 outSh
    | .abs => emitPe .abs
    | .neg => emitPe (.scalarMul f16NegOne)
    | .square => emitPe .square
    | .scalarAdd b => emitPe (.scalarAdd b)
    | .scalarSub b => emitPe (.scalarSub b)
    | .scalarRSub b => emitPe (.scalarRSub b)
    | .scalarMul b => emitPe (.scalarMul b)
    | .scalarDiv b => emitPe (← PeOp.scalarDiv b)
    | .linearAct a b => emitPe (.linearActivation a b)
  registerVal outVid v outTy

private def emitBinaryPeOrDiv (bop : ElemBinaryOp) (baseName : String)
    (lhsAVid rhsAVid : ValueId) (rhsSh4 outSh4 : Shape4D) : LayoutM ValueId := do
  if bop == .div then
    let v0 ← emitNeAct (← freshName s!"{baseName}_inv") (.lut .inverse) rhsAVid rhsSh4
    pushAneNode baseName (.pe (.binary .mul false)) #[lhsAVid, v0] outSh4
  else
    let peBin : PeBinOp := match bop with
      | .add => .add | .sub => .sub | .mul => .mul | .max => .max | _ => .min
    pushAneNode baseName (.pe (.binary peBin false)) #[lhsAVid, rhsAVid] outSh4

private def lowerElemBinaryConst (bop : ElemBinaryOp) (baseName ctx : String)
    (outVid : ValueId) (outTy : TensorType) (cVid : ValueId) (cTy : TensorType)
    (cPay : ConstPayload) (tensorVid : ValueId) (constOnLeft : Bool) : LayoutM Unit := do
  let some _ := cPay.toFloat64? | throw s!"{ctx}: constant operand must be float"
  let (xAVid, xTy, xSh4) ← lookupValWithShape tensorVid ctx
  let (outLog, outSh4) ←
    if cTy.numElems == 1 then
      pure (outTy.shape, ← logicalToShape4D outTy.shape ctx)
    else
      let aTyShape := if constOnLeft then cTy.shape else xTy.shape
      let bTyShape := if constOnLeft then xTy.shape else cTy.shape
      let outL ← match broadcastShapes aTyShape bTyShape with
        | .ok s => pure s
        | .error e => throw s!"{ctx}: {e}"
      pure (outL, ← logicalToShape4D outL ctx)
  -- 1. Scalar constant OR uniform constant (all elements equal, same physical layout) for {add, sub, mul, div}
  let cBytes ← cPay.toFp16Bytes s!"{baseName}_const"
  let cWords := Vane.Spec.f16BytesToWords cBytes
  let unifBits? : Option UInt16 :=
    if (cTy.numElems == 1 && cWords.size == 1) || outSh4 == xSh4 then Vane.Spec.uniformFiniteF16? cWords
    else none
  let emitScalarConst (emitOp : LayoutM ValueId) : LayoutM Unit := do
    if outSh4 != xSh4 then
      throw s!"{ctx}: scalar-constant {bop.name} changes physical layout ({xSh4.toArray.toList} -> {outSh4.toArray.toList}; rank-increasing broadcast is not supported)"
    registerVal outVid (← emitOp) outTy
  match unifBits?, bop with
  | some scBits, .add =>
    emitScalarConst (emitPeUnary baseName (.scalarAdd scBits) xAVid outSh4)
  | some scBits, .mul =>
    emitScalarConst (emitPeUnary baseName (.scalarMul scBits) xAVid outSh4)
  | some scBits, .sub =>
    emitScalarConst (emitPeUnary baseName (if constOnLeft then .scalarRSub scBits else .scalarSub scBits) xAVid outSh4)
  | some scBits, .div =>
    emitScalarConst do
      if !constOnLeft then
        let some invAct := Vane.Spec.extractNeActOp? (.lut .inverse)
          | throw s!"{ctx}: internal error extracting inverse LUT"
        let invBits := invAct.eval scBits
        if (scBits &&& 0x7fff) == 0 || !f16IsFinite invBits then
          throw s!"{ctx}: scalar-constant div requires non-zero divisor with finite hardware inverse LUT result"
        emitPeUnary baseName (.scalarMul invBits) xAVid outSh4
      else
        let v0 ← emitNeAct (← freshName s!"{baseName}_inv") (.lut .inverse) xAVid outSh4
        emitPeUnary baseName (.scalarMul scBits) v0 outSh4
  | _, _ =>
    -- 2. Non-scalar constant operand: right-align to `outLog.size`, convert to 4D `cSh4`
    let cAligned :=
      if cTy.shape.size < outLog.size then Array.replicate (outLog.size - cTy.shape.size) 1 ++ cTy.shape
      else cTy.shape
    let cSh4 ← logicalToShape4D cAligned ctx
    -- General bundled static constant input binding (pos_embed, LayerNorm γ/β, RoPE cos/sin, causal mask, ...)
    let _ ← if constOnLeft then resolveBroadcast cAligned xTy.shape ctx else resolveBroadcast xTy.shape cAligned ctx
    if !constOnLeft && bop == .div && !cWords.all (fun w => Vane.Spec.Machine.neNorm w == w) then
      throw s!"{ctx}: constant divisor for div must be neNorm-invariant (no -0.0 or NaN)"
    let cAVid ← bindStaticConst4D cVid cSh4 cWords s!"{baseName}_const"
    let (lhsAVid, rhsAVid, rhsSh4) := if constOnLeft then (cAVid, xAVid, xSh4) else (xAVid, cAVid, cSh4)
    let v ← emitBinaryPeOrDiv bop baseName lhsAVid rhsAVid rhsSh4 outSh4
    registerVal outVid v { shape := outLog, dtype := outTy.dtype }

private def lowerElemBinary (nd : IRNode CoreOp) (baseName ctx : String) (bop : ElemBinaryOp) :
    LayoutM Unit := do
  if nd.inputs.size != 2 || nd.outputs.size != 1 then
    throw s!"{ctx}: elemBinary expects 2 inputs and 1 output"
  let aId := nd.inputs[0]!; let bId := nd.inputs[1]!
  let (outVid, outTy) := nd.outputs[0]!
  match ← lookupConst aId, ← lookupConst bId with
  | some _, some _ =>
    throw s!"{ctx}: both inputs are constants; constant folding for non-scalar binary ops is not supported"
  | some (cTy, cPay), none =>
    lowerElemBinaryConst bop baseName ctx outVid outTy aId cTy cPay bId true
  | none, some (cTy, cPay) =>
    lowerElemBinaryConst bop baseName ctx outVid outTy bId cTy cPay aId false
  | none, none =>
    let aAVid ← lookupVal aId ctx; let bAVid ← lookupVal bId ctx
    let aTy ← lookupLogTy aId ctx; let bTy ← lookupLogTy bId ctx
    let (outLog, outSh4) ← resolveBroadcast aTy.shape bTy.shape ctx
    let bSh4 ← logicalToShape4D bTy.shape ctx
    let v ← emitBinaryPeOrDiv bop baseName aAVid bAVid bSh4 outSh4
    registerVal outVid v { shape := outLog, dtype := outTy.dtype }

private def lowerPool (nd : IRNode CoreOp) (baseName ctx : String)
    (kind : PoolKind) (kh kw sh sw : Nat) (pad : PoolPad) (excl : Bool) : LayoutM Unit := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"{ctx}: pool expects 1 input and 1 output"
  let xId := nd.inputs[0]!
  let xAVid ← lookupVal xId ctx
  let xTy ← lookupLogTy xId ctx
  if xTy.shape.size != 4 then
    throw s!"{ctx}: pool requires 4D [1,C,H,W] input, got rank {xTy.shape.size}"
  let xSh ← logicalToShape4D xTy.shape ctx
  let pspec : PoolSpec := {
    target := (← get).target, op := kind, dims := shape4DToDims xSh,
    kh := kh, kw := kw, sh := sh, sw := sw, pad := pad, excludePad := excl
  }
  let (backend, gh, gw) ← resolvePoolBackend pspec
  let outSh : Shape4D := { n := 1, c := xSh.c, h := gh.out, w := gw.out }
  let (outVid, outTy) := nd.outputs[0]!
  let aneOp : AneOp := match backend with
    | .pePool => .pe (.pool kind kh kw sh sw pad excl)
    | .nePool => .neAct (.nePool kind kh kw sh sw pad excl)
    | .peReduceGlobal =>
      .pe (.reduce (match kind with | .max => .max | .avg => .mean) { reduceH := true, reduceW := true } 0)
  registerVal outVid (← pushAneNode baseName aneOp #[xAVid] outSh) outTy

private def lowerReduce (nd : IRNode CoreOp) (baseName ctx : String)
    (op : ReduceOp) (axes : Array Nat) (keepDims : Bool) (eps : UInt16) : LayoutM Unit := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"{ctx}: reduce expects 1 input and 1 output"
  if !keepDims then
    throw s!"{ctx}: keepdims=0 is not supported (Vane reduce preserves 4D rank with keepdims=1)"
  let (xAVid, xTy, xSh) ← lookupValWithShape nd.inputs[0]! ctx
  let rank := xTy.shape.size
  let mut rc := false; let mut rh := false; let mut rw := false
  for ax in axes do
    if rank == 3 then
      if ax == 2 then rw := true else throw s!"{ctx}: 3D reduce axis {ax} not supported (expected axis -1 or 2)"
    else if rank == 2 then
      if ax == 1 then rc := true else throw s!"{ctx}: 2D reduce axis {ax} not supported (expected axis -1 or 1)"
    else
      if ax == 1 then rc := true else if ax == 2 then rh := true else if ax == 3 then rw := true
      else throw s!"{ctx}: reduce axis {ax} not supported (expected subset of \{1,2,3})"
  let rAxes : ReduceAxes := { reduceC := rc, reduceH := rh, reduceW := rw }
  if rAxes.isEmpty then throw s!"{ctx}: reduce resolved to empty axes"
  let (outVid, outTy) := nd.outputs[0]!
  let target := (← get).target
  let rspec : ReduceSpec := { target := target, op := op, dims := shape4DToDims xSh, axes := rAxes, eps := eps }
  -- C-axis composite reductions when `W > 1` (`neChannelReduce` natively supports max/min/sum/mean;
  -- decompose `rsqrtMeanSquare`/`rsqrtSumSquare`/`sumSquare`/`l2`/`invSum` cleanly into verified ops!)
  let vOut ←
    if rAxes.reduceC && !rAxes.reduceH && !rAxes.reduceW && xSh.w > 1 && !op.isNeChannelSupported then
      let outSh : Shape4D := { n := 1, c := 1, h := xSh.h, w := xSh.w }
      match op with
      | .rsqrtMeanSquare | .rsqrtSumSquare =>
        if !f16IsFinite eps || ((eps &&& 0x8000) != 0 && (eps &&& 0x7fff) != 0) then
          throw s!"{ctx}: reduce {op.name} eps must be finite and >= 0"
        let sqNm ← freshName s!"{baseName}_sq"
        let rdNm ← freshName s!"{baseName}_red"
        let epNm ← freshName s!"{baseName}_eps"
        let vSq ← emitPeUnary sqNm .square xAVid xSh
        let vRd ← pushAneNode rdNm (.neAct (.channelReduce (if op == .rsqrtMeanSquare then .mean else .sum))) #[vSq] outSh
        let vPre ← if (eps &&& 0x7fff) == 0 then pure vRd else emitPeUnary epNm (.scalarAdd eps) vRd outSh
        emitNeAct baseName (.lut (.rsqrt 0.0)) vPre outSh
      | .sumSquare =>
        let vSq ← emitPeUnary (← freshName s!"{baseName}_sq") .square xAVid xSh
        pushAneNode baseName (.neAct (.channelReduce .sum)) #[vSq] outSh
      | .l2 =>
        let sqNm ← freshName s!"{baseName}_sq"; let rdNm ← freshName s!"{baseName}_sum"
        let vSq ← emitPeUnary sqNm .square xAVid xSh
        let vRd ← pushAneNode rdNm (.neAct (.channelReduce .sum)) #[vSq] outSh
        emitNeAct baseName (.lut .sqrt) vRd outSh
      | .invSum =>
        let vRd ← pushAneNode (← freshName s!"{baseName}_sum") (.neAct (.channelReduce .sum)) #[xAVid] outSh
        emitNeAct baseName (.lut .inverse) vRd outSh
      | _ =>
        let _ ← resolveReduceBackend rspec
        throw s!"{ctx}: unsupported channel reduce op {op.name}"
    else
      let (backend, od) ← resolveReduceBackend rspec
      let outSh : Shape4D := { n := 1, c := od.c, h := od.h, w := od.w }
      let aneOp : AneOp := match backend with
        | .peReduce => .pe (.reduce op rAxes eps)
        | .neChannelReduce => .neAct (.channelReduce op)
      pushAneNode baseName aneOp #[xAVid] outSh
  registerVal outVid vOut outTy

private def lowerReshape (nd : IRNode CoreOp) (baseName ctx : String) (targetShape : Array Nat) :
    LayoutM Unit := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"{ctx}: reshape expects 1 input and 1 output"
  let (xAVid, _, inSh4) ← lookupValWithShape nd.inputs[0]! ctx
  let outSh4 ← logicalToShape4D targetShape ctx
  let (outVid, outTy) := nd.outputs[0]!
  if outSh4 == inSh4 then
    registerVal outVid xAVid outTy -- Zero-copy physical no-op
  else
    if !(← get).allowViewOps then
      throw s!"{ctx}: non-no-op view op Reshape ({inSh4.toArray.toList} -> {outSh4.toArray.toList}) requires --allow-view-ops=true"
    registerVal outVid (← emitPlanView baseName inSh4 (← planReshape inSh4 outSh4) "reshape" xAVid) outTy

private def lowerTranspose (nd : IRNode CoreOp) (baseName ctx : String) (perm : Array Nat) :
    LayoutM Unit := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"{ctx}: transpose expects 1 input and 1 output"
  let (xAVid, xTy, inSh4) ← lookupValWithShape nd.inputs[0]! ctx
  let (outVid, outTy) := nd.outputs[0]!
  if isIdentityPerm perm then
    registerVal outVid xAVid outTy
  else if xTy.shape.size == 3 then
    if perm != #[0, 2, 1] then
      throw s!"{ctx}: unsupported 3D Transpose perm {perm.toList} (supported: [0,1,2] or [0,2,1])"
    if !(← get).allowViewOps then
      throw s!"{ctx}: non-no-op view op Transpose (perm={perm.toList}) requires --allow-view-ops=true"
    let h0 := xTy.shape[0]!; let r0 := xTy.shape[1]!; let c0 := xTy.shape[2]!
    let v ←
      if h0 == 1 then
        emitPlanView baseName inSh4 (← planTranspose inSh4 #[0, 3, 2, 1]) "transpose" xAVid
      else
        let sh4In := matmul4DShape h0 r0 c0; let sh4Out := matmul4DShape h0 c0 r0
        let vp1 ← planReshape inSh4 sh4In
        let vp2 ← planTranspose sh4In #[0, 1, 3, 2]
        let vp3 ← planReshape sh4Out (matmulStackedShape h0 c0 r0)
        let uNm ← freshName s!"{baseName}_unpack"
        let tNm ← freshName s!"{baseName}_tr"
        let v1 ← emitPlanView uNm inSh4 vp1 "reshape" xAVid
        let v2 ← emitPlanView tNm sh4In vp2 "transpose" v1
        emitPlanView baseName sh4Out vp3 "reshape" v2
    registerVal outVid v outTy
  else
    if perm.size != 4 then throw s!"{ctx}: perm must have length 4, got {perm.toList}"
    if !(← get).allowViewOps then
      throw s!"{ctx}: non-no-op view op Transpose (perm={perm.toList}) requires --allow-view-ops=true"
    let v ← match planTranspose inSh4 perm with
      | .ok vp =>
        if vp.outShape.n != 1 then
          throw s!"{ctx}: Transpose output batch dimension must be 1, got {vp.outShape.n}"
        emitPlanView baseName inSh4 vp "transpose" xAVid
      | .error _ =>
        -- Oversized T-mode transpose (`C > W`): emit into BAR 3 DRAM scratch; if this value
        -- becomes a graph output, the post-pass below appends `neAct .copy` (matching
        -- `CoreFp16Sem.resolveCoreOutputs`).
        let (vp, reqScratch) ← planTransposeScratch inSh4 perm
        let desc := { dmaViewSpecFromPlan inSh4 vp with minDramBytes := reqScratch }
        pushAneNode baseName (.dmaView desc "transpose") #[xAVid] vp.outShape (outPlace? := some .dram)
    registerVal outVid v outTy

private def lowerSlice (nd : IRNode CoreOp) (baseName ctx : String)
    (beg en st : Array Nat) : LayoutM Unit := do
  if nd.inputs.size != 1 || nd.outputs.size != 1 then
    throw s!"{ctx}: slice expects 1 input and 1 output"
  let (xAVid, xTy, inSh4) ← lookupValWithShape nd.inputs[0]! ctx
  let rank := xTy.shape.size
  let (outVid, outTy) := nd.outputs[0]!
  if beg.size != rank || en.size != rank || st.size != rank then
    throw s!"{ctx}: slice params length mismatch (beg={beg.size}, end={en.size}, step={st.size}) != input rank {rank}"
  if beg == Array.replicate rank 0 && en == xTy.shape && st == Array.replicate rank 1 then
    registerVal outVid xAVid outTy
  else
    if !(← get).allowViewOps then
      throw s!"{ctx}: non-no-op view op Slice requires --allow-view-ops=true"
    let (beg4, en4, st4) ←
      if rank == 4 then pure (beg, en, st)
      else if rank == 3 then
        let h0 := xTy.shape[0]!; let m0 := xTy.shape[1]!; let k0 := xTy.shape[2]!
        if beg[0]! == 0 && en[0]! == h0 && st[0]! == 1 &&
           beg[1]! == 0 && en[1]! == m0 && st[1]! == 1 then
          pure (#[0, 0, 0, beg[2]!], #[1, inSh4.c, 1, en[2]!], #[1, 1, 1, st[2]!])
        else if beg[1]! == 0 && en[1]! == m0 && st[1]! == 1 &&
                beg[2]! == 0 && en[2]! == k0 && st[2]! == 1 && st[0]! == 1 then
          pure (#[0, beg[0]! * m0, 0, 0], #[1, en[0]! * m0, 1, k0], #[1, 1, 1, 1])
        else if h0 == 1 && beg[0]! == 0 && en[0]! == 1 && st[0]! == 1 &&
                st[1]! == 1 && beg[2]! == 0 && en[2]! == k0 && st[2]! == 1 then
          pure (#[0, beg[1]!, 0, 0], #[1, en[1]!, 1, k0], #[1, 1, 1, 1])
        else
          throw s!"{ctx}: 3D Slice only supports slicing along axis 0, axis 1 (when H=1), or last axis 2/-1 on 3D [H,M,K]"
      else if rank == 2 then
        pure (#[beg[0]!, beg[1]!, 0, 0], #[en[0]!, en[1]!, 1, 1], #[st[0]!, st[1]!, 1, 1])
      else
        throw s!"{ctx}: Slice unsupported rank {rank}"
    if beg4[3]! % 32 != 0 then
      throw s!"{ctx}: Slice along W: start offset {beg4[3]!} is not a multiple of 32 (64-byte DMA alignment)"
    let vp ← planSlice inSh4 beg4 en4 st4
    if vp.outShape.n != 1 then
      throw s!"{ctx}: Slice output batch dimension must be 1, got {vp.outShape.n}"
    -- Contiguous C-axis slice (only axis 1 sliced, step=1) is eligible for zero-copy subview aliasing!
    let isContigCSlice :=
      st4 == #[1, 1, 1, 1] && beg4[0]! == 0 && en4[0]! == inSh4.n &&
      beg4[2]! == 0 && en4[2]! == inSh4.h && beg4[3]! == 0 && en4[3]! == inSh4.w
    registerVal outVid (← emitPlanView baseName inSh4 vp "slice" xAVid (aliasable := isContigCSlice)) outTy

private def lowerConcat (nd : IRNode CoreOp) (baseName ctx : String) (axis : Nat) : LayoutM Unit := do
  if nd.inputs.size < 2 || nd.outputs.size != 1 then
    throw s!"{ctx}: concat expects >= 2 inputs and 1 output"
  let mut inAVids : Array ValueId := Array.mkEmpty nd.inputs.size
  let mut inTys : Array TensorType := Array.mkEmpty nd.inputs.size
  let mut inSh4s : Array Shape4D := Array.mkEmpty nd.inputs.size
  for inpVid in nd.inputs do
    match ← lookupConst inpVid with
    | some (cTy, cPay) =>
      let cBytes ← cPay.toFp16Bytes s!"{baseName}_const"
      let cWords := Vane.Spec.f16BytesToWords cBytes
      let sh4 ← logicalToShape4D cTy.shape ctx
      if !cWords.all (fun w => Vane.Spec.Machine.neNorm w == w) then
        throw s!"{ctx}: constant operand %{inpVid} in Concat must be neNorm-invariant (no -0.0 or NaN)"
      let av ← bindStaticConst4D inpVid sh4 cWords s!"{baseName}_const"
      inAVids := inAVids.push av; inTys := inTys.push cTy; inSh4s := inSh4s.push sh4
    | none =>
      let (av, ty, sh4) ← lookupValWithShape inpVid ctx
      inAVids := inAVids.push av; inTys := inTys.push ty; inSh4s := inSh4s.push sh4
  let rank := inTys[0]!.shape.size
  for i in [1:inTys.size] do
    if inTys[i]!.shape.size != rank then
      throw s!"{ctx}: Concat input[{i}] rank {inTys[i]!.shape.size} != input[0] rank {rank}"
  let vaneAxis : Nat ←
    if rank == 3 then
      if axis == 2 then
        let h0 := inTys[0]!.shape[0]!; let m0 := inTys[0]!.shape[1]!
        for i in [1:inTys.size] do
          if inTys[i]!.shape[0]! != h0 || inTys[i]!.shape[1]! != m0 then
            throw s!"{ctx}: 3D Concat input[{i}] shape {inTys[i]!.shape.toList} has mismatched (H,M) != ({h0},{m0})"
        pure 3
      else if axis == 1 then
        let h0 := inTys[0]!.shape[0]!; let k0 := inTys[0]!.shape[2]!
        if h0 != 1 then
          throw s!"{ctx}: 3D Concat axis 1 not supported when H={h0} != 1 (only H=1 [1,M,K] supports axis 1)"
        for i in [1:inTys.size] do
          if inTys[i]!.shape[0]! != 1 || inTys[i]!.shape[2]! != k0 then
            throw s!"{ctx}: 3D Concat axis 1 input[{i}] shape {inTys[i]!.shape.toList} has mismatched (H,K) != (1,{k0})"
        pure 1
      else
        throw s!"{ctx}: 3D Concat axis {axis} not supported (only axis 1 when H=1 or last axis 2/-1 is supported on 3D [H,M,K])"
    else if rank == 2 then
      if axis != 1 then throw s!"{ctx}: 2D Concat axis {axis} not supported (expected axis 1 or -1)"
      pure 1
    else if rank == 4 then
      if axis < 1 || axis > 3 then throw s!"{ctx}: Concat axis {axis} must be in \{1,2,3}"
      pure axis
    else
      throw s!"{ctx}: Concat requires 4D, 3D, or 2D inputs, got rank {rank}"
  let vp ← planConcat inSh4s vaneAxis
  if !(← get).allowViewOps then
    throw s!"{ctx}: non-no-op view op Concat (axis={vaneAxis}) requires --allow-view-ops=true"
  let (outVid, outTy) := nd.outputs[0]!
  let desc := dmaViewSpecFromConcat inSh4s vaneAxis vp.outShape (aliasable := vaneAxis == 1)
  registerVal outVid (← pushAneNode baseName (.dmaView desc "concat") inAVids vp.outShape) outTy

private def pruneDeadAneNodes (rawGraph : SSAGraph AneOp) (nodeMeta : Array AneNodeMeta)
    (nextId : ValueId) : Array (IRNode AneOp) × Array AneNodeMeta := Id.run do
  let mut live : Array Bool := Array.replicate (nextId + 1) false
  for ov in rawGraph.outputs do
    if ov < live.size then live := live.set! ov true
  for step in [:rawGraph.nodes.size] do
    let nd := rawGraph.nodes[rawGraph.nodes.size - 1 - step]!
    if nd.outputs.any (fun (v, _) => v < live.size && live[v]!) then
      for iv in nd.inputs do
        if iv < live.size then live := live.set! iv true
  let mut prunedNodes : Array (IRNode AneOp) := #[]
  let mut prunedMeta : Array AneNodeMeta := #[]
  for idx in [:rawGraph.nodes.size] do
    let nd := rawGraph.nodes[idx]!
    if nd.outputs.any (fun (v, _) => v < live.size && live[v]!) then
      prunedNodes := prunedNodes.push nd
      prunedMeta := prunedMeta.push (nodeMeta.getD idx {})
  (prunedNodes, prunedMeta)

-- ============================================================================
-- L1b (`SSAGraph CoreOp`) → L2 (`AneProgram` / `SSAGraph AneOp`)
-- ============================================================================

/-- Unvalidated core implementation of L1b (`CoreOp`) → L2 (`AneProgram`) layout selection.
    - Absorbs `CoreOp.const` and `CoreOp.dequantize(const (.quant spec))` into `AneOp.neConv`.
    - Canonicalizes `Linear` → `neConv 1x1`, batched 3D/4D/head-stacked `MatMul` → `neMatmul`.
    - Inserts `dmaView` ONLY when a layout/transpose cannot be satisfied zero-copy.
    - Preserves ALL graph inputs (up to `maxStageInputs = 16`; `MemoryPlan` packs `> avail`
      runtime inputs into 1 physical surface alongside optional bundled static constants) and
      MULTIPLE graph outputs (packed into 1 ABI v3 output surface).
    Wrapped by `lowerCoreToAne`, which runs `finalizeLowerCoreToAne` (Option A validator). -/
def lowerCoreToAneRaw (g : SSAGraph CoreOp) (opts : LayoutSelectOptions := {}) :
    Except String AneProgram := do
  validateGraph g
  if g.inputs.isEmpty then throw "LayoutSelect: graph has no runtime inputs"
  if g.outputs.isEmpty then throw "LayoutSelect: graph has no outputs"

  let initState : LayoutState := {
    target := g.target, allowViewOps := opts.allowViewOps, graphOutputs := g.outputs
    aneInputs := Array.mkEmpty g.inputs.size
  }

  let (prog, _) ← (do
    for (vid, name, ty) in g.inputs do
      let sh4 ← logicalToShape4D ty.shape s!"input '{name}'"
      let gid ← freshName name
      let aVid ← allocVid
      modify fun st => { st with
        aneInputs := st.aneInputs.push (aVid, gid, shape4DToTensorType sh4)
        valMap := st.valMap.push (vid, aVid)
        logTyMap := st.logTyMap.push (vid, ty)
        sh4Map := st.sh4Map.push (aVid, sh4) }

    for idx in [:g.nodes.size] do
      let nd := g.nodes[idx]!
      let ctx := if nd.name.isEmpty then s!"node[{idx}]" else s!"node '{nd.name}'"
      let baseName ← freshName (if nd.name.isEmpty then s!"n{idx}" else nd.name)

      match nd.op with
      | .const payload =>
        if nd.outputs.size != 1 then throw s!"{ctx}: const must have 1 output"
        let (vid, ty) := nd.outputs[0]!
        modify fun st => { st with
          constMap := st.constMap.push (vid, ty, payload), logTyMap := st.logTyMap.push (vid, ty) }
      | .dequantize fmt =>
        if nd.inputs.size != 1 || nd.outputs.size != 1 then
          throw s!"{ctx}: dequantize must have 1 input and 1 output"
        let (vid, ty) := nd.outputs[0]!
        modify fun st => { st with
          deqMap := st.deqMap.push (vid, fmt, nd.inputs[0]!), logTyMap := st.logTyMap.push (vid, ty) }
      | .conv kh kw sh sw pads groups hasBias act =>
        lowerConv nd baseName ctx kh kw sh sw pads groups hasBias act
      | .phaseConv kh kw sh sw pads groups hx vy edgePad hasBias act =>
        lowerPhaseConv nd baseName ctx kh kw sh sw pads groups hx vy edgePad hasBias act
      | .matmul trA trB scaleBits =>
        lowerMatmul nd baseName ctx trA trB scaleBits
      | .elemUnary uop => lowerElemUnary nd baseName ctx uop
      | .elemBinary bop => lowerElemBinary nd baseName ctx bop
      | .lut act =>
        if nd.inputs.size != 1 || nd.outputs.size != 1 then throw s!"{ctx}: lut expects 1 input and 1 output"
        let xAVid ← lookupVal nd.inputs[0]! ctx
        let (outVid, outTy) := nd.outputs[0]!
        let outSh ← logicalToShape4D outTy.shape ctx
        registerVal outVid (← emitNeAct baseName act xAVid outSh) outTy
      | .pool kind kh kw sh sw pad excl => lowerPool nd baseName ctx kind kh kw sh sw pad excl
      | .reduce op axes keepDims eps => lowerReduce nd baseName ctx op axes keepDims eps
      | .reshape targetShape => lowerReshape nd baseName ctx targetShape
      | .transpose perm => lowerTranspose nd baseName ctx perm
      | .slice beg en st => lowerSlice nd baseName ctx beg en st
      | .concat axis => lowerConcat nd baseName ctx axis

    -- Resolve ALL graph outputs (multi-output!)
    let inputAVids := (← get).aneInputs.map (·.1)
    let mut aneOutputs : Array ValueId := Array.mkEmpty g.outputs.size
    let mut outNames : Array String := Array.mkEmpty g.outputs.size
    let mut outLogShapes : Array (Array Nat) := Array.mkEmpty g.outputs.size

    for oi in [:g.outputs.size] do
      let outVid := g.outputs[oi]!
      let (aVid0, outTy, outSh) ← lookupValWithShape outVid s!"graph output[{oi}]"
      let outNm := opts.outputNames.getD oi (if g.outputs.size == 1 then "y" else s!"y{oi}")
      -- For single-output graphs where the output aliases a graph input, OR whenever an output is
      -- produced by a dmaView whose required DRAM scratch exceeds `outSh.span` (e.g. an oversized
      -- `planTransposeScratch` reached through a physical no-op Reshape/Transpose/Slice), insert an
      -- explicit `neAct .copy` so `MemoryPlan` keeps the oversized producer in BAR 3 scratch and
      -- writes the exact `outSh.span` bytes to the output surface!
      let producerHasOversizedScratch := (← get).aneNodes.any fun nd =>
        nd.outputs.any (fun (v, _) => v == aVid0) &&
        match nd.op with
        | .dmaView desc _ => desc.minDramBytes > outSh.span
        | _ => false
      let needsCopy := (g.outputs.size == 1 && inputAVids.contains aVid0) || producerHasOversizedScratch
      let finalVid ←
        if needsCopy then pushAneNode (← freshName s!"{outNm}_out") (.neAct (.act .copy)) #[aVid0] outSh
        else pure aVid0
      aneOutputs := aneOutputs.push finalVid
      outNames := outNames.push outNm
      outLogShapes := outLogShapes.push outTy.shape

    -- Prune any dead AneOp nodes (e.g. from unused splits/branches) via generic DCE on `SSAGraph AneOp`
    let st ← get
    let rawGraph : SSAGraph AneOp := {
      target := g.target, inputs := st.aneInputs ++ st.staticInputDecls,
      nodes := st.aneNodes, outputs := aneOutputs
    }
    let (prunedNodes, prunedMeta) := pruneDeadAneNodes rawGraph st.nodeMeta st.nextId
    let mut usedIds : Array ValueId := aneOutputs
    for nd in prunedNodes do
      for iv in nd.inputs do
        if !usedIds.contains iv then usedIds := usedIds.push iv
    let liveStaticDecls := st.staticInputDecls.filter fun (v, _, _) => usedIds.contains v
    let liveStaticConsts := st.staticConsts.filter fun (v, _) => usedIds.contains v
    pure ({
      graph := {
        target := g.target
        inputs := st.aneInputs ++ liveStaticDecls
        nodes := prunedNodes
        outputs := aneOutputs
      }
      outputNames := outNames
      defaultPlacement := opts.placement
      nodeMeta := prunedMeta
      donations := opts.donations
      weightCount := st.weightCount
      weightBytes := st.weightBytes
      outputLogicalShapes := outLogShapes
      staticConsts := liveStaticConsts
    } : AneProgram) : LayoutM AneProgram).run initState
  pure prog

/-- Finalize `lowerCoreToAne` by running the fail-closed CoreIR → AneProgram translation validator. -/
@[expose] def finalizeLowerCoreToAne (g : SSAGraph CoreOp) (prog : AneProgram) :
    Except String AneProgram := do
  Vane.Backend.ValidateCoreToAne.validateCoreToAne g prog
  pure prog

/-- Lower a validated rank-N `SSAGraph CoreOp` into a 4D `[1, C, H, W]` value-semantic
    `AneProgram` (`SSAGraph AneOp`), unconditionally validated by
    `Vane.Backend.ValidateCoreToAne.validateCoreToAne`. -/
@[expose] def lowerCoreToAne (g : SSAGraph CoreOp) (opts : LayoutSelectOptions := {}) :
    Except String AneProgram := do
  let prog ← lowerCoreToAneRaw g opts
  finalizeLowerCoreToAne g prog

end Vane.Backend.LayoutSelect
