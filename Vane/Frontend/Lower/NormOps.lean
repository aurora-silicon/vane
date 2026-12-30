module

public import Vane.Frontend.Lower.Views

@[expose] public section

/-!
# Pure CoreIR MatMul, ReduceMean, Layer/RMS/Group/BatchNorm, Quant/Dequant, and Conv1D helpers.
-/

namespace Vane.Frontend.Lower

open Vane.Pe
open Vane.Quant
open Vane.IR
open Vane.Pool
open Vane.Spec

/-- Maximum channel count for a single multi-pass ANE PE reduction task (`sH > 1 || W > 512`).
    Hardware partial-sum SRAM holds 384 channels (`0..383`). -/
def maxMultiPassPeReduceChannels : Nat := 384

/-- Recursively emit C-axis `slice` + `reduce .mean #[2, 3]` pairs covering `[c0, c)` in chunks of
    at most `maxMultiPassPeReduceChannels` (384) channels. Returns `(nextVid', nodesForward, redVidsForward)`. -/
def buildGapSplitChunks (baseName : String) (inVid : ValueId) (c h w c0 nextVid : Nat) :
    Nat × List (IRNode CoreOp) × List ValueId :=
  if c0 < c then
    let dc := min maxMultiPassPeReduceChannels (c - c0)
    let c1 := c0 + dc
    let sVid := nextVid
    let rVid := nextVid + 1
    let sliceNode : IRNode CoreOp := {
      name := s!"{baseName}_cslice_{c0}"
      op := .slice #[0, c0, 0, 0] #[1, c1, h, w] #[1, 1, 1, 1]
      inputs := #[inVid]
      outputs := #[(sVid, { shape := #[1, dc, h, w], dtype := .fp16 })]
    }
    let redNode : IRNode CoreOp := {
      name := s!"{baseName}_red_{c0}"
      op := .reduce .mean #[2, 3] true 0
      inputs := #[sVid]
      outputs := #[(rVid, { shape := #[1, dc, 1, 1], dtype := .fp16 })]
    }
    let (nvRest, nodesRest, rVidsRest) := buildGapSplitChunks baseName inVid c h w c1 (nextVid + 2)
    (nvRest, sliceNode :: redNode :: nodesRest, rVid :: rVidsRest)
  else
    (nextVid, [], [])
termination_by c - c0
decreasing_by
  simp only [maxMultiPassPeReduceChannels]
  omega

/-- Prepare one runtime CoreIR operand of exact logical shape `targetSh` (either `[1, m, k]`,
    `[h, m, k]`, or `[1, h, m, k]`) for `lowerMatMul`, materializing static FP16 initializers
    via `materializeConstAsActivation` or reshaping `[1, k]` activations when needed. -/
def prepareMatMulOperand (baseName : String) (inits : List OnnxInitSpec) (nextVid : Nat)
    (inName : String) (vid : ValueId) (sh : List Nat) (isConst : Bool) (targetSh : List Nat) :
    Except String (Nat × ValueId × List (IRNode CoreOp)) :=
  if isConst then
    match lookupOnnxInitSpec inits inName with
    | some spec => materializeConstAsActivation baseName spec.fp16Bytes targetSh nextVid
    | none => throw s!"lowerOnnxToCore: MatMul missing initializer spec '{inName}'"
  else if onnxShapeToCoreShape sh == targetSh then
    pure (nextVid, vid, [])
  else
    let (nv1, outVid, nds) :=
      emitReshapeBridged s!"{baseName}_rsh" vid (onnxShapeToCoreShape sh) targetSh nextVid
    pure (nv1, outVid, nds)

/-- Prepare a 2D `[k, n]` RHS operand broadcast along `heads ≥ 1` into `[heads, k, n]`
    (`is4D = false`) or `[1, heads, k, n]` (`is4D = true`) for batched `lowerMatMul`. -/
def prepareMatMulBroadcastRhs2D (baseName : String) (inits : List OnnxInitSpec) (is4D : Bool)
    (heads k n nextVid : Nat) (inName : String) (vid : ValueId) (isConst : Bool) :
    Except String (Nat × ValueId × List (IRNode CoreOp)) :=
  let targetSh := if is4D then [1, heads, k, n] else [heads, k, n]
  if heads == 1 then
    prepareMatMulOperand baseName inits nextVid inName vid [k, n] isConst targetSh
  else if isConst then
    match lookupOnnxInitSpec inits inName with
    | some spec =>
      let c0 : IRNode CoreOp := {
        name := s!"{baseName}_bc0"
        op := .const (.fp16 spec.fp16Bytes)
        inputs := #[]
        outputs := #[(nextVid, { shape := #[1, 1, k, n], dtype := .fp16 })]
      }
      let cat : IRNode CoreOp := {
        name := s!"{baseName}_bcat"
        op := .concat 1
        inputs := Array.replicate heads nextVid
        outputs := #[(nextVid + 1, { shape := #[1, heads, k, n], dtype := .fp16 })]
      }
      if is4D then
        pure (nextVid + 2, nextVid + 1, [c0, cat])
      else
        let rsh : IRNode CoreOp := {
          name := s!"{baseName}_brsh"
          op := .reshape #[heads, k, n]
          inputs := #[nextVid + 1]
          outputs := #[(nextVid + 2, { shape := #[heads, k, n], dtype := .fp16 })]
        }
        pure (nextVid + 3, nextVid + 2, [c0, cat, rsh])
    | none => throw s!"lowerOnnxToCore: MatMul missing initializer spec '{inName}'"
  else
    let r0 : IRNode CoreOp := {
      name := s!"{baseName}_b4d"
      op := .reshape #[1, 1, k, n]
      inputs := #[vid]
      outputs := #[(nextVid, { shape := #[1, 1, k, n], dtype := .fp16 })]
    }
    let cat : IRNode CoreOp := {
      name := s!"{baseName}_bcat"
      op := .concat 1
      inputs := Array.replicate heads nextVid
      outputs := #[(nextVid + 1, { shape := #[1, heads, k, n], dtype := .fp16 })]
    }
    if is4D then
      pure (nextVid + 2, nextVid + 1, [r0, cat])
    else
      let rsh : IRNode CoreOp := {
        name := s!"{baseName}_brsh"
        op := .reshape #[heads, k, n]
        inputs := #[nextVid + 1]
        outputs := #[(nextVid + 2, { shape := #[heads, k, n], dtype := .fp16 })]
      }
      pure (nextVid + 3, nextVid + 2, [r0, cat, rsh])

/-- Validate CoreIR matmul shapes and geometry via `logicalToDims?` and `parseCoreMatmulModeLogical?`. -/
def validateCoreMatMulShapes (aCoreSh bCoreSh outCoreSh aShape bShape : List Nat)
    (rankTag : String) (isBcast : Bool) (outErrSh : List Nat) : Except String Unit := do
  let some aD := logicalToDims? aCoreSh
    | throw s!"lowerOnnxToCore: MatMul invalid {rankTag} LHS shape {aShape}"
  let some bD := logicalToDims? bCoreSh
    | throw (if isBcast
      then s!"lowerOnnxToCore: MatMul invalid {rankTag} broadcast RHS shape {bCoreSh}"
      else s!"lowerOnnxToCore: MatMul invalid {rankTag} RHS shape {bShape}")
  let some outD := logicalToDims? outCoreSh
    | throw s!"lowerOnnxToCore: MatMul invalid {rankTag} output shape {outErrSh}"
  if (parseCoreMatmulModeLogical? false false 0x3c00 aCoreSh bCoreSh outCoreSh aD bD outD).isNone then
    throw (if isBcast
      then s!"lowerOnnxToCore: MatMul unsupported {rankTag} broadcast geometry A={aShape} B={bShape}"
      else s!"lowerOnnxToCore: MatMul unsupported {rankTag} geometry A={aShape} B={bShape}")
  pure ()

/-- Shared CoreIR lowering body for all `MatMul` rank configurations (2D, 3D, 3D×2D, 4D, 4D×2D). -/
def lowerMatMulCore (inits : List OnnxInitSpec) (nextVid : Nat) (mp : OnnxLowerMap)
    (baseName outName aName bName : String)
    (aVid bVid : ValueId) (aShape bShape aCoreSh bCoreSh outOnnxSh outCoreSh : List Nat)
    (aIsConst bIsConst : Bool) (bcast2D? : Option (Bool × Nat × Nat × Nat))
    (unlift2DRow1? : Option Nat) (rankTag : String) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  validateCoreMatMulShapes aCoreSh bCoreSh outCoreSh aShape bShape rankTag bcast2D?.isSome outOnnxSh
  let (nv1, aUse, aNds) ←
    prepareMatMulOperand s!"{baseName}_a" inits nextVid aName aVid aShape aIsConst aCoreSh
  let (nv2, bUse, bNds) ←
    match bcast2D? with
    | none =>
      prepareMatMulOperand s!"{baseName}_b" inits nv1 bName bVid bShape bIsConst bCoreSh
    | some (is4D, hA, k, n) =>
      prepareMatMulBroadcastRhs2D s!"{baseName}_b" inits is4D hA k n nv1 bName bVid bIsConst
  let mmVid := nv2
  let mmNode : IRNode CoreOp := {
    name := if unlift2DRow1?.isSome then s!"{baseName}_mm" else baseName
    op := .matmul false false 0x3c00
    inputs := #[aUse, bUse]
    outputs := #[(mmVid, { shape := outCoreSh.toArray, dtype := .fp16 })]
  }
  match unlift2DRow1? with
  | some n =>
    let (nv3, outVid, rshNds) := emitReshapeBridged baseName mmVid [1, 1, n] [1, n] (nv2 + 1)
    pure (nv3, (outName, outVid, outOnnxSh, false) :: mp, aNds ++ bNds ++ [mmNode] ++ rshNds)
  | none =>
    pure (nv2 + 1, (outName, mmVid, outOnnxSh, false) :: mp, aNds ++ bNds ++ [mmNode])

/-- Validate a single-input CoreIR LUT/unary tensor shape (`4D [1, C, H, W]`, `3D [H, M, K]`,
    `2D [1, C]`, or lifted `2D [M, K]` with `M ≥ 2`) matching `evalOnnxCoreLutTensor` /
    `evalOnnxCoreUnaryTensor` and return its CoreIR logical shape (`onnxShapeToCoreShape inShape`). -/
def validateCoreLutShape (opName : String) (inShape : List Nat) : Except String (List Nat) := do
  match logicalToDims? inShape with
  | some d =>
    validateTensorDims d opName
    pure inShape
  | none =>
    match inShape with
    | [m, k] =>
      if m >= 2 && k >= 1 then
        let coreSh := [1, m, k]
        let some d := logicalToDims? coreSh
          | throw s!"lowerOnnxToCore: {opName} unsupported 2D shape {inShape}"
        validateTensorDims d opName
        pure coreSh
      else
        throw s!"lowerOnnxToCore: {opName} unsupported input shape {inShape}"
    | _ =>
      throw s!"lowerOnnxToCore: {opName} unsupported input shape {inShape}"

/-- Check that CoreIR binary broadcast between `lhsCoreSh` and `rhsCoreSh` producing `outCoreSh`
    satisfies `evalCoreBinaryVal` legality (`logicalToDims?`, `alignToLogical?`, `bcastCompatible`). -/
def checkCoreBinaryBroadcast (opName : String) (lhsCoreSh rhsCoreSh outCoreSh : List Nat) :
    Except String Unit := do
  let some outD := logicalToDims? outCoreSh
    | throw s!"lowerOnnxToCore: {opName} unsupported binary output shape {outCoreSh}"
  let some lhsD := alignToLogical? lhsCoreSh outCoreSh
    | throw s!"lowerOnnxToCore: {opName} unsupported binary lhs shape {lhsCoreSh} -> {outCoreSh}"
  let some rhsD := alignToLogical? rhsCoreSh outCoreSh
    | throw s!"lowerOnnxToCore: {opName} unsupported binary rhs shape {rhsCoreSh} -> {outCoreSh}"
  if max lhsCoreSh.length rhsCoreSh.length != outCoreSh.length || !bcastCompatible lhsD rhsD outD then
    throw s!"lowerOnnxToCore: {opName} unsupported binary broadcast geometry {lhsCoreSh} and {rhsCoreSh} -> {outCoreSh}"
  pure ()

/-- Validate a `keepdims = true`, `eps = 0` CoreIR reduction (`op ∈ {.mean, .max, .invSum}`) on
    `inShape` along ONNX `axes`, returning `(redOnnxSh, redCoreSh, coreAxes)` matching
    `evalOnnxCoreReduceTensor` and `CoreFp16Sem.evalCoreReduceVal`. -/
def resolveCoreReduceStep (opName : String) (op : ReduceOp) (inShape : List Nat)
    (axes : Array Nat) : Except String (List Nat × List Nat × Array Nat) := do
  let redSh := onnxReduceKeepDimsShape inShape axes
  match logicalToDims? inShape with
  | some d =>
    validateTensorDims d opName
    let some outD := logicalToDims? redSh
      | throw s!"lowerOnnxToCore: {opName} unsupported reduction output shape {redSh}"
    let some (rc, rh, rw) := parseCoreReduceAxesLogical? inShape.length axes
      | throw s!"lowerOnnxToCore: {opName} unsupported reduction axes {axes.toList} for shape {inShape}"
    if expectedReduceLogicalShape? inShape rc rh rw != some redSh then
      throw s!"lowerOnnxToCore: {opName} reduction output shape mismatch {inShape} axes={axes.toList} -> {redSh}"
    let expOutC := if rc then 1 else d.c
    let expOutH := if rh then 1 else d.h
    let expOutW := if rw then 1 else d.w
    if outD.c != expOutC || outD.h != expOutH || outD.w != expOutW then
      throw s!"lowerOnnxToCore: {opName} reduction physical dims mismatch {redSh}"
    if rw || d.w == 1 then
      pure (redSh, redSh, axes)
    else if rc && !rh && !rw && d.w > 1 then
      match op with
      | .max => pure (redSh, redSh, axes)
      | .mean =>
        if d.c <= 16384 then pure (redSh, redSh, axes)
        else throw s!"lowerOnnxToCore: {opName} NE channel mean requires C <= 16384, got {d.c}"
      | .invSum =>
        checkUnshiftedGeneralLut opName .inverse
        pure (redSh, redSh, axes)
      | _ =>
        throw s!"lowerOnnxToCore: {opName} unsupported NE channel reduction op {op.name}"
    else
      throw s!"lowerOnnxToCore: {opName} unsupported reduction axes {axes.toList} for shape {inShape} with W={d.w} > 1"
  | none =>
    match inShape with
    | [m, k] =>
      if m >= 2 && k >= 1 && !axes.isEmpty && axes.all (· == 1) then
        let coreInSh := [1, m, k]
        let some d := logicalToDims? coreInSh
          | throw s!"lowerOnnxToCore: {opName} unsupported 2D reduction shape {inShape}"
        validateTensorDims d opName
        pure ([m, 1], [1, m, 1], #[2])
      else
        throw s!"lowerOnnxToCore: {opName} unsupported reduction shape {inShape} axes {axes.toList}"
    | _ =>
      throw s!"lowerOnnxToCore: {opName} unsupported reduction shape {inShape} axes {axes.toList}"

/-- Lower `ReduceMean` once reduction axes have been normalized and sorted. -/
def lowerReduceMeanAfterSort (nextVid : Nat) (mp : OnnxLowerMap)
    (baseName outName : String) (inVid : ValueId) (inShape coreInSh : List Nat)
    (keepdims : Nat) (sortedAxes : List Nat) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  if sortedAxes.isEmpty then
    throw s!"lowerOnnxToCore: ReduceMean resolved empty reduction axes for rank {inShape.length}"
  let coreAxes :=
    if inShape.getD 0 0 == 1 then
      sortedAxes.filter (· != 0)
    else
      sortedAxes
  if coreAxes.isEmpty then
    if keepdims == 1 then
      if !coreInSh.all (· > 0) then
        throw s!"lowerOnnxToCore: ReduceMean invalid input shape {inShape}"
      let outVid := nextVid
      let idNode : IRNode CoreOp := {
        name := baseName
        op := .reshape coreInSh.toArray
        inputs := #[inVid]
        outputs := #[(outVid, { shape := coreInSh.toArray, dtype := .fp16 })]
      }
      pure (nextVid + 1, (outName, outVid, inShape, false) :: mp, [idNode])
    else
      let squeezedSh := dropAxesFromShapeAux 0 sortedAxes inShape
      if (onnxShapeToDims? squeezedSh).isNone || !squeezedSh.all (· > 0) ||
         !coreInSh.all (· > 0) || shapeProd squeezedSh != shapeProd inShape then
        throw s!"lowerOnnxToCore: ReduceMean keepdims=0 unsupported output shape {squeezedSh} from {inShape}"
      let outCoreSh := onnxShapeToCoreShape squeezedSh
      let (nv1, outVid, rshNds) := emitReshapeBridged baseName inVid coreInSh outCoreSh nextVid
      pure (nv1, (outName, outVid, squeezedSh, false) :: mp, rshNds)
  else
    let (redOnnxSh, redCoreSh, emitAxes) ←
      resolveCoreReduceStep "ReduceMean" .mean inShape coreAxes.toArray
    let redVid := nextVid
    let redNode : IRNode CoreOp := {
      name := if keepdims == 1 then baseName else s!"{baseName}_red"
      op := .reduce .mean emitAxes true 0
      inputs := #[inVid]
      outputs := #[(redVid, { shape := redCoreSh.toArray, dtype := .fp16 })]
    }
    if keepdims == 1 then
      pure (nextVid + 1, (outName, redVid, redOnnxSh, false) :: mp, [redNode])
    else
      let squeezedSh := dropAxesFromShapeAux 0 sortedAxes inShape
      if (onnxShapeToDims? squeezedSh).isNone || !squeezedSh.all (· > 0) ||
         !redCoreSh.all (· > 0) || shapeProd squeezedSh != shapeProd redOnnxSh then
        throw s!"lowerOnnxToCore: ReduceMean keepdims=0 unsupported output shape {squeezedSh} from {redOnnxSh}"
      let outCoreSh := onnxShapeToCoreShape squeezedSh
      let (nv2, outVid, rshNds) := emitReshapeBridged baseName redVid redCoreSh outCoreSh (nextVid + 1)
      pure (nv2, (outName, outVid, squeezedSh, false) :: mp, redNode :: rshNds)

/-- Lower `ReduceMean` once opset/arity/attrs/rawAxes have been resolved. -/
def lowerReduceMeanBody (nextVid : Nat) (mp : OnnxLowerMap)
    (baseName outName : String) (inVid : ValueId) (inShape : List Nat)
    (attrs : OnnxReduceMeanAttrs) (rawAxes : Array Int) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  let coreInSh := onnxShapeToCoreShape inShape
  if rawAxes.isEmpty && attrs.noopWithEmptyAxes == 1 then
    if !coreInSh.all (· > 0) then
      throw s!"lowerOnnxToCore: ReduceMean invalid input shape {inShape}"
    let outVid := nextVid
    let idNode : IRNode CoreOp := {
      name := baseName
      op := .reshape coreInSh.toArray
      inputs := #[inVid]
      outputs := #[(outVid, { shape := coreInSh.toArray, dtype := .fp16 })]
    }
    pure (nextVid + 1, (outName, outVid, inShape, false) :: mp, [idNode])
  else
    let sortedAxes : List Nat ←
      if rawAxes.isEmpty then
        pure (List.range inShape.length)
      else
        normalizeSortUniqueAxesAux "ReduceMean" inShape.length [] rawAxes.toList
    lowerReduceMeanAfterSort nextVid mp baseName outName inVid inShape coreInSh attrs.keepdims sortedAxes

/-- Bridge a runtime `[1, d]` normalization parameter (`LayerNormalization` / `RMSNormalization`)
    to `targetSh` (`[1, 1, d]` or `[1, 1, 1, d]`) when `d` matches the broadcast dimension
    `dimMatch` (or `1`). -/
def emitLayerNormParamBridge (opName baseName : String) (nextVid : Nat) (paramVid : ValueId)
    (d dimMatch : Nat) (xShape coreOutSh targetSh : List Nat) :
    Except String (Nat × ValueId × List Nat × List (IRNode CoreOp)) := do
  if d > 0 && (d == dimMatch || d == 1) then
    checkCoreBinaryBroadcast opName coreOutSh targetSh coreOutSh
    let (nv1, outVid, rshNds) :=
      emitReshapeBridged s!"{baseName}_rsh" paramVid [1, d] targetSh nextVid
    pure (nv1, outVid, targetSh, rshNds)
  else
    throw s!"lowerOnnxToCore: {opName} unsupported runtime parameter shape {[1, d]} for X={xShape}"

/-- Prepare a normalization `Scale` or `B` operand (`LayerNormalization` / `RMSNormalization`,
    FP16 initializer or runtime activation) for broadcasting against
    `coreOutSh = onnxShapeToCoreShape xShape`, failing closed on unsupported cross-rank runtime
    activations. -/
def prepareLayerNormParam (opName baseName : String) (inits : List OnnxInitSpec) (nextVid : Nat)
    (paramName : String) (paramVid : ValueId) (paramShape : List Nat) (paramIsConst : Bool)
    (xShape coreOutSh : List Nat) :
    Except String (Nat × ValueId × List Nat × List (IRNode CoreOp)) := do
  match logicalToDims? xShape with
  | some _ =>
    if paramIsConst then
      checkCoreBinaryBroadcast opName coreOutSh paramShape coreOutSh
      pure (nextVid, paramVid, paramShape, [])
    else
      let paramCoreSh := onnxShapeToCoreShape paramShape
      if paramCoreSh.length == coreOutSh.length then
        checkCoreBinaryBroadcast opName coreOutSh paramCoreSh coreOutSh
        pure (nextVid, paramVid, paramCoreSh, [])
      else
        match paramShape, coreOutSh with
        | [1, d], [_, _, k] =>
          emitLayerNormParamBridge opName baseName nextVid paramVid d k xShape coreOutSh [1, 1, d]
        | [1, d], [1, _, _, w] =>
          emitLayerNormParamBridge opName baseName nextVid paramVid d w xShape coreOutSh [1, 1, 1, d]
        | _, _ =>
          throw s!"lowerOnnxToCore: {opName} unsupported cross-rank runtime parameter shape {paramShape} for X={xShape}"
  | none =>
    let (nv1, p3Vid, p3Sh, pNds) ←
      liftBinaryOperand2D opName baseName inits nextVid paramName paramVid paramShape paramIsConst
    checkCoreBinaryBroadcast opName coreOutSh p3Sh coreOutSh
    pure (nv1, p3Vid, p3Sh, pNds)

/-- Emit the 8/9-node CoreIR macro body for `LayerNormalization` once inputs and parameter
    preparations have been resolved. -/
def emitLayerNormCoreNodes (baseName outName : String) (mp : OnnxLowerMap)
    (nv2 : Nat) (xVid scaleUseVid : ValueId) (biasUseVid? : Option ValueId)
    (xShape coreSh redCoreSh : List Nat) (emitAxes : Array Nat) (epsBits : UInt16)
    (scalePrepNds biasPrepNds : List (IRNode CoreOp)) :
    Nat × OnnxLowerMap × List (IRNode CoreOp) :=
  let coreTy : TensorType := { shape := coreSh.toArray, dtype := .fp16 }
  let redTy : TensorType := { shape := redCoreSh.toArray, dtype := .fp16 }
  let vMean := nv2
  let vDiff := nv2 + 1
  let vSq := nv2 + 2
  let vVar := nv2 + 3
  let vVarEps := nv2 + 4
  let vInvStd := nv2 + 5
  let vNorm := nv2 + 6
  let vScaled := nv2 + 7
  let meanNd : IRNode CoreOp := {
    name := s!"{baseName}_mean"
    op := .reduce .mean emitAxes true 0
    inputs := #[xVid]
    outputs := #[(vMean, redTy)]
  }
  let subNd : IRNode CoreOp := {
    name := s!"{baseName}_sub"
    op := .elemBinary .sub
    inputs := #[xVid, vMean]
    outputs := #[(vDiff, coreTy)]
  }
  let sqNd : IRNode CoreOp := {
    name := s!"{baseName}_sq"
    op := .elemUnary .square
    inputs := #[vDiff]
    outputs := #[(vSq, coreTy)]
  }
  let varNd : IRNode CoreOp := {
    name := s!"{baseName}_var"
    op := .reduce .mean emitAxes true 0
    inputs := #[vSq]
    outputs := #[(vVar, redTy)]
  }
  let epsNd : IRNode CoreOp := {
    name := s!"{baseName}_eps"
    op := .elemUnary (.scalarAdd epsBits)
    inputs := #[vVar]
    outputs := #[(vVarEps, redTy)]
  }
  let rsqrtNd : IRNode CoreOp := {
    name := s!"{baseName}_rsqrt"
    op := .lut (.lut (.rsqrt 0.0))
    inputs := #[vVarEps]
    outputs := #[(vInvStd, redTy)]
  }
  let normNd : IRNode CoreOp := {
    name := s!"{baseName}_norm"
    op := .elemBinary .mul
    inputs := #[vDiff, vInvStd]
    outputs := #[(vNorm, coreTy)]
  }
  let scaleNd : IRNode CoreOp := {
    name := if biasUseVid?.isNone then baseName else s!"{baseName}_scale"
    op := .elemBinary .mul
    inputs := #[vNorm, scaleUseVid]
    outputs := #[(vScaled, coreTy)]
  }
  let baseNds : List (IRNode CoreOp) :=
    scalePrepNds ++ biasPrepNds ++ [meanNd, subNd, sqNd, varNd, epsNd, rsqrtNd, normNd, scaleNd]
  match biasUseVid? with
  | none =>
    (nv2 + 8, (outName, vScaled, xShape, false) :: mp, baseNds)
  | some bUseVid =>
    let vOut := nv2 + 8
    let biasNd : IRNode CoreOp := {
      name := baseName
      op := .elemBinary .add
      inputs := #[vScaled, bUseVid]
      outputs := #[(vOut, coreTy)]
    }
    (nv2 + 9, (outName, vOut, xShape, false) :: mp, baseNds ++ [biasNd])

/-- Emit the 6-node CoreIR macro body for `RMSNormalization` once inputs and scale preparation
    have been resolved. -/
def emitRmsNormCoreNodes (baseName outName : String) (mp : OnnxLowerMap)
    (nv1 : Nat) (xVid scaleUseVid : ValueId)
    (xShape coreSh redCoreSh : List Nat) (emitAxes : Array Nat) (epsBits : UInt16)
    (scalePrepNds : List (IRNode CoreOp)) :
    Nat × OnnxLowerMap × List (IRNode CoreOp) :=
  let coreTy : TensorType := { shape := coreSh.toArray, dtype := .fp16 }
  let redTy : TensorType := { shape := redCoreSh.toArray, dtype := .fp16 }
  let vSq := nv1
  let vMeanSq := nv1 + 1
  let vMeanSqEps := nv1 + 2
  let vInvRms := nv1 + 3
  let vNorm := nv1 + 4
  let vOut := nv1 + 5
  let sqNd : IRNode CoreOp := {
    name := s!"{baseName}_sq"
    op := .elemUnary .square
    inputs := #[xVid]
    outputs := #[(vSq, coreTy)]
  }
  let meanSqNd : IRNode CoreOp := {
    name := s!"{baseName}_mean_sq"
    op := .reduce .mean emitAxes true 0
    inputs := #[vSq]
    outputs := #[(vMeanSq, redTy)]
  }
  let epsNd : IRNode CoreOp := {
    name := s!"{baseName}_eps"
    op := .elemUnary (.scalarAdd epsBits)
    inputs := #[vMeanSq]
    outputs := #[(vMeanSqEps, redTy)]
  }
  let rsqrtNd : IRNode CoreOp := {
    name := s!"{baseName}_rsqrt"
    op := .lut (.lut (.rsqrt 0.0))
    inputs := #[vMeanSqEps]
    outputs := #[(vInvRms, redTy)]
  }
  let normNd : IRNode CoreOp := {
    name := s!"{baseName}_norm"
    op := .elemBinary .mul
    inputs := #[xVid, vInvRms]
    outputs := #[(vNorm, coreTy)]
  }
  let scaleNd : IRNode CoreOp := {
    name := baseName
    op := .elemBinary .mul
    inputs := #[vNorm, scaleUseVid]
    outputs := #[(vOut, coreTy)]
  }
  (nv1 + 6, (outName, vOut, xShape, false) :: mp,
    scalePrepNds ++ [sqNd, meanSqNd, epsNd, rsqrtNd, normNd, scaleNd])

/-- Emit the 7-node CoreIR normalization core for `GroupNormalization`:
    `reduce .mean → sub → elemUnary .square → reduce .mean → elemUnary (.scalarAdd epsBits) →
     lut (.lut (.rsqrt 0.0)) → mul`. -/
def emitGroupNormCore7 (baseName : String) (inVid : ValueId)
    (workSh redSh : List Nat) (axes : Array Nat) (epsBits : UInt16) (nv : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let workTy : TensorType := { shape := workSh.toArray, dtype := .fp16 }
  let redTy : TensorType := { shape := redSh.toArray, dtype := .fp16 }
  let vMean := nv
  let vDiff := nv + 1
  let vSq := nv + 2
  let vVar := nv + 3
  let vVarEps := nv + 4
  let vInvStd := nv + 5
  let vNorm := nv + 6
  let meanNd : IRNode CoreOp := {
    name := s!"{baseName}_mean"
    op := .reduce .mean axes true 0
    inputs := #[inVid]
    outputs := #[(vMean, redTy)]
  }
  let subNd : IRNode CoreOp := {
    name := s!"{baseName}_sub"
    op := .elemBinary .sub
    inputs := #[inVid, vMean]
    outputs := #[(vDiff, workTy)]
  }
  let sqNd : IRNode CoreOp := {
    name := s!"{baseName}_sq"
    op := .elemUnary .square
    inputs := #[vDiff]
    outputs := #[(vSq, workTy)]
  }
  let varNd : IRNode CoreOp := {
    name := s!"{baseName}_var"
    op := .reduce .mean axes true 0
    inputs := #[vSq]
    outputs := #[(vVar, redTy)]
  }
  let epsNd : IRNode CoreOp := {
    name := s!"{baseName}_eps"
    op := .elemUnary (.scalarAdd epsBits)
    inputs := #[vVar]
    outputs := #[(vVarEps, redTy)]
  }
  let rsqrtNd : IRNode CoreOp := {
    name := s!"{baseName}_rsqrt"
    op := .lut (.lut (.rsqrt 0.0))
    inputs := #[vVarEps]
    outputs := #[(vInvStd, redTy)]
  }
  let normNd : IRNode CoreOp := {
    name := s!"{baseName}_norm"
    op := .elemBinary .mul
    inputs := #[vDiff, vInvStd]
    outputs := #[(vNorm, workTy)]
  }
  (nv + 7, vNorm, [meanNd, subNd, sqNd, varNd, epsNd, rsqrtNd, normNd])

/-- Validate a `GroupNormalization` input shape (`[1, C, H, W]` or `[1, C, T]` with dims in
    `1..65535`), returning `(is3D, c, h, w)`. -/
def resolveGroupNormInputShape (xShape : List Nat) : Except String (Bool × Nat × Nat × Nat) :=
  match xShape with
  | [1, c, h, w] =>
    if c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535 then
      throw s!"lowerOnnxToCore: GroupNormalization 4D input dims out of range [1, {c}, {h}, {w}]"
    else
      pure (false, c, h, w)
  | [1, c, t] =>
    if c == 0 || t == 0 || c > 65535 || t > 65535 then
      throw s!"lowerOnnxToCore: GroupNormalization 3D input dims out of range [1, {c}, {t}]"
    else
      pure (true, c, 1, t)
  | other =>
    throw s!"lowerOnnxToCore: GroupNormalization expects 4D [1, C, H, W] or 3D [1, C, T] input, got {other}"

/-- Emit the normalization subgraph for `GroupNormalization` (`g == 1` full-tensor reduction vs
    `g > 1` grouped `[1, G, (C/G)*H, W]` reduction), returning `(nvNorm, vNorm, normNds)`. -/
def emitGroupNormBranch (baseName : String) (xVid : ValueId) (xShape : List Nat)
    (is3D : Bool) (c h w g gSize : Nat) (epsBits : UInt16) (nextVid : Nat) :
    Except String (Nat × ValueId × List (IRNode CoreOp)) := do
  if g == 1 then
    let (nvWork, workVid, liftNds) :=
      if is3D then
        let x4Vid := nextVid
        let liftNd : IRNode CoreOp := {
          name := s!"{baseName}_x4d"
          op := .reshape #[1, c, 1, w]
          inputs := #[xVid]
          outputs := #[(x4Vid, { shape := #[1, c, 1, w], dtype := .fp16 })]
        }
        (nextVid + 1, x4Vid, [liftNd])
      else
        (nextVid, xVid, [])
    let (nvCore, vNorm4, core7Nds) :=
      emitGroupNormCore7 baseName workVid [1, c, h, w] [1, 1, 1, 1] #[1, 2, 3] epsBits nvWork
    if is3D then
      let unliftVid := nvCore
      let unliftNd : IRNode CoreOp := {
        name := s!"{baseName}_unlift"
        op := .reshape #[1, c, w]
        inputs := #[vNorm4]
        outputs := #[(unliftVid, { shape := #[1, c, w], dtype := .fp16 })]
      }
      pure (nvCore + 1, unliftVid, liftNds ++ core7Nds ++ [unliftNd])
    else
      pure (nvCore, vNorm4, liftNds ++ core7Nds)
  else
    let gH := gSize * h
    if gH > 65535 then
      throw s!"lowerOnnxToCore: GroupNormalization grouped spatial dim gSize*H={gH} exceeds 65535"
    if !(g <= 384 || (gH == 1 && w <= 512)) then
      throw s!"lowerOnnxToCore: GroupNormalization num_groups={g} > 384 requires gSize*H=1 and W<=512, got gSize*H={gH} W={w}"
    let xGVid := nextVid
    let grpNd : IRNode CoreOp := {
      name := s!"{baseName}_grp"
      op := .reshape #[1, g, gH, w]
      inputs := #[xVid]
      outputs := #[(xGVid, { shape := #[1, g, gH, w], dtype := .fp16 })]
    }
    let (nvCore, vNormG, core7Nds) :=
      emitGroupNormCore7 baseName xGVid [1, g, gH, w] [1, g, 1, 1] #[2, 3] epsBits (nextVid + 1)
    let unGrpVid := nvCore
    let unGrpNd : IRNode CoreOp := {
      name := s!"{baseName}_ungrp"
      op := .reshape xShape.toArray
      inputs := #[vNormG]
      outputs := #[(unGrpVid, { shape := xShape.toArray, dtype := .fp16 })]
    }
    pure (nvCore + 1, unGrpVid, [grpNd] ++ core7Nds ++ [unGrpNd])

/-- Validate a `BatchNormalization` input shape (`[1, C, H, W]` or `[1, C, T]` with dims in
    `1..65535`), returning `(is3D, c, h, w)`. -/
def resolveBatchNormInputShape (xShape : List Nat) : Except String (Bool × Nat × Nat × Nat) :=
  match xShape with
  | [1, c, h, w] =>
    if c == 0 || h == 0 || w == 0 || c > 65535 || h > 65535 || w > 65535 then
      throw s!"lowerOnnxToCore: BatchNormalization 4D input dims out of range [1, {c}, {h}, {w}]"
    else
      pure (false, c, h, w)
  | [1, c, t] =>
    if c == 0 || t == 0 || c > 65535 || t > 65535 then
      throw s!"lowerOnnxToCore: BatchNormalization 3D input dims out of range [1, {c}, {t}]"
    else
      pure (true, c, 1, t)
  | other =>
    throw s!"lowerOnnxToCore: BatchNormalization expects 4D [1, C, H, W] or 3D [1, C, T] input, got {other}"

/-- Validate a quantized/palettized weight shape (positive 4D `[Cout, Cin, Kh, Kw]` with `1×1`/`3×3`
    kernel, positive 3D `[Cout, Cin, 1]` for pointwise 1D-`Conv`, or positive 2D `[Cout, Cin]`
    for `Gemm`) and return its canonical 4D `(cout, cin, kh, kw)` dims. -/
def resolveQuantWeightShape (opName : String) (sh : List Nat) :
    Except String (Nat × Nat × Nat × Nat) :=
  match sh with
  | [cout, cin, kh, kw] =>
    if cout == 0 || cin == 0 then
      throw s!"lowerOnnxToCore: {opName} 4D weight shape {sh} must have positive dims"
    else if (kh == 1 && kw == 1) || (kh == 3 && kw == 3) then
      pure (cout, cin, kh, kw)
    else
      throw s!"lowerOnnxToCore: {opName} 4D weight kernel ({kh}x{kw}) unsupported (expected 1x1 or 3x3)"
  | [cout, cin, k] =>
    if cout == 0 || cin == 0 then
      throw s!"lowerOnnxToCore: {opName} 3D weight shape {sh} must have positive dims"
    else if k == 1 then
      pure (cout, cin, 1, 1)
    else
      throw s!"lowerOnnxToCore: {opName} 3D weight kernel size {k} unsupported (expected 1)"
  | [cout, cin] =>
    if cout == 0 || cin == 0 then
      throw s!"lowerOnnxToCore: {opName} 2D weight shape {sh} must have positive dims"
    else
      pure (cout, cin, 1, 1)
  | other =>
    throw s!"lowerOnnxToCore: {opName} expects 4D [Cout, Cin, Kh, Kw], 3D [Cout, Cin, 1], or 2D [Cout, Cin] weight, got {other}"

/-- Validate `DequantizeLinear` `x_scale` shape and normalized axis, returning `true` for
    per-tensor or `false` for per-channel (`axis = 0`). -/
def checkDeqScaleMode (xShape scaleShape : List Nat) (cout : Nat) (axNorm : Int) :
    Except String Bool :=
  if scaleShape == [] || scaleShape == [1] then
    pure true
  else if scaleShape == [cout] then
    if axNorm != 0 then
      throw s!"lowerOnnxToCore: DequantizeLinear per-channel x_scale requires normalized axis=0, got {axNorm}"
    else
      pure false
  else
    throw s!"lowerOnnxToCore: DequantizeLinear x_scale shape {scaleShape} incompatible with weight shape {xShape}"

/-- Decode an optional static quantized `x_zero_point` initializer for `DequantizeLinear`. -/
def resolveDeqZeroPoint (quantInits : OnnxQuantInitMap) (xFmt : QuantFormat) (cout : Nat)
    (isPerTensor : Bool) (zpName? : Option String) : Except String (Option (Array UInt8)) :=
  match zpName? with
  | none => pure none
  | some zpName =>
    match onnxQuantInitLookup quantInits zpName with
    | none =>
      throw s!"lowerOnnxToCore: DequantizeLinear x_zero_point '{zpName}' must be a static quantized initializer"
    | some zpSpec =>
      if zpSpec.format != xFmt then
        throw s!"lowerOnnxToCore: DequantizeLinear x_zero_point format '{zpSpec.format.name}' != x format '{xFmt.name}'"
      else do
        let zps : Array UInt8 ←
          if isPerTensor then
            if zpSpec.shape != [] && zpSpec.shape != [1] then
              throw s!"lowerOnnxToCore: DequantizeLinear per-tensor x_zero_point shape {zpSpec.shape} must be [] or [1]"
            let z := decodeOnnxQuantZpByte xFmt (zpSpec.codes.get! 0)
            pure (Array.replicate cout z)
          else
            if zpSpec.shape != [cout] then
              throw s!"lowerOnnxToCore: DequantizeLinear per-channel x_zero_point shape {zpSpec.shape} != [{cout}]"
            pure (Array.ofFn (n := cout) fun i =>
              decodeOnnxQuantZpByte xFmt (zpSpec.codes.get! i.val))
        if zps.all (· == 0) then pure none else pure (some zps)

/-- Resolve an optional static FP16 bias initializer for quantized `Conv` or `Gemm`. -/
def resolveQuantBias (opName : String) (inits : List OnnxInitSpec) (mp : OnnxLowerMap)
    (bName? : Option String) :
    Except String (Option (ValueId × List Nat) × Option (Array UInt16)) :=
  match bName? with
  | none => pure (none, none)
  | some bn =>
    match onnxFp16InitLookup inits bn with
    | none =>
      throw s!"lowerOnnxToCore: {opName} bias '{bn}' must be a static FP16 initializer"
    | some bSpec => do
      let (bVid, bShape) ← lookupConstTensor opName mp bn
      pure (some (bVid, bShape), some (f16BytesToWords bSpec.fp16Bytes))

/-- Emit the shared 2-node CoreIR sequence `const (.quant qSpec)` → `dequantize qSpec.format`
    with canonical 4D shape `#[cout, cin, kh, kw]` for both `DequantizeLinear` and palettized
    `Gather`. -/
def emitDeqWeightNodes (baseName : String) (nextVid cout cin kh kw : Nat)
    (qSpec : QuantWeightSpec) : List (IRNode CoreOp) :=
  let shape4D : Array Nat := #[cout, cin, kh, kw]
  let qNode : IRNode CoreOp := {
    name := s!"{baseName}_qconst"
    op := .const (.quant qSpec)
    inputs := #[]
    outputs := #[(nextVid, { shape := shape4D, dtype := DType.ofQuantFormat qSpec.format })]
  }
  let deqNode : IRNode CoreOp := {
    name := baseName
    op := .dequantize qSpec.format
    inputs := #[nextVid]
    outputs := #[(nextVid + 1, { shape := shape4D, dtype := .fp16 })]
  }
  [qNode, deqNode]

/-- Validate a palettized `Gather` 1D FP16 codebook shape (`[2^b]` for `b ∈ {1, 2, 4, 6, 8}`)
    and return `(numEntries, wBits)`. -/
def resolveGatherPalCodebook (sh : List Nat) : Except String (Nat × Nat) :=
  match sh with
  | [n] =>
    match palBitsOfCodebookLen? n with
    | some b => pure (n, b)
    | none =>
      throw s!"lowerOnnxToCore: Gather codebook length {n} unsupported (expected 2, 4, 16, 64, or 256)"
  | other =>
    throw s!"lowerOnnxToCore: Gather expects 1D FP16 codebook [2^b], got {other}"

/-- Lower an extended FP16 3D ONNX 1D-`Conv` node (`9 ≤ K ≤ 16` or `S ≥ 3`) by lifting
    `[1, Cin, Win] → [1, Cin, 1, Win]`, transposing `[0, 1, 3, 2]` to `[1, Cin, Win, 1]`,
    emitting `.conv K 1 (if S ≤ 2 then S else 1) 1 #[pl, 0, pr, 0] groups hasBias .none`
    (plus strided H-axis `.slice` when `S ≥ 3`), transposing back via `emitChunkedTransposeHW`
    (handling `Hout > 128`), and reshaping to `[1, Cout, Hout]`. -/
def lowerConv1DExtended (attrs : OnnxConv1DAttrs) (cin win cout cinW : Nat)
    (wSpec : OnnxInitSpec) (bInfo? : Option (ValueId × List Nat))
    (nextVid : Nat) (mp : OnnxLowerMap) (baseName outName : String) (xVid : ValueId) :
    Except String (Nat × OnnxLowerMap × List (IRNode CoreOp)) := do
  let rc ← resolveOnnxConv1DExtended attrs [1, cin, win] wSpec.shape (bInfo?.map (·.2))
  let x4Vid := nextVid
  let xTVid := nextVid + 1
  let w4Vid := nextVid + 2
  let yConvVid := nextVid + 3
  let x4Node : IRNode CoreOp := {
    name := s!"{baseName}_x4d"
    op := .reshape #[1, cin, 1, win]
    inputs := #[xVid]
    outputs := #[(x4Vid, { shape := #[1, cin, 1, win], dtype := .fp16 })]
  }
  let xTNode : IRNode CoreOp := {
    name := s!"{baseName}_xt"
    op := .transpose #[0, 1, 3, 2]
    inputs := #[x4Vid]
    outputs := #[(xTVid, { shape := #[1, cin, win, 1], dtype := .fp16 })]
  }
  let w4Node : IRNode CoreOp := {
    name := s!"{baseName}_w4d"
    op := .const (.fp16 wSpec.fp16Bytes)
    inputs := #[]
    outputs := #[(w4Vid, { shape := #[cout, cinW, rc.k, 1], dtype := .fp16 })]
  }
  let convSy := if rc.stride == 1 || rc.stride == 2 then rc.stride else 1
  let convH := if rc.stride == 1 || rc.stride == 2 then rc.hout else rc.hfull
  let convNode : IRNode CoreOp := {
    name := s!"{baseName}_conv"
    op := .conv rc.k 1 convSy 1 #[rc.pl, 0, rc.pr, 0] rc.groups bInfo?.isSome .none
    inputs := match bInfo? with
      | none => #[xTVid, w4Vid]
      | some (bVid, _) => #[xTVid, w4Vid, bVid]
    outputs := #[(yConvVid, { shape := #[1, cout, convH, 1], dtype := .fp16 })]
  }
  let (nvAfterConv, yTVid, preTrNodes) :=
    if rc.stride == 1 || rc.stride == 2 then
      (nextVid + 4, yConvVid, [x4Node, xTNode, w4Node, convNode])
    else
      let slVid := nextVid + 4
      let slNode : IRNode CoreOp := {
        name := s!"{baseName}_sl"
        op := .slice #[0, 0, 0, 0] #[1, cout, (rc.hout - 1) * rc.stride + 1, 1] #[1, 1, rc.stride, 1]
        inputs := #[yConvVid]
        outputs := #[(slVid, { shape := #[1, cout, rc.hout, 1], dtype := .fp16 })]
      }
      (nextVid + 5, slVid, [x4Node, xTNode, w4Node, convNode, slNode])
  let (nvAfterTr, y4Vid, trNodes) :=
    emitChunkedTransposeHW s!"{baseName}_yt" yTVid cout rc.hout 1 nvAfterConv
  let outVid := nvAfterTr
  let outNode : IRNode CoreOp := {
    name := baseName
    op := .reshape #[1, cout, rc.hout]
    inputs := #[y4Vid]
    outputs := #[(outVid, { shape := #[1, cout, rc.hout], dtype := .fp16 })]
  }
  pure (nvAfterTr + 1, (outName, outVid, rc.outShape, false) :: mp,
    preTrNodes ++ trNodes ++ [outNode])

end Vane.Frontend.Lower
