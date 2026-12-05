module

public import Vane.IR.Graph
import Vane.IR.Passes.ViewSimplify

public section

namespace Vane.IR

open Vane.Conv

-- ============================================================================
-- Pass 4: High-Level Fusion on `SSAGraph HighOp` (Conv+BN f64, Conv+Gelu)
-- ============================================================================

/-- Compute float64 per-channel `(factor, biasShift)` for ONNX `BatchNormalization`. -/
def computeBNAffineF64
    (scale bias mean variance : Array Float) (eps : Float) (cout : Nat) (ctx : String) :
    Except String (Array Float × Array Float) := do
  if scale.size != cout then
    throw s!"{ctx}: BatchNormalization scale length {scale.size} != channels {cout}"
  if bias.size != cout then
    throw s!"{ctx}: BatchNormalization B length {bias.size} != channels {cout}"
  if mean.size != cout then
    throw s!"{ctx}: BatchNormalization mean length {mean.size} != channels {cout}"
  if variance.size != cout then
    throw s!"{ctx}: BatchNormalization var length {variance.size} != channels {cout}"
  if eps.isNaN || eps.isInf || eps < 0.0 then
    throw s!"{ctx}: BatchNormalization invalid epsilon {eps}"
  let mut factor : Array Float := Array.mkEmpty cout
  let mut bShift : Array Float := Array.mkEmpty cout
  for o in [:cout] do
    let v := variance[o]!
    if v < 0.0 then
      throw s!"{ctx}: BatchNormalization negative variance[{o}]={v}"
    let denom := v + eps
    if denom <= 0.0 || denom.isNaN || denom.isInf then
      throw s!"{ctx}: BatchNormalization invalid variance[{o}]+eps={denom}"
    let f := scale[o]! / Float.sqrt denom
    if f.isNaN || f.isInf then
      throw s!"{ctx}: BatchNormalization non-finite scale factor at channel {o}"
    factor := factor.push f
    bShift := bShift.push (bias[o]! - mean[o]! * f)
  pure (factor, bShift)

/-- Fold per-channel BatchNorm `(factor, bnBiasShift)` into float64 Conv weights and bias. -/
def foldBNAffineWeights (wF64 convBias factor bnBiasShift : Array Float) (cout : Nat) :
    Array Float × Array Float := Id.run do
  let perOut := wF64.size / cout
  let mut w := wF64
  let mut b := convBias
  for o in [:cout] do
    let f := factor[o]!
    let base := o * perOut
    for k in [:perOut] do
      w := w.set! (base + k) (w[base + k]! * f)
    b := b.set! o (b[o]! * f + bnBiasShift[o]!)
  return (w, b)

private def isDequantProducerHigh (g : SSAGraph HighOp) (v : ValueId) : Bool :=
  match g.producerOf? v with
  | some (_, nd, _) =>
    match nd.op with
    | .core (.dequantize _) => true
    | _ => false
  | none => false

private def findFirstNodeMatchExceptHigh {β : Type}
    (f : Nat → IRNode HighOp → Except String (Option β))
    (idx : Nat) : List (IRNode HighOp) → Except String (Option β)
  | [] => .ok none
  | nd :: rest => do
    match ← f idx nd with
    | some y => pure (some y)
    | none => findFirstNodeMatchExceptHigh f (idx + 1) rest

private def insertBeforeAndRewriteHigh (g : SSAGraph HighOp) (idx : Nat)
    (prefixNodes : List (IRNode HighOp))
    (newOp : HighOp) (newInputs : Array ValueId) (newName? : Option String := none) :
    SSAGraph HighOp :=
  match g.nodes[idx]? with
  | none => g
  | some nd =>
    let newNd : IRNode HighOp := {
      nd with
      name := newName?.getD nd.name
      op := newOp
      inputs := newInputs
    }
    let nodes' := g.nodes.toList.take idx ++ prefixNodes ++ [newNd] ++ g.nodes.toList.drop (idx + 1)
    { g with nodes := nodes'.toArray }

private def readBnConstBefore (g : SSAGraph HighOp) (idx : Nat) (vid : ValueId)
    (ctx label : String) : Except String (ConstPayload × Array Float) := do
  match findSoleProducerBefore g.nodes.toList idx vid with
  | some cNd =>
    match cNd.op, cNd.inputs.toList, cNd.outputs.toList with
    | .core (.const p), [], [(_, _)] =>
      let some vs := p.toFloat64?
        | throw s!"{ctx}: BatchNormalization {label} must be float"
      pure (p, vs)
    | _, _, _ =>
      throw s!"{ctx}: BatchNormalization {label} must be a constant initializer"
  | none =>
    throw s!"{ctx}: BatchNormalization {label} must be a constant initializer"

private def readConvBiasBefore (g : SSAGraph HighOp) (idx : Nat) (biasId? : Option ValueId)
    (cout : Nat) (ctx : String) : Except String (Array Float) :=
  match biasId? with
  | some biasId =>
    match findSoleProducerBefore g.nodes.toList idx biasId with
    | some biasNd =>
      match biasNd.op, biasNd.inputs.toList, biasNd.outputs.toList with
      | .core (.const bPay), [], [(_, _)] =>
        match bPay.toFloat64? with
        | some bv =>
          if bv.size != cout then
            throw s!"{ctx}: Conv bias length {bv.size} != Cout={cout}"
          else
            pure bv
        | none => throw s!"{ctx}: Conv bias must be float"
      | _, _, _ => throw s!"{ctx}: Conv bias must be constant"
    | none => throw s!"{ctx}: Conv bias must be constant"
  | none =>
    pure (Array.replicate cout 0.0)

/-- Single step folding a single-consumer `Conv + BatchNorm` in exact float64 by emitting fresh
    folded `[newWNode, newBNode]` constants directly before `bnIdx`, rewriting `bnIdx` in-place
    to `Conv(inXId, newWId, newBId)`, and running `dce`. -/
def fuseConvBatchNormStep (g : SSAGraph HighOp) : Except String (Option (SSAGraph HighOp)) :=
  findFirstNodeMatchExceptHigh (fun idx bnNd => do
    match bnNd.op, bnNd.inputs.toList, bnNd.outputs.toList with
    | .batchNorm eps, [xId, scaleId, bId, meanId, varId], [(_, bnOutTy)] =>
      if g.consumerCount xId == 1 then
        match findSoleProducerBefore g.nodes.toList idx xId with
        | some convNd =>
          match convNd.op, convNd.outputs.toList with
          | .core (.conv kh kw sh sw pads groups _ .none), [(_, convOutTy)] =>
            if convOutTy == bnOutTy then
              let parsed? : Option (ValueId × ValueId × Option ValueId) :=
                match convNd.inputs.toList with
                | [inXId, wId] => some (inXId, wId, none)
                | [inXId, wId, biasId] => some (inXId, wId, some biasId)
                | _ => none
              match parsed? with
              | none => pure none
              | some (inXId, wId, biasId?) =>
                match findSoleProducerBefore g.nodes.toList idx wId with
                | some wNd =>
                  match wNd.op, wNd.inputs.toList, wNd.outputs.toList with
                  | .core (.const wPay), [], [(_, wTy)] =>
                    match wPay with
                    | .f32 _ | .fp16 _ =>
                      let ctx := s!"node '{bnNd.name}' (Conv+BatchNormalization)"
                      if wTy.shape.size != 4 then
                        throw s!"{ctx}: Conv weight must be 4D, got {wTy.shape.toList}"
                      let cout := wTy.shape[0]!
                      let some wF64Orig := wPay.toFloat64?
                        | throw s!"{ctx}: Conv weight must be float"
                      if cout == 0 || wF64Orig.isEmpty || wF64Orig.size % cout != 0 then
                        throw s!"{ctx}: invalid Conv weight length {wF64Orig.size} for Cout={cout}"
                      let convBiasOrig ← readConvBiasBefore g idx biasId? cout ctx
                      let (_, scale) ← readBnConstBefore g idx scaleId ctx "scale"
                      let (_, bVec) ← readBnConstBefore g idx bId ctx "B"
                      let (_, mean) ← readBnConstBefore g idx meanId ctx "mean"
                      let (_, variance) ← readBnConstBefore g idx varId ctx "var"
                      let (factor, bnBiasShift) ← computeBNAffineF64 scale bVec mean variance eps cout ctx
                      let (wF64, convBias) := foldBNAffineWeights wF64Orig convBiasOrig factor bnBiasShift cout
                      let newWId := g.nextValueId
                      let newBId := newWId + 1
                      let newWNode : IRNode HighOp := {
                        name := s!"{convNd.name}_bn_w"
                        op := .core (.const (.f32 wF64))
                        inputs := #[]
                        outputs := #[(newWId, { shape := wTy.shape, dtype := .f32 })]
                      }
                      let newBNode : IRNode HighOp := {
                        name := s!"{convNd.name}_bn_b"
                        op := .core (.const (.f32 convBias))
                        inputs := #[]
                        outputs := #[(newBId, { shape := #[cout], dtype := .f32 })]
                      }
                      let g' := insertBeforeAndRewriteHigh g idx [newWNode, newBNode]
                        (.core (.conv kh kw sh sw pads groups true .none))
                        #[inXId, newWId, newBId] (some convNd.name)
                      pure (some (dce g'))
                    | .quant _ => pure none
                  | _, _, _ => pure none
                | none => pure none
            else pure none
          | _, _ => pure none
        | none => pure none
      else pure none
    | _, _, _ => pure none) 0 g.nodes.toList

/-- Fuel-bounded fixed-point loop for `Conv + BatchNorm` f64 folding. -/
def fuseConvBatchNormLoop (fuel : Nat) (g : SSAGraph HighOp) (acc : Nat) :
    Except String (SSAGraph HighOp × Nat) :=
  match fuel with
  | 0 => pure (g, acc)
  | fuel' + 1 => do
    match ← fuseConvBatchNormStep g with
    | some g' => fuseConvBatchNormLoop fuel' g' (acc + 1)
    | none => pure (g, acc)

/-- Single pass folding single-consumer `Conv + BatchNorm` in exact float64. -/
def fuseConvBatchNormPass (g : SSAGraph HighOp) : Except String (SSAGraph HighOp × Nat) :=
  fuseConvBatchNormLoop (g.nodes.size + 1) g 0

/-- Declarative rule: fold single-consumer `Conv(..., .none) + Gelu(.exact)` into
    `Conv(..., .lut .gelu)` in-place at the `Gelu` node (skipping quantized `dequantize` weights
    to respect M8A no-fused-LUT hardware legality). -/
private def ruleFuseConvGelu : RewriteRule HighOp where
  name := "high.fuse_conv_gelu"
  apply g :=
    findFirstNodeMatch (fun idx nd =>
      match nd.op, nd.inputs.toList, nd.outputs.toList with
      | .gelu .exact, [inId], [(_, geluOutTy)] =>
        if g.consumerCount inId == 1 then
          match findSoleProducerBefore g.nodes.toList idx inId with
          | some convNd =>
            match convNd.op, convNd.outputs.toList with
            | .core (.conv kh kw sh sw pads groups hasBias .none), [(_, convOutTy)] =>
              if convOutTy == geluOutTy && convNd.inputs.size >= 2 &&
                 !isDequantProducerHigh g convNd.inputs[1]! then
                some (rewriteNodeInPlace g idx
                  (.core (.conv kh kw sh sw pads groups hasBias (.lut .gelu)))
                  convNd.inputs (some convNd.name))
              else none
            | _, _ => none
          | none => none
        else none
      | _, _, _ => none) 0 g.nodes.toList

/-- Fold single-consumer `Conv + Gelu` → `CoreOp.conv` with fused `.lut .gelu` epilogue
    (skipping quantized `dequantize` weights to respect M8A no-fused-LUT hardware legality). -/
def fuseConvGeluPass (g : SSAGraph HighOp) : SSAGraph HighOp × Nat :=
  let (g', fused) := applyRewritesCounted (g.nodes.size + 1) [ruleFuseConvGelu] g
  (dce g', fused)

/-- Run all high-level fusions (`Conv + BatchNorm` f64 folding, `Conv + Gelu` epilogue fusion). -/
def highFuse (g : SSAGraph HighOp) : Except String (SSAGraph HighOp × Nat × Nat) := do
  let (g1, bnCnt) ← fuseConvBatchNormPass g
  let (g2, geluCnt) := fuseConvGeluPass g1
  pure (g2, bnCnt, geluCnt)

end Vane.IR
