module

public import Vane.IR.Rewrite
import Vane.IR.Passes.ViewSimplify

public section

namespace Vane.IR

open Vane.Float16
open Vane.Quant
open Vane.Conv
open Vane.Lut

-- ============================================================================
-- Pass 6: CoreOp Pattern Fusion (SiLU, Conv+Bias, Conv+Act, MatMul+Tr+Scale)
-- ============================================================================

/-- Pure structural lookup of the node in `nds` that defines `v`. -/
def findProducerNode? {Op : Type} : List (IRNode Op) → ValueId → Option (IRNode Op)
  | [], _ => none
  | nd :: rest, v =>
    if nd.outputs.any (fun o => o.1 == v) then some nd
    else findProducerNode? rest v

/-- Fuel-bounded check whether `v` may carry a quantized/palettized weight tensor
    (originating from `CoreOp.const (.quant _)` or `CoreOp.dequantize _`, possibly passed
    through view ops `.reshape`/`.transpose`/`.slice`/`.concat`). Fails closed (`true`) if
    fuel is exhausted. -/
def isQuantWeightCarrierCore : Nat → SSAGraph CoreOp → ValueId → Bool
  | 0, _, _ => true
  | fuel + 1, g, v =>
    match findProducerNode? g.nodes.toList v with
    | some nd =>
      match nd.op with
      | .const (.quant _) | .dequantize _ => true
      | .reshape _ | .transpose _ | .slice _ _ _ | .concat _ =>
        nd.inputs.any (isQuantWeightCarrierCore fuel g)
      | _ => false
    | none => false

/-- Helper for `ruleFuseSilu`: check whether `(sigId, xId)` matches `Sigmoid(xId) = sigId`
    with a single consumer and matching `TensorType` (`sigTy == outTy`), and if so rewrite node
    `idx` to `SiLU(xId)`. -/
def siluCheckSide (g : SSAGraph CoreOp) (idx : Nat) (outTy : TensorType)
    (sigId xId : ValueId) : Option (SSAGraph CoreOp) :=
  if g.consumerCount sigId == 1 then
    match findSoleProducerBefore g.nodes.toList idx sigId with
    | some pnd =>
      match pnd.op, pnd.inputs.toList, pnd.outputs.toList with
      | .lut (.lut .sigmoid), [inId], [(_, sigTy)] =>
        if inId == xId && sigTy == outTy then
          some (rewriteNodeInPlace g idx (.lut (.lut .silu)) #[xId])
        else none
      | _, _, _ => none
    | none => none
  else none

/-- Declarative rule: collapse single-consumer `Mul(x, Sigmoid(x))` / `Mul(Sigmoid(x), x)`
    (with matching `TensorType` between `Sigmoid(x)` and `Mul`) into `lut (.lut .silu)`. -/
def ruleFuseSilu : RewriteRule CoreOp where
  name := "core.fuse_silu"
  apply g :=
    findFirstNodeMatch (fun idx nd =>
      match nd.op, nd.inputs.toList, nd.outputs.toList with
      | .elemBinary .mul, [a, b], [(_, outTy)] =>
        match siluCheckSide g idx outTy b a with
        | some g' => some g'
        | none => siluCheckSide g idx outTy a b
      | _, _, _ => none) 0 g.nodes.toList

/-- 1. Collapse single-consumer `Mul(x, Sigmoid(x))` / `Mul(Sigmoid(x), x)` → `lut (.lut .silu)`. -/
def fuseSiluCore (g : SSAGraph CoreOp) : SSAGraph CoreOp :=
  dce (applyRewrites (g.nodes.size + 1) [ruleFuseSilu] g)

def isChannelBiasShapeCore (dims convOutShape : Array Nat) : Bool :=
  if convOutShape.size == 2 then
    let cout := convOutShape[1]!
    if cout == 0 then false
    else dims == #[cout] || dims == #[1, cout] || (cout == 1 && dims.isEmpty)
  else if convOutShape.size == 4 then
    let cout := convOutShape[1]!
    if cout == 0 then false
    else
      dims == #[1, cout, 1, 1] || dims == #[cout, 1, 1] ||
      (cout == 1 && (dims.isEmpty || dims == #[1] || dims == #[1, 1]))
  else
    false

/-- Insert `prefixNodes` immediately before index `idx` and rewrite node `idx` in-place with
    `newOp` and `newInputs` (optionally updating its debug name), preserving its output
    `ValueId`s and `TensorType`s. Returns `g` unchanged if `idx` is out of bounds. -/
def insertBeforeAndRewriteNode {Op : Type} (g : SSAGraph Op) (idx : Nat)
    (prefixNodes : List (IRNode Op))
    (newOp : Op) (newInputs : Array ValueId) (newName? : Option String := none) : SSAGraph Op :=
  match g.nodes[idx]? with
  | none => g
  | some nd =>
    let newNd : IRNode Op := {
      nd with
      name := newName?.getD nd.name
      op := newOp
      inputs := newInputs
    }
    let nodes' := g.nodes.toList.take idx ++ prefixNodes ++ [newNd] ++ g.nodes.toList.drop (idx + 1)
    { g with nodes := nodes'.toArray }

/-- Helper for `ruleFuseConvAddBias`: check whether `(convOutId, biasId)` matches a single-consumer
    bias-free `Conv(x, w)` added to a channel-bias constant `bPay` at `addOutTy`.
    If `bTy.shape == #[cout]`, rewrites the `Add` node in-place to `Conv(x, w, biasId)`;
    otherwise emits a fresh 1D `[cout]` constant directly before `idx` and rewrites `Add` in-place
    to `Conv(x, w, freshBiasId)` so downstream `CoreFp16Sem` / `--strict-verified` lowering receives
    canonical 1D bias tensors. -/
def convAddBiasCheckSide (g : SSAGraph CoreOp) (idx : Nat) (addOutTy : TensorType)
    (convOutId biasId : ValueId) : Option (SSAGraph CoreOp) :=
  if g.consumerCount convOutId == 1 then
    match findSoleProducerBefore g.nodes.toList idx convOutId,
          findSoleProducerBefore g.nodes.toList idx biasId with
    | some convNd, some biasNd =>
      match convNd.op, convNd.inputs.toList, convNd.outputs.toList,
            biasNd.op, biasNd.inputs.toList, biasNd.outputs.toList with
      | .conv kh kw sh sw pads groups false .none, [xId, wId], [(_, convOutTy)],
        .const bPay, [], [(_, bTy)] =>
        if convOutTy == addOutTy && isChannelBiasShapeCore bTy.shape convOutTy.shape &&
           bPay.toFloat64?.isSome then
          let cout := convOutTy.shape[1]!
          if bTy.shape == #[cout] then
            some (rewriteNodeInPlace g idx
              (.conv kh kw sh sw pads groups true .none)
              #[xId, wId, biasId] (some convNd.name))
          else
            let freshBiasId := g.nextValueId
            let bias1DNode : IRNode CoreOp := {
              name := s!"{convNd.name}_bias_1d"
              op := .const bPay
              inputs := #[]
              outputs := #[(freshBiasId, { shape := #[cout], dtype := bTy.dtype })]
            }
            some (insertBeforeAndRewriteNode g idx [bias1DNode]
              (.conv kh kw sh sw pads groups true .none)
              #[xId, wId, freshBiasId] (some convNd.name))
        else none
      | _, _, _, _, _, _ => none
    | _, _ => none
  else none

/-- Declarative rule: fold single-consumer bias-free `Conv(x, w) + Add(const channel bias)`
    into `Conv(x, w, bias)` in-place at the `Add` node (normalizing non-1D channel biases such
    as `[1, C, 1, 1]` to 1D `[C]`), leaving the unfused `Conv` dead for `dce`. -/
def ruleFuseConvAddBias : RewriteRule CoreOp where
  name := "core.fuse_conv_add_bias"
  apply g :=
    findFirstNodeMatch (fun idx nd =>
      match nd.op, nd.inputs.toList, nd.outputs.toList with
      | .elemBinary .add, [a, b], [(_, addOutTy)] =>
        match convAddBiasCheckSide g idx addOutTy a b with
        | some g' => some g'
        | none => convAddBiasCheckSide g idx addOutTy b a
      | _, _, _ => none) 0 g.nodes.toList

/-- 2. Fold single-consumer bias-free `Conv(x, w) + Add(const channel bias)` into `Conv(x, w, bias)`.
       Rejects non-channel spatial constants (e.g. `[1, 1, 2, 2]`) and 1D/2D W-broadcast constants
       on 4D Conv (e.g. `[Cout]` or `[1, Cout]`) so they are never misfolded. -/
def fuseConvAddBiasCore (g : SSAGraph CoreOp) : SSAGraph CoreOp :=
  dce (applyRewrites (g.nodes.size + 1) [ruleFuseConvAddBias] g)

/-- Map a fusible standalone `NeActSpec` (`.relu` or `.lut lspec`) to its corresponding
    `ConvActivation`; `.copy` is not fused into convolution. -/
def neActToConvAct : NeActSpec → Option ConvActivation
  | .relu => some .relu
  | .lut lspec => some (.lut lspec)
  | .copy => none

/-- Check whether a convolution node's weight operand (`inputs[1]?`) may carry a quantized/palettized
    weight tensor (originating from `.const (.quant _)` or `.dequantize _`, including through views). -/
def isConvQuantWeightCore (g : SSAGraph CoreOp) (convNd : IRNode CoreOp) : Bool :=
  match convNd.inputs[1]? with
  | some wId => isQuantWeightCarrierCore (g.nodes.size + 1) g wId
  | none => false

/-- Check whether `v` is directly produced by a palette `const (.quant q)` or `dequantize (.pal _)`. -/
def isDirectPalWeightCore (g : SSAGraph CoreOp) (v : ValueId) : Bool :=
  match findProducerNode? g.nodes.toList v with
  | some nd =>
    match nd.op with
    | .const (.quant q) => q.format.isPalette
    | .dequantize fmt => fmt.isPalette
    | _ => false
  | none => false

/-- Check whether `convAct` is legal to fuse onto `convNd`:
    - FP16 weights (`!isConvQuantWeightCore`): any `ConvActivation` (`.relu` or any `.lut lspec`).
    - Direct palette weights (`isDirectPalWeightCore`): `.relu` or any unshifted LUT
      (`quantFormatSupportsLut (.pal 4) lspec`).
    - Scaled-integer or view-carried quantized weights: `.relu` or any unscaled & unshifted LUT
      (`quantFormatSupportsLut .int8 lspec`). -/
def isConvActQuantLegalCore (g : SSAGraph CoreOp) (convNd : IRNode CoreOp)
    (convAct : ConvActivation) : Bool :=
  if !isConvQuantWeightCore g convNd then
    true
  else match convAct with
  | .none | .relu => true
  | .lut lspec =>
    let isPal := match convNd.inputs[1]? with
      | some wId => isDirectPalWeightCore g wId
      | none => false
    if isPal then quantFormatSupportsLut (.pal 4) lspec
    else quantFormatSupportsLut .int8 lspec

/-- Declarative rule: fuse single-consumer `Conv(..., act = .none) -> lut (.relu | .lut lspec)`
    (with matching output type and M8A quantized/palettized LUT legality guard) in-place at the
    activation node, leaving the original unfused `Conv` dead for `dce`. -/
def ruleFuseConvAct : RewriteRule CoreOp where
  name := "core.fuse_conv_act"
  apply g :=
    findFirstNodeMatch (fun idx nd =>
      match nd.op, nd.inputs.toList, nd.outputs.toList with
      | .lut neAct, [inId], [(_, actOutTy)] =>
        match neActToConvAct neAct with
        | some convAct =>
          if g.consumerCount inId == 1 then
            match findSoleProducerBefore g.nodes.toList idx inId with
            | some convNd =>
              match convNd.op, convNd.outputs.toList with
              | .conv kh kw sh sw pads groups hasBias .none, [(_, convOutTy)] =>
                if convOutTy == actOutTy && isConvActQuantLegalCore g convNd convAct then
                  some (rewriteNodeInPlace g idx
                    (.conv kh kw sh sw pads groups hasBias convAct)
                    convNd.inputs (some convNd.name))
                else none
              | _, _ => none
            | none => none
          else none
        | none => none
      | _, _, _ => none) 0 g.nodes.toList

/-- 3. Fuse single-consumer `Conv + ReLU/LUT` epilogue (respecting M8A quantized/palettized LUT
       legality: palette supports any unshifted LUT, scaled integer supports any unscaled unshifted LUT). -/
def fuseConvActCore (g : SSAGraph CoreOp) : SSAGraph CoreOp × Nat :=
  let (g', fused) := applyRewritesCounted (g.nodes.size + 1) [ruleFuseConvAct] g
  (dce g', fused)

/-- Pure list-index search with `Except String`: find the first node index where `f i nd`
    returns `.ok (some y)`, propagating any `.error`. -/
def findFirstNodeMatchExcept {Op β : Type} (f : Nat → IRNode Op → Except String (Option β))
    (idx : Nat) : List (IRNode Op) → Except String (Option β)
  | [] => .ok none
  | nd :: rest => do
    match ← f idx nd with
    | some y => pure (some y)
    | none => findFirstNodeMatchExcept f (idx + 1) rest

/-- Predicate checking whether a `Transpose(perm)` on a `MatMul` operand with shapes
    `(aShape, bShape)` and existing flags `(trA, trB)` is eligible to fold into `MatMul`. -/
def isValidMatmulTrPerm (aShape bShape perm : Array Nat) (trA trB : Bool) : Bool :=
  let is4DTrue := aShape.size == 4 && bShape.size == 4 && (aShape[2]! > 1 || bShape[2]! > 1)
  if aShape.size == 3 && bShape.size == 3 then
    perm == #[0, 2, 1]
  else if is4DTrue then
    perm == #[0, 1, 3, 2]
  else if aShape.size == 4 && bShape.size == 4 then
    let isMultiHeadStacked := !trA && !trB && aShape[3]! > 0 &&
      bShape[1]! > aShape[3]! && bShape[1]! % aShape[3]! == 0
    !isMultiHeadStacked && perm == #[0, 3, 2, 1]
  else
    false

/-- Check whether one operand of `MatMul` at index `idx` can fold a single-consumer `Transpose`
    produced before `idx`. Preserves the exact K-mismatch rejection error for `[0, 3, 2, 1]` on
    true 4D `MatMul`. -/
def matmulCheckTransposeSide (g : SSAGraph CoreOp) (idx : Nat) (ndName : String)
    (trA trB : Bool) (aTy bTy : TensorType)
    (isLHS : Bool) (inpId : ValueId) : Except String (Option ValueId) := do
  let alreadyTr := if isLHS then trA else trB
  if alreadyTr || g.consumerCount inpId != 1 then
    pure none
  else
    match findSoleProducerBefore g.nodes.toList idx inpId with
    | some trNd =>
      match trNd.op, trNd.inputs.toList, trNd.outputs.toList with
      | .transpose perm, [origInId], [(_, _)] =>
        if isValidMatmulTrPerm aTy.shape bTy.shape perm trA trB then
          pure (some origInId)
        else
          let is4DTrue := aTy.shape.size == 4 && bTy.shape.size == 4 &&
                          (aTy.shape[2]! > 1 || bTy.shape[2]! > 1)
          if is4DTrue && perm == #[0, 3, 2, 1] then
            let side := if isLHS then "LHS" else "RHS"
            let myTy := if isLHS then aTy else bTy
            let otherTy := if isLHS then bTy else aTy
            let kMismatch :=
              if isLHS then myTy.shape[3]! != otherTy.shape[2]!
              else otherTy.shape[3]! != myTy.shape[2]!
            if kMismatch then
              throw s!"node '{ndName}' (MatMul): 4D MatMul {side} folded Transpose perm {perm.toList} != required [0, 1, 3, 2]"
            else
              pure none
          else
            pure none
      | _, _, _ => pure none
    | none => pure none

/-- Single step of `MatMul + Transpose` fusion (folds one LHS or RHS transpose and runs `dce`). -/
def fuseMatmulTransposeStep (g : SSAGraph CoreOp) : Except String (Option (SSAGraph CoreOp)) :=
  findFirstNodeMatchExcept (fun idx nd => do
    match nd.op, nd.inputs.toList, nd.outputs.toList with
    | .matmul trA trB scaleBits, [aId, bId], [(_, _)] =>
      match g.valueType? aId, g.valueType? bId with
      | some aTy, some bTy =>
        match ← matmulCheckTransposeSide g idx nd.name trA trB aTy bTy true aId with
        | some newA =>
          pure (some (dce (rewriteNodeInPlace g idx (.matmul true trB scaleBits) #[newA, bId])))
        | none =>
          match ← matmulCheckTransposeSide g idx nd.name trA trB aTy bTy false bId with
          | some newB =>
            pure (some (dce (rewriteNodeInPlace g idx (.matmul trA true scaleBits) #[aId, newB])))
          | none => pure none
      | _, _ => pure none
    | _, _, _ => pure none) 0 g.nodes.toList

/-- Fuel-bounded fixed-point loop for `MatMul + Transpose` fusion. -/
def fuseMatmulTransposeLoop (fuel : Nat) (g : SSAGraph CoreOp) (acc : Nat) :
    Except String (SSAGraph CoreOp × Nat) :=
  match fuel with
  | 0 => pure (g, acc)
  | fuel' + 1 => do
    match ← fuseMatmulTransposeStep g with
    | some g' => fuseMatmulTransposeLoop fuel' g' (acc + 1)
    | none => pure (g, acc)

/-- Check whether a single-consumer 4D `[0, 1, 3, 2]` `Transpose` feeding one side of a
    4D `MatMul` satisfies the exact proven bit-exact bounds of `GraphBitExactMatmul4D`
    (`m > 1 ∧ k ≤ 128` for LHS; `k > 1 ∧ n ≤ 128` for RHS; matching `[1, h, _, _]` shapes). -/
def matmulCheckTransposeBitExactSide (g : SSAGraph CoreOp) (idx : Nat)
    (trA trB : Bool) (aTy bTy outTy : TensorType)
    (isLHS : Bool) (inpId : ValueId) : Option ValueId :=
  let alreadyTr := if isLHS then trA else trB
  if alreadyTr || g.consumerCount inpId != 1 then
    none
  else
    match findSoleProducerBefore g.nodes.toList idx inpId with
    | some trNd =>
      match trNd.op, trNd.inputs.toList, trNd.outputs.toList with
      | .transpose perm, [origInId], [(_, _)] =>
        if perm == #[0, 1, 3, 2] then
          match g.valueType? origInId with
          | some origTy =>
            if isLHS then
              match origTy.shape.toList, aTy.shape.toList, bTy.shape.toList, outTy.shape.toList with
              | [1, hO, kO, mO], [1, hA, mA, kA], [1, hB, b2, b3], [1, hY, mY, nY] =>
                let bMatch := if trB then b2 == nY && b3 == kA else b2 == kA && b3 == nY
                if hO == hA && hB == hA && hY == hA &&
                   mO == mA && kO == kA && mY == mA &&
                   bMatch && mA > 1 && kA ≤ 128 then
                  some origInId
                else none
              | _, _, _, _ => none
            else
              match aTy.shape.toList, origTy.shape.toList, bTy.shape.toList, outTy.shape.toList with
              | [1, hA, a2, a3], [1, hO, nO, kO], [1, hB, kB, nB], [1, hY, mY, nY] =>
                let aMatch := if trA then a2 == kB && a3 == mY else a2 == mY && a3 == kB
                if hA == hB && hO == hB && hY == hB &&
                   nO == nB && kO == kB && nY == nB &&
                   aMatch && kB > 1 && nB ≤ 128 then
                  some origInId
                else none
              | _, _, _, _ => none
          | none => none
        else none
      | _, _, _ => none
    | none => none

/-- Single unconditionally bit-exact 4D `MatMul + Transpose` fusion step, guarded per node by the
    exact `GraphBitExactMatmul4D` shape and tile bounds (`m > 1 ∧ k ≤ 128` for LHS;
    `k > 1 ∧ n ≤ 128` for RHS; `perm = #[0, 1, 3, 2]`), followed by `dce`. -/
def fuseMatmulTransposeBitExactStep (g : SSAGraph CoreOp) : Option (SSAGraph CoreOp) :=
  findFirstNodeMatch (fun idx nd =>
    match nd.op, nd.inputs.toList, nd.outputs.toList with
    | .matmul trA trB scaleBits, [aId, bId], [(_, outTy)] =>
      match g.valueType? aId, g.valueType? bId with
      | some aTy, some bTy =>
        match matmulCheckTransposeBitExactSide g idx trA trB aTy bTy outTy true aId with
        | some newA =>
          some (dce (rewriteNodeInPlace g idx (.matmul true trB scaleBits) #[newA, bId]))
        | none =>
          match matmulCheckTransposeBitExactSide g idx trA trB aTy bTy outTy false bId with
          | some newB =>
            some (dce (rewriteNodeInPlace g idx (.matmul trA true scaleBits) #[aId, newB]))
          | none => none
      | _, _ => none
    | _, _, _ => none) 0 g.nodes.toList

/-- Fuel-bounded fixed-point loop for unconditionally bit-exact 4D `MatMul + Transpose` fusion. -/
def fuseMatmulTransposeBitExactLoop (fuel : Nat) (g : SSAGraph CoreOp) (acc : Nat) :
    SSAGraph CoreOp × Nat :=
  match fuel with
  | 0 => (g, acc)
  | fuel' + 1 =>
    match fuseMatmulTransposeBitExactStep g with
    | some g' => fuseMatmulTransposeBitExactLoop fuel' g' (acc + 1)
    | none => (g, acc)

/-- Compute folded fp16 `MatMul` scale bits from `oldScaleBits` and a scalar `Mul`/`Div` operand.
    Throws on scalar division by zero; returns `none` if the product/quotient underflows or overflows fp16. -/
def computeFoldedScale (scName : String) (oldScaleBits : UInt16) (scVal : Float) (isDiv : Bool) :
    Except String (Option UInt16) := do
  if isDiv && scVal == 0.0 then
    throw s!"node '{scName}' (MatMul+Div): scalar division by zero"
  let oldScale := f16ToFloat oldScaleBits
  let newScale := if isDiv then oldScale / scVal else oldScale * scVal
  let newBits := floatToF16CanonicalZero newScale
  if !newScale.isNaN && !newScale.isInf && f16IsFinite newBits && (newBits &&& 0x7fff) != 0 then
    pure (some newBits)
  else
    pure none

/-- Helper for `fuseMatmulScaleStep`: check whether `(mmId, cId)` matches a single-consumer
    `MatMul` multiplied by a 1-element constant at `scOutTy`. -/
def matmulScaleMulCheckSide (g : SSAGraph CoreOp) (idx : Nat) (scName : String)
    (scOutTy : TensorType) (mmId cId : ValueId) : Except String (Option (SSAGraph CoreOp)) := do
  if g.consumerCount mmId == 1 then
    match findSoleProducerBefore g.nodes.toList idx mmId,
          findSoleProducerBefore g.nodes.toList idx cId with
    | some mmNd, some cNd =>
      match mmNd.op, mmNd.inputs.toList, mmNd.outputs.toList,
            cNd.op, cNd.inputs.toList, cNd.outputs.toList with
      | .matmul trA trB oldBits, [aId, bId], [(_, mmOutTy)],
        .const cPay, [], [(_, cTy)] =>
        if cTy.numElems == 1 then
          match cPay.toFloat64? with
          | some vs =>
            if mmOutTy == scOutTy && vs.size == 1 then
              match ← computeFoldedScale scName oldBits vs[0]! false with
              | some newBits =>
                pure (some (dce (rewriteNodeInPlace g idx
                  (.matmul trA trB newBits) #[aId, bId] (some mmNd.name))))
              | none => pure none
            else pure none
          | none => pure none
        else pure none
      | _, _, _, _, _, _ => pure none
    | _, _ => pure none
  else pure none

/-- Single step of post-`MatMul` scalar `Mul`/`Div` folding (rewrites the scaling node in-place
    to `CoreOp.matmul` with folded `scaleBits` and runs `dce`). -/
def fuseMatmulScaleStep (g : SSAGraph CoreOp) : Except String (Option (SSAGraph CoreOp)) :=
  findFirstNodeMatchExcept (fun idx nd => do
    match nd.op, nd.inputs.toList, nd.outputs.toList with
    | .elemUnary (.scalarMul scBits), [mmId], [(_, scOutTy)] =>
      if g.consumerCount mmId == 1 then
        match findSoleProducerBefore g.nodes.toList idx mmId with
        | some mmNd =>
          match mmNd.op, mmNd.inputs.toList, mmNd.outputs.toList with
          | .matmul trA trB oldBits, [aId, bId], [(_, mmOutTy)] =>
            if mmOutTy == scOutTy then
              match ← computeFoldedScale nd.name oldBits (f16ToFloat scBits) false with
              | some newBits =>
                pure (some (dce (rewriteNodeInPlace g idx
                  (.matmul trA trB newBits) #[aId, bId] (some mmNd.name))))
              | none => pure none
            else pure none
          | _, _, _ => pure none
        | none => pure none
      else pure none
    | .elemUnary (.scalarDiv scBits), [mmId], [(_, scOutTy)] =>
      if g.consumerCount mmId == 1 then
        match findSoleProducerBefore g.nodes.toList idx mmId with
        | some mmNd =>
          match mmNd.op, mmNd.inputs.toList, mmNd.outputs.toList with
          | .matmul trA trB oldBits, [aId, bId], [(_, mmOutTy)] =>
            if mmOutTy == scOutTy then
              match ← computeFoldedScale nd.name oldBits (f16ToFloat scBits) true with
              | some newBits =>
                pure (some (dce (rewriteNodeInPlace g idx
                  (.matmul trA trB newBits) #[aId, bId] (some mmNd.name))))
              | none => pure none
            else pure none
          | _, _, _ => pure none
        | none => pure none
      else pure none
    | .elemBinary .div, [mmId, cId], [(_, scOutTy)] =>
      if g.consumerCount mmId == 1 then
        match findSoleProducerBefore g.nodes.toList idx mmId,
              findSoleProducerBefore g.nodes.toList idx cId with
        | some mmNd, some cNd =>
          match mmNd.op, mmNd.inputs.toList, mmNd.outputs.toList,
                cNd.op, cNd.inputs.toList, cNd.outputs.toList with
          | .matmul trA trB oldBits, [aId, bId], [(_, mmOutTy)],
            .const cPay, [], [(_, cTy)] =>
            if cTy.numElems == 1 then
              match cPay.toFloat64? with
              | some vs =>
                if mmOutTy == scOutTy && vs.size == 1 then
                  match ← computeFoldedScale nd.name oldBits vs[0]! true with
                  | some newBits =>
                    pure (some (dce (rewriteNodeInPlace g idx
                      (.matmul trA trB newBits) #[aId, bId] (some mmNd.name))))
                  | none => pure none
                else pure none
              | none => pure none
            else pure none
          | _, _, _, _, _, _ => pure none
        | _, _ => pure none
      else pure none
    | .elemBinary .mul, [aId, bId], [(_, scOutTy)] =>
      match ← matmulScaleMulCheckSide g idx nd.name scOutTy aId bId with
      | some g' => pure (some g')
      | none => matmulScaleMulCheckSide g idx nd.name scOutTy bId aId
    | _, _, _ => pure none) 0 g.nodes.toList

/-- Fuel-bounded fixed-point loop for post-`MatMul` scalar `Mul`/`Div` folding. -/
def fuseMatmulScaleLoop (fuel : Nat) (g : SSAGraph CoreOp) (acc : Nat) :
    Except String (SSAGraph CoreOp × Nat) :=
  match fuel with
  | 0 => pure (g, acc)
  | fuel' + 1 => do
    match ← fuseMatmulScaleStep g with
    | some g' => fuseMatmulScaleLoop fuel' g' (acc + 1)
    | none => pure (g, acc)

/-- 4. Fuse single-consumer validated `Transpose` inputs and post-`MatMul` scalar `Mul`/`Div`
       into `CoreOp.matmul`. -/
def fuseMatmulCore (g : SSAGraph CoreOp) : Except String (SSAGraph CoreOp × Nat) := do
  let (g1, folded1) ← fuseMatmulTransposeLoop (g.nodes.size + 1) g 0
  fuseMatmulScaleLoop (g1.nodes.size + 1) g1 folded1

/-- Run all CoreOp fusions: SiLU collapse, Conv+Bias fold, Conv+ReLU/LUT fusion,
    and MatMul+Transpose+Scale fusion. -/
def coreFuse (g : SSAGraph CoreOp) : Except String (SSAGraph CoreOp × Nat × Nat) := do
  let g1 := fuseSiluCore g
  let g2 := fuseConvAddBiasCore g1
  let (g3, actCnt) := fuseConvActCore g2
  let (g4, mmCnt) ← fuseMatmulCore g3
  pure (g4, actCnt, mmCnt)

end Vane.IR
