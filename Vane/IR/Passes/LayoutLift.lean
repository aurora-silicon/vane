module

public import Vane.IR.Semantics
public import Vane.IR.Passes.DCE

@[expose] public section

/-!
# Selective Channels-First Layout Lifting Pass (`Vane.IR.Passes.LayoutLift`)

Pure zero-`Float`, structurally total CoreIR pass that selectively lifts static-weight
3D linear projections `CoreOp.matmul false false 0x3c00` (`[1, S, D] × const [1, D, F] → [1, S, F]`)
into bit-exact 0-ULP channels-first `1×1` convolutions
(`CoreOp.conv 1 1 1 1 #[0,0,0,0] 1 false .none` over `[1, D, 1, S]`), while tracking
channels-first twin values across commuting elementwise unary, LUT, binary, and transpose
operations so intermediate transposes cancel automatically via `dce`.
-/

namespace Vane.IR

-- ============================================================================
-- 1. Pure O(1) ValueId Maps & Linear-Time FP16 Byte Transpose
-- ============================================================================

/-- O(1) total lookup in a dense `ValueId`-indexed `Array (Option α)`. -/
def vidMapGet {α : Type} (m : Array (Option α)) (v : ValueId) : Option α :=
  if h : v < m.size then m[v] else none

/-- O(1) in-bounds update in a dense `ValueId`-indexed `Array (Option α)`. -/
def vidMapSet {α : Type} (m : Array (Option α)) (v : ValueId) (x : α) : Array (Option α) :=
  m.setIfInBounds v (some x)

/-- O(1) total lookup in a dense `ValueId`-indexed `Array Bool`. -/
def vidFlagGet (m : Array Bool) (v : ValueId) : Bool :=
  if h : v < m.size then m[v] else false

/-- O(1) in-bounds flag set in a dense `ValueId`-indexed `Array Bool`. -/
def vidFlagSet (m : Array Bool) (v : ValueId) : Array Bool :=
  m.setIfInBounds v true

/-- Strict upper bound on all defined `ValueId`s in `g` (inputs and node outputs). -/
def maxVidInGraph (g : SSAGraph CoreOp) : Nat :=
  let m0 := g.inputs.foldl (fun acc e => max acc (e.1 + 1)) 0
  g.nodes.foldl (fun acc nd =>
    nd.outputs.foldl (fun acc2 o => max acc2 (o.1 + 1)) acc) m0

/-- Linear-time exact 2D FP16 byte transpose: `[rows, cols] → [cols, rows]`
    (`out[co, ci] = in[ci, co]`, using O(1) `ByteArray.get!`). -/
def transposeFp162D (bs : ByteArray) (rows cols : Nat) : ByteArray :=
  if rows == 0 || cols == 0 || bs.size != 2 * (rows * cols) then
    ByteArray.empty
  else
    ByteArray.mk (Array.ofFn (n := 2 * (cols * rows)) fun bIdx =>
      let elemIdx := bIdx.val / 2
      let byteOff := bIdx.val % 2
      let c := elemIdx / rows
      let r := elemIdx % rows
      bs.get! (2 * (r * cols + c) + byteOff))

-- ============================================================================
-- 2. Chunked 4D `[1, C, 1, W] ↔ [1, W, 1, C]` Transpose Helpers (T-mode ≤ 128)
-- ============================================================================

/-- Build chunked axis-1 `.slice` + `.transpose #[0, 3, 2, 1]` nodes covering `[off, c)`
    in chunks of size `≤ 128` (non-final chunks have size `128`, keeping W-concat offsets
    32-element / 64-byte aligned). -/
def emitChunkedTransposeC4DChunksCore (baseName : String) (inVid : ValueId) (c w : Nat) :
    Nat → Nat → Nat → Nat × List ValueId × List (IRNode CoreOp)
  | 0, _, nextVid => (nextVid, [], [])
  | fuel + 1, off, nextVid =>
    if off >= c then (nextVid, [], [])
    else
      let chunk := min 128 (c - off)
      let slVid := nextVid
      let trVid := nextVid + 1
      let slNode : IRNode CoreOp := {
        name := s!"{baseName}_csl_{off}"
        op := .slice #[0, off, 0, 0] #[1, off + chunk, 1, w] #[1, 1, 1, 1]
        inputs := #[inVid]
        outputs := #[(slVid, { shape := #[1, chunk, 1, w], dtype := .fp16 })]
      }
      let trNode : IRNode CoreOp := {
        name := s!"{baseName}_ctr_{off}"
        op := .transpose #[0, 3, 2, 1]
        inputs := #[slVid]
        outputs := #[(trVid, { shape := #[1, w, 1, chunk], dtype := .fp16 })]
      }
      let (nv', vidsRest, ndsRest) :=
        emitChunkedTransposeC4DChunksCore baseName inVid c w fuel (off + chunk) (nextVid + 2)
      (nv', trVid :: vidsRest, slNode :: trNode :: ndsRest)

/-- Emit a 4D `[1, c, 1, w] → [1, w, 1, c]` transpose (`perm = #[0, 3, 2, 1]`),
    chunking axis 1 into `≤ 128`-channel slices + `.concat 3` when `c > 128`. -/
def emitChunkedTransposeC4DCore (baseName : String) (inVid : ValueId) (c w nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  if c <= 128 then
    let outVid := nextVid
    let trNode : IRNode CoreOp := {
      name := baseName
      op := .transpose #[0, 3, 2, 1]
      inputs := #[inVid]
      outputs := #[(outVid, { shape := #[1, w, 1, c], dtype := .fp16 })]
    }
    (nextVid + 1, outVid, [trNode])
  else
    let (nv1, chunkVids, chunkNds) :=
      emitChunkedTransposeC4DChunksCore baseName inVid c w c 0 nextVid
    let outVid := nv1
    let catNode : IRNode CoreOp := {
      name := baseName
      op := .concat 3
      inputs := chunkVids.toArray
      outputs := #[(outVid, { shape := #[1, w, 1, c], dtype := .fp16 })]
    }
    (nv1 + 1, outVid, chunkNds ++ [catNode])

/-- Convert a 3D `[1, s, d]` value into its 4D channels-first `[1, d, 1, s]` layout via
    zero-copy `.reshape #[1, s, 1, d]` followed by `emitChunkedTransposeC4DCore`. -/
def emit3DToCF (baseName : String) (inVid : ValueId) (s d nextVid : Nat) :
    Nat × ValueId × List (IRNode CoreOp) :=
  let v4d := nextVid
  let rNode : IRNode CoreOp := {
    name := s!"{baseName}_in4d"
    op := .reshape #[1, s, 1, d]
    inputs := #[inVid]
    outputs := #[(v4d, { shape := #[1, s, 1, d], dtype := .fp16 })]
  }
  let (nv1, vCF, trNds) := emitChunkedTransposeC4DCore s!"{baseName}_intr" v4d s d (nextVid + 1)
  (nv1, vCF, rNode :: trNds)

/-- Convert a 4D channels-first `[1, f, 1, s]` value back to 3D `[1, s, f]`, writing the
    final output to `outVid` (reusing the original SSA `ValueId`). -/
def emitCFTo3D (baseName : String) (inCFVid : ValueId) (f s outVid nextVid : Nat) :
    Nat × List (IRNode CoreOp) :=
  let (nv1, vTr, trNds) := emitChunkedTransposeC4DCore s!"{baseName}_outtr" inCFVid f s nextVid
  let rNode : IRNode CoreOp := {
    name := baseName
    op := .reshape #[1, s, f]
    inputs := #[vTr]
    outputs := #[(outVid, { shape := #[1, s, f], dtype := .fp16 })]
  }
  (nv1, trNds ++ [rNode])

-- ============================================================================
-- 3. Static FP16 Constant Tracking & Pattern Classifiers
-- ============================================================================

/-- Known static FP16 tensor metadata tracked across `.const`, axis-1 `.concat`, and
    single-row `.slice` materializations. -/
structure StaticFp16Info where
  shape : Array Nat
  bytes : ByteArray
  deriving BEq, Inhabited

/-- Classification of a static FP16 constant broadcast against a `[1, s, d]` tensor
    when lifted to channels-first `[1, d, 1, s]`. -/
inductive BinaryConstCFKind where
  | scalar
  | channel
  | full
  deriving BEq, DecidableEq, Inhabited

/-- Record `nd.outputs` in `tyMap`. -/
def recordNodeTypes (tyMap : Array (Option TensorType)) : List (ValueId × TensorType) →
    Array (Option TensorType)
  | [] => tyMap
  | (v, ty) :: rest => recordNodeTypes (vidMapSet tyMap v ty) rest

/-- Record graph inputs in `tyMap`. -/
def initInputTypes (maxId : Nat) : List (ValueId × String × TensorType) → Array (Option TensorType)
  | [] => Array.replicate maxId none
  | (v, _, ty) :: rest => vidMapSet (initInputTypes maxId rest) v ty

/-- Update `staticMap` after observing node `nd` (handles `.const (.fp16 _)`, two-input
    axis-1 `.concat` of `[1, r0, f]` and `[1, r1, f]`, and `[0,0,0]..[1,1,f]` `.slice`
    of `[1, 2, f]`). -/
def updateStaticMap (staticMap : Array (Option StaticFp16Info)) (nd : IRNode CoreOp) :
    Array (Option StaticFp16Info) :=
  match nd.op, nd.inputs.toList, nd.outputs.toList with
  | .const (.fp16 bs), [], [(outId, outTy)] =>
    if outTy.dtype == .fp16 && outTy.hasPositiveDims && bs.size == 2 * shapeProd outTy.shape.toList then
      vidMapSet staticMap outId { shape := outTy.shape, bytes := bs }
    else staticMap
  | .concat 1, [c0, c1], [(outId, outTy)] =>
    match vidMapGet staticMap c0, vidMapGet staticMap c1 with
    | some i0, some i1 =>
      match i0.shape.toList, i1.shape.toList, outTy.shape.toList with
      | [1, r0, f0], [1, r1, f1], [1, rO, fO] =>
        if outTy.dtype == .fp16 && r0 > 0 && r1 > 0 && f0 > 0 &&
           f0 == f1 && fO == f0 && rO == r0 + r1 &&
           i0.bytes.size == 2 * (r0 * f0) && i1.bytes.size == 2 * (r1 * f1) then
          vidMapSet staticMap outId { shape := #[1, rO, fO], bytes := i0.bytes ++ i1.bytes }
        else staticMap
      | _, _, _ => staticMap
    | _, _ => staticMap
  | .slice beg en st, [srcId], [(outId, outTy)] =>
    match vidMapGet staticMap srcId with
    | some srcInfo =>
      match srcInfo.shape.toList, outTy.shape.toList with
      | [1, 2, fS], [1, 1, fO] =>
        if outTy.dtype == .fp16 && fS > 0 && fO == fS &&
           beg == #[0, 0, 0] && en == #[1, 1, fS] && st == #[1, 1, 1] &&
           srcInfo.bytes.size == 2 * (2 * fS) then
          vidMapSet staticMap outId { shape := #[1, 1, fS], bytes := srcInfo.bytes.extract 0 (2 * fS) }
        else staticMap
      | _, _ => staticMap
    | none => staticMap
  | _, _, _ => staticMap

/-- Match a static-weight 3D `CoreOp.matmul false false 0x3c00` eligible for channels-first
    `1×1` Conv lifting: runtime `A : [1, S, D]` (`S ≥ 1, D ≥ 1`), static FP16
    `B : [1, D, F]` (`F ≥ 1`), output `[1, S, F]`. -/
def matchLiftableMatmul (tyMap : Array (Option TensorType))
    (staticMap : Array (Option StaticFp16Info)) (nd : IRNode CoreOp) :
    Option (ValueId × ValueId × Nat × Nat × Nat × ByteArray) :=
  match nd.op, nd.inputs.toList, nd.outputs.toList with
  | .matmul false false 0x3c00, [aId, bId], [(outId, outTy)] =>
    if outTy.dtype != .fp16 then none
    else if (vidMapGet staticMap aId).isSome then none
    else match vidMapGet tyMap aId, vidMapGet staticMap bId with
      | some aTy, some bInfo =>
        if aTy.dtype != .fp16 then none
        else match aTy.shape.toList, bInfo.shape.toList, outTy.shape.toList with
          | [1, s, d], [1, dB, f], [1, sO, fO] =>
            if s > 0 && d > 0 && f > 0 && dB == d && sO == s && fO == f &&
               bInfo.bytes.size == 2 * (d * f) then
              some (aId, outId, s, d, f, bInfo.bytes)
            else none
          | _, _, _ => none
      | _, _ => none
  | _, _, _ => none

/-- Classify a static FP16 constant `cInfo` broadcast with a `[1, s, d]` tensor and return
    its channels-first `(kind, shape4D, bytes4D)` representation. -/
def classifyBinaryConstCF (s d : Nat) (cInfo : StaticFp16Info) :
    Option (BinaryConstCFKind × Array Nat × ByteArray) :=
  if s == 0 || d == 0 then none
  else match cInfo.shape.toList with
    | [] | [1] | [1, 1] | [1, 1, 1] =>
      if cInfo.bytes.size == 2 then
        some (.scalar, #[1, 1, 1, 1], cInfo.bytes)
      else none
    | [d'] | [1, d'] | [1, 1, d'] =>
      if d' == d && cInfo.bytes.size == 2 * d then
        some (.channel, #[1, d, 1, 1], cInfo.bytes)
      else none
    | [1, s', d'] =>
      if s' == s && d' == d && cInfo.bytes.size == 2 * (s * d) then
        some (.full, #[1, d, 1, s], transposeFp162D cInfo.bytes s d)
      else none
    | _ => none

-- ============================================================================
-- 4. Backward Liveness Analysis (`buildWantsCF`)
-- ============================================================================

/-- Forward pre-scan collecting `(tyMap, staticMap)` over a node list. -/
def scanTypesAndStatics (tyMap : Array (Option TensorType))
    (staticMap : Array (Option StaticFp16Info)) :
    List (IRNode CoreOp) → Array (Option TensorType) × Array (Option StaticFp16Info)
  | [] => (tyMap, staticMap)
  | nd :: rest =>
    let tyMap' := recordNodeTypes tyMap nd.outputs.toList
    let staticMap' := updateStaticMap staticMap nd
    scanTypesAndStatics tyMap' staticMap' rest

/-- Backward propagation of `wantsCF` flags over reversed nodes so channels-first twins
    are emitted only for values that reach a liftable `MatMul` consumer. -/
def propagateWantsCFBack (tyMap : Array (Option TensorType))
    (staticMap : Array (Option StaticFp16Info)) (wants : Array Bool) :
    List (IRNode CoreOp) → Array Bool
  | [] => wants
  | nd :: rest =>
    let wants' :=
      match matchLiftableMatmul tyMap staticMap nd with
      | some (aId, _, _, _, _, _) => vidFlagSet wants aId
      | none =>
        match nd.op, nd.inputs.toList, nd.outputs.toList with
        | .elemUnary _, [inId], [(outId, outTy)]
        | .lut _, [inId], [(outId, outTy)] =>
          if vidFlagGet wants outId && outTy.dtype == .fp16 && outTy.shape.size == 3 &&
             outTy.shape[0]! == 1 then
            vidFlagSet wants inId
          else wants
        | .elemBinary _, [aId, bId], [(outId, outTy)] =>
          if vidFlagGet wants outId && outTy.dtype == .fp16 then
            match outTy.shape.toList with
            | [1, s, d] =>
              if s > 0 && d > 0 then
                match vidMapGet staticMap bId with
                | some bInfo =>
                  if (classifyBinaryConstCF s d bInfo).isSome then vidFlagSet wants aId
                  else wants
                | none =>
                  match vidMapGet staticMap aId with
                  | some aInfo =>
                    if (classifyBinaryConstCF s d aInfo).isSome then vidFlagSet wants bId
                    else wants
                  | none =>
                    vidFlagSet (vidFlagSet wants aId) bId
              else wants
            | _ => wants
          else wants
        | _, _, _ => wants
    propagateWantsCFBack tyMap staticMap wants' rest

/-- Seed `wantsCF` backwards from 5D QKV unpack chains
    (`reshape [1, s, k, dK] → slice axis=2 → reshape [1, s, h, dh] → transpose [0, 2, 1, 3]`
    and direct `reshape [1, s, h, dh] → transpose [0, 2, 1, 3]` with `dh ≤ 128`) so upstream
    `Add(bias)` and elementwise ops before QKV unpack are lifted into channels-first layout. -/
def seedQkvWantsCFBack (tyMap : Array (Option TensorType))
    (wants wantR2 wantSl wantR1 : Array Bool) :
    List (IRNode CoreOp) → Array Bool
  | [] => wants
  | nd :: rest =>
    match nd.op, nd.inputs.toList, nd.outputs.toList with
    | .transpose perm, [inId], [(_, outTy)] =>
      if perm == #[0, 2, 1, 3] && outTy.dtype == .fp16 then
        match outTy.shape.toList with
        | [1, h, s, dh] =>
          if h > 0 && s > 0 && dh > 0 && dh <= 128 then
            seedQkvWantsCFBack tyMap wants (vidFlagSet wantR2 inId) wantSl wantR1 rest
          else seedQkvWantsCFBack tyMap wants wantR2 wantSl wantR1 rest
        | _ => seedQkvWantsCFBack tyMap wants wantR2 wantSl wantR1 rest
      else seedQkvWantsCFBack tyMap wants wantR2 wantSl wantR1 rest
    | .reshape targetSh, [inId], [(outId, outTy)] =>
      if outTy.dtype == .fp16 && targetSh == outTy.shape then
        if vidFlagGet wantR2 outId then
          match outTy.shape.toList with
          | [1, s, h, dh] =>
            if s > 0 && h > 0 && dh > 0 && dh <= 128 then
              match vidMapGet tyMap inId with
              | some inTy =>
                match inTy.shape.toList with
                | [1, sI, 1, dK] =>
                  if sI == s && dK == h * dh then
                    seedQkvWantsCFBack tyMap wants wantR2 (vidFlagSet wantSl inId) wantR1 rest
                  else seedQkvWantsCFBack tyMap wants wantR2 wantSl wantR1 rest
                | [1, sI, f] =>
                  if sI == s && f == h * dh then
                    seedQkvWantsCFBack tyMap (vidFlagSet wants inId) wantR2 wantSl wantR1 rest
                  else seedQkvWantsCFBack tyMap wants wantR2 wantSl wantR1 rest
                | _ => seedQkvWantsCFBack tyMap wants wantR2 wantSl wantR1 rest
              | none => seedQkvWantsCFBack tyMap wants wantR2 wantSl wantR1 rest
            else seedQkvWantsCFBack tyMap wants wantR2 wantSl wantR1 rest
          | _ => seedQkvWantsCFBack tyMap wants wantR2 wantSl wantR1 rest
        else if vidFlagGet wantR1 outId then
          match outTy.shape.toList with
          | [1, s, k, dK] =>
            if s > 0 && k > 0 && dK > 0 then
              seedQkvWantsCFBack tyMap (vidFlagSet wants inId) wantR2 wantSl wantR1 rest
            else seedQkvWantsCFBack tyMap wants wantR2 wantSl wantR1 rest
          | _ => seedQkvWantsCFBack tyMap wants wantR2 wantSl wantR1 rest
        else seedQkvWantsCFBack tyMap wants wantR2 wantSl wantR1 rest
      else seedQkvWantsCFBack tyMap wants wantR2 wantSl wantR1 rest
    | .slice beg en step, [inId], [(outId, outTy)] =>
      if vidFlagGet wantSl outId && outTy.dtype == .fp16 && step == #[1, 1, 1, 1] then
        match beg.toList, en.toList with
        | [0, 0, idx, 0], [1, _, endIdx, _] =>
          if endIdx == idx + 1 then
            seedQkvWantsCFBack tyMap wants wantR2 wantSl (vidFlagSet wantR1 inId) rest
          else seedQkvWantsCFBack tyMap wants wantR2 wantSl wantR1 rest
        | _, _ => seedQkvWantsCFBack tyMap wants wantR2 wantSl wantR1 rest
      else seedQkvWantsCFBack tyMap wants wantR2 wantSl wantR1 rest
    | _, _, _ => seedQkvWantsCFBack tyMap wants wantR2 wantSl wantR1 rest

/-- Compute the `wantsCF` heuristic bitset for `g`. -/
def buildWantsCF (g : SSAGraph CoreOp) (maxId : Nat) : Array Bool :=
  let tyMap0 := initInputTypes maxId g.inputs.toList
  let (tyMap, staticMap) := scanTypesAndStatics tyMap0 (Array.replicate maxId none) g.nodes.toList
  let revNodes := g.nodes.toList.reverse
  let f0 := Array.replicate maxId false
  let wants0 := seedQkvWantsCFBack tyMap f0 f0 f0 f0 revNodes
  propagateWantsCFBack tyMap staticMap wants0 revNodes

-- ============================================================================
-- 5. Single-Pass Channels-First Lifting + Twin Propagation (`layoutLiftCore`)
-- ============================================================================

/-- Check whether `inIds` are contiguous axis-1 slice+transpose chunks covering `[0, d)`
    of the same `[1, d, 1, s]` source tensor `v4d`. -/
def checkContigTrChunks (trChunkMap : Array (Option (ValueId × Nat × Nat × Nat × Nat)))
    (v4d d s : Nat) : List ValueId → Nat → Bool
  | [], curOff => curOff == d
  | vid :: rest, curOff =>
    match vidMapGet trChunkMap vid with
    | some (v4d', off, endOff, d', s') =>
      if v4d' == v4d && off == curOff && off < endOff && endOff <= d && d' == d && s' == s then
        checkContigTrChunks trChunkMap v4d d s rest endOff
      else false
    | none => false

/-- Check whether `inIds` are contiguous axis-2 slice + `transpose #[0, 1, 3, 2]` chunks
    covering `[0, s)` along axis 3 of the same `[1, c, w, s]` source tensor `vSrc`. -/
def checkContigHWChunks (trHWChunkMap : Array (Option (ValueId × Nat × Nat × Nat × Nat × Nat)))
    (vSrc c w s : Nat) : List ValueId → Nat → Bool
  | [], curOff => curOff == s
  | vid :: rest, curOff =>
    match vidMapGet trHWChunkMap vid with
    | some (vSrc', c', w', s', off, endOff) =>
      if vSrc' == vSrc && c' == c && w' == w && s' == s &&
         off == curOff && off < endOff && endOff <= s then
        checkContigHWChunks trHWChunkMap vSrc c w s rest endOff
      else false
    | none => false

/-- Incremental state threaded through `layoutLiftNodes`. -/
structure LayoutLiftState where
  nextVid : Nat
  tyMap : Array (Option TensorType)
  staticMap : Array (Option StaticFp16Info)
  /-- `cfTwin[v] = some (vCF, s, d)` means `v : [1, s, d]` has proved-equivalent twin `vCF : [1, d, 1, s]`. -/
  cfTwin : Array (Option (ValueId × Nat × Nat))
  /-- `tr0321Map[v4t] = some (v4, s, d)` means `v4t : [1, s, 1, d]` is `transpose #[0,3,2,1]` of `v4 : [1, d, 1, s]`. -/
  tr0321Map : Array (Option (ValueId × Nat × Nat))
  /-- `sliceC1Map[sl] = some (v4, off, endOff, d, s)` tracks axis-1 slices of `v4 : [1, d, 1, s]`. -/
  sliceC1Map : Array (Option (ValueId × Nat × Nat × Nat × Nat))
  /-- `trChunkMap[tr] = some (v4, off, endOff, d, s)` tracks `transpose #[0,3,2,1]` of `sliceC1Map` slices. -/
  trChunkMap : Array (Option (ValueId × Nat × Nat × Nat × Nat))
  /-- `qkvViewMap[v] = some (vCF, s, f, off, a, b)` tracks 4D `[1, s, a, b]` views of contiguous
      channel slice `[off, off + a * b)` inside channels-first `vCF : [1, f, 1, s]`. -/
  qkvViewMap : Array (Option (ValueId × Nat × Nat × Nat × Nat × Nat))
  /-- `tr0132Map[v] = some (vSrc, c, w, s)` means `v : [1, c, s, w]` is `transpose #[0,1,3,2]` of `vSrc : [1, c, w, s]`. -/
  tr0132Map : Array (Option (ValueId × Nat × Nat × Nat))
  /-- `sliceH2Map[sl] = some (vSrc, c, w, s, off, endOff)` tracks axis-2 slices `[off, endOff)` of `tr0132Map` tensors. -/
  sliceH2Map : Array (Option (ValueId × Nat × Nat × Nat × Nat × Nat))
  /-- `trHWChunkMap[tr] = some (vSrc, c, w, s, off, endOff)` tracks `transpose #[0,1,3,2]` of `sliceH2Map` slices
      (equivalent to axis-3 slice `[off, endOff)` of `vSrc : [1, c, w, s]`). -/
  trHWChunkMap : Array (Option (ValueId × Nat × Nat × Nat × Nat × Nat))
  revNodes : List (IRNode CoreOp)

/-- Process one `IRNode CoreOp` in topological order, lifting static-weight `[1, S, D] × [1, D, F]`
    `MatMul` nodes to channels-first `1×1` `Conv` and propagating channels-first twin values
    across commuting elementwise and transpose ops. -/
def layoutLiftStep (wantsCF : Array Bool) (st : LayoutLiftState) (nd : IRNode CoreOp) :
    LayoutLiftState :=
  match matchLiftableMatmul st.tyMap st.staticMap nd with
  | some (aId, outId, s, d, f, bBytes) =>
    let (nv1, aCFUse, inNds) :=
      match vidMapGet st.cfTwin aId with
      | some (aCF, s', d') =>
        if s' == s && d' == d then (st.nextVid, aCF, [])
        else emit3DToCF nd.name aId s d st.nextVid
      | none => emit3DToCF nd.name aId s d st.nextVid
    let wVid := nv1
    let y4Vid := nv1 + 1
    let wNode : IRNode CoreOp := {
      name := s!"{nd.name}_w"
      op := .const (.fp16 (transposeFp162D bBytes d f))
      inputs := #[]
      outputs := #[(wVid, { shape := #[f, d, 1, 1], dtype := .fp16 })]
    }
    let convNode : IRNode CoreOp := {
      name := s!"{nd.name}_conv"
      op := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none
      inputs := #[aCFUse, wVid]
      outputs := #[(y4Vid, { shape := #[1, f, 1, s], dtype := .fp16 })]
    }
    let (nv2, outNds) := emitCFTo3D nd.name y4Vid f s outId (nv1 + 2)
    let emitted := inNds ++ [wNode, convNode] ++ outNds
    { st with
      nextVid := nv2
      tyMap := recordNodeTypes st.tyMap nd.outputs.toList
      staticMap := updateStaticMap st.staticMap nd
      cfTwin := vidMapSet st.cfTwin outId (y4Vid, s, f)
      revNodes := emitted.reverse ++ st.revNodes }
  | none =>
    -- Compute all lookups on `st.tyMap` and `st.staticMap` before updating them so
    -- every `Array.setIfInBounds` remains uniquely owned (`RC = 1`).
    let in0Ty := match nd.inputs.toList with
      | [inId] => vidMapGet st.tyMap inId
      | _ => none
    let in0Qkv := match nd.inputs.toList with
      | [inId] => vidMapGet st.qkvViewMap inId
      | _ => none
    let in0Tr0132 := match nd.inputs.toList with
      | [inId] => vidMapGet st.tr0132Map inId
      | _ => none
    let in0SliceH2 := match nd.inputs.toList with
      | [inId] => vidMapGet st.sliceH2Map inId
      | _ => none
    let in0Static := match nd.inputs.toList with
      | [aId, _] => vidMapGet st.staticMap aId
      | _ => none
    let in1Static := match nd.inputs.toList with
      | [_, bId] => vidMapGet st.staticMap bId
      | _ => none
    let tyMap' := recordNodeTypes st.tyMap nd.outputs.toList
    let staticMap' := updateStaticMap st.staticMap nd
    -- Keep original node `nd` intact, then optionally seed or propagate channels-first twins.
    let stBase : LayoutLiftState := {
      st with
      tyMap := tyMap'
      staticMap := staticMap'
      revNodes := nd :: st.revNodes
    }
    match nd.op, nd.inputs.toList, nd.outputs.toList with
    | .slice beg en step, [inId], [(outId, outTy)] =>
      let st1 :=
        match in0Ty with
        | some inTy =>
          match inTy.shape.toList, outTy.shape.toList, beg.toList, en.toList, step.toList with
          | [1, d, 1, s], [1, chunk, 1, sO], [0, off, 0, 0], [1, endOff, 1, sE], [1, 1, 1, 1] =>
            if inTy.dtype == .fp16 && outTy.dtype == .fp16 &&
               s > 0 && d > 0 && sO == s && sE == s &&
               off < endOff && endOff <= d && chunk == endOff - off then
              { stBase with sliceC1Map := vidMapSet stBase.sliceC1Map outId (inId, off, endOff, d, s) }
            else stBase
          | _, _, _, _, _ => stBase
        | none => stBase
      let st2 :=
        match in0Qkv with
        | some (vCF, s, f, off, a, b) =>
          match beg.toList, en.toList, step.toList, outTy.shape.toList with
          | [0, 0, idx, 0], [1, sE, endIdx, bE], [1, 1, 1, 1], [1, sO, 1, bO] =>
            if outTy.dtype == .fp16 && sE == s && sO == s && bE == b && bO == b &&
               idx < a && endIdx == idx + 1 then
              { st1 with qkvViewMap := vidMapSet st1.qkvViewMap outId (vCF, s, f, off + idx * b, 1, b) }
            else st1
          | _, _, _, _ => st1
        | none => st1
      match in0Tr0132 with
      | some (vSrc, c, w, s) =>
        match beg.toList, en.toList, step.toList, outTy.shape.toList with
        | [0, 0, off, 0], [1, cE, endOff, wE], [1, 1, 1, 1], [1, cO, chunk, wO] =>
          if outTy.dtype == .fp16 && c > 0 && w > 0 && s > 0 &&
             cE == c && cO == c && wE == w && wO == w &&
             off < endOff && endOff <= s && chunk == endOff - off then
            { st2 with sliceH2Map := vidMapSet st2.sliceH2Map outId (vSrc, c, w, s, off, endOff) }
          else st2
        | _, _, _, _ => st2
      | none => st2
    | .transpose perm, [inId], [(outId, outTy)] =>
      if perm == #[0, 3, 2, 1] then
        let slEntry := vidMapGet stBase.sliceC1Map inId
        let st1 :=
          match in0Ty with
          | some inTy =>
            match inTy.shape.toList, outTy.shape.toList with
            | [1, d, 1, s], [1, sO, 1, dO] =>
              if inTy.dtype == .fp16 && outTy.dtype == .fp16 &&
                 s > 0 && d > 0 && sO == s && dO == d then
                { stBase with tr0321Map := vidMapSet stBase.tr0321Map outId (inId, s, d) }
              else stBase
            | _, _ => stBase
          | none => stBase
        match slEntry with
        | some (v4d, off, endOff, d, s) =>
          match outTy.shape.toList with
          | [1, sO, 1, chunk] =>
            if outTy.dtype == .fp16 && sO == s && chunk == endOff - off then
              { st1 with trChunkMap := vidMapSet st1.trChunkMap outId (v4d, off, endOff, d, s) }
            else st1
          | _ => st1
        | none => st1
      else if perm == #[0, 2, 1] && vidFlagGet wantsCF outId then
        match in0Ty with
        | some inTy =>
          match inTy.shape.toList, outTy.shape.toList with
          | [1, d, s], [1, sO, dO] =>
            if inTy.dtype == .fp16 && outTy.dtype == .fp16 &&
               s > 0 && d > 0 && sO == s && dO == d then
              let cfVid := stBase.nextVid
              let rNode : IRNode CoreOp := {
                name := s!"{nd.name}_cf"
                op := .reshape #[1, d, 1, s]
                inputs := #[inId]
                outputs := #[(cfVid, { shape := #[1, d, 1, s], dtype := .fp16 })]
              }
              { stBase with
                nextVid := stBase.nextVid + 1
                cfTwin := vidMapSet stBase.cfTwin outId (cfVid, s, d)
                revNodes := rNode :: stBase.revNodes }
            else stBase
          | _, _ => stBase
        | none => stBase
      else if perm == #[0, 2, 1, 3] then
        match in0Qkv with
        | some (vCF, s, f, off, h, dh) =>
          match outTy.shape.toList with
          | [1, hO, sO, dhO] =>
            if outTy.dtype == .fp16 && s > 0 && f > 0 && h > 0 && dh > 0 && dh <= 128 &&
               off + h * dh <= f && hO == h && sO == s && dhO == dh then
              let dK := h * dh
              let slVid := st.nextVid
              let rshVid := st.nextVid + 1
              let slNode : IRNode CoreOp := {
                name := s!"{nd.name}_cfsl"
                op := .slice #[0, off, 0, 0] #[1, off + dK, 1, s] #[1, 1, 1, 1]
                inputs := #[vCF]
                outputs := #[(slVid, { shape := #[1, dK, 1, s], dtype := .fp16 })]
              }
              let rshNode : IRNode CoreOp := {
                name := s!"{nd.name}_cfrsh"
                op := .reshape #[1, h, dh, s]
                inputs := #[slVid]
                outputs := #[(rshVid, { shape := #[1, h, dh, s], dtype := .fp16 })]
              }
              let trNode : IRNode CoreOp := {
                name := nd.name
                op := .transpose #[0, 1, 3, 2]
                inputs := #[rshVid]
                outputs := #[(outId, outTy)]
              }
              { st with
                nextVid := st.nextVid + 2
                tyMap := tyMap'
                staticMap := staticMap'
                tr0132Map := vidMapSet st.tr0132Map outId (rshVid, h, dh, s)
                revNodes := trNode :: rshNode :: slNode :: st.revNodes }
            else stBase
          | _ => stBase
        | none => stBase
      else if perm == #[0, 1, 3, 2] then
        let st1 :=
          match in0Ty with
          | some inTy =>
            match inTy.shape.toList, outTy.shape.toList with
            | [1, c, w, s], [1, cO, sO, wO] =>
              if inTy.dtype == .fp16 && outTy.dtype == .fp16 &&
                 c > 0 && w > 0 && s > 0 && cO == c && sO == s && wO == w then
                { stBase with tr0132Map := vidMapSet stBase.tr0132Map outId (inId, c, w, s) }
              else stBase
            | _, _ => stBase
          | none => stBase
        match in0SliceH2 with
        | some (vSrc, c, w, s, off, endOff) =>
          match outTy.shape.toList with
          | [1, cO, wO, chunk] =>
            if outTy.dtype == .fp16 && cO == c && wO == w && chunk == endOff - off then
              { st1 with trHWChunkMap := vidMapSet st1.trHWChunkMap outId (vSrc, c, w, s, off, endOff) }
            else st1
          | _ => st1
        | none => st1
      else stBase
    | .concat 3, firstId :: restIds, [(outId, outTy)] =>
      match vidMapGet stBase.trChunkMap firstId with
      | some (v4d, 0, endOff0, d, s) =>
        match outTy.shape.toList with
        | [1, sO, 1, dO] =>
          if outTy.dtype == .fp16 && s > 0 && d > 0 && sO == s && dO == d &&
             0 < endOff0 && endOff0 <= d &&
             checkContigTrChunks stBase.trChunkMap v4d d s restIds endOff0 then
            { stBase with tr0321Map := vidMapSet stBase.tr0321Map outId (v4d, s, d) }
          else stBase
        | _ => stBase
      | _ =>
        match vidMapGet stBase.trHWChunkMap firstId with
        | some (vSrc, c, w, s, 0, endOff0) =>
          match outTy.shape.toList with
          | [1, cO, wO, sO] =>
            if outTy.dtype == .fp16 && c > 0 && w > 0 && s > 0 &&
               cO == c && wO == w && sO == s &&
               0 < endOff0 && endOff0 <= s &&
               checkContigHWChunks stBase.trHWChunkMap vSrc c w s restIds endOff0 then
              let idNode : IRNode CoreOp := {
                name := s!"{nd.name}_id"
                op := .reshape #[1, c, w, s]
                inputs := #[vSrc]
                outputs := #[(outId, outTy)]
              }
              { st with
                tyMap := tyMap'
                staticMap := staticMap'
                revNodes := idNode :: st.revNodes }
            else stBase
          | _ => stBase
        | _ => stBase
    | .reshape targetSh, [inId], [(outId, outTy)] =>
      let st1 :=
        match vidMapGet stBase.tr0321Map inId with
        | some (v4, s, d) =>
          if outTy.dtype == .fp16 && targetSh == #[1, s, d] && outTy.shape == #[1, s, d] then
            { stBase with cfTwin := vidMapSet stBase.cfTwin outId (v4, s, d) }
          else stBase
        | none => stBase
      match targetSh.toList, outTy.shape.toList with
      | [1, s, a, b], [1, sO, aO, bO] =>
        if outTy.dtype == .fp16 && s > 0 && a > 0 && b > 0 && sO == s && aO == a && bO == b then
          match vidMapGet st.cfTwin inId with
          | some (vCF, s', f) =>
            if s' == s && f == a * b then
              { st1 with qkvViewMap := vidMapSet st1.qkvViewMap outId (vCF, s, f, 0, a, b) }
            else st1
          | none =>
            match in0Qkv with
            | some (vCF, s', f, off, a', b') =>
              if s' == s && a' * b' == a * b then
                { st1 with qkvViewMap := vidMapSet st1.qkvViewMap outId (vCF, s, f, off, a, b) }
              else st1
            | none => st1
        else st1
      | _, _ => st1
    | .elemUnary _, [inId], [(outId, outTy)]
    | .lut _, [inId], [(outId, outTy)] =>
      if vidFlagGet wantsCF outId && outTy.dtype == .fp16 then
        match outTy.shape.toList, vidMapGet stBase.cfTwin inId with
        | [1, s, d], some (inCF, s', d') =>
          if s > 0 && d > 0 && s' == s && d' == d then
            let cfVid := stBase.nextVid
            let cfNode : IRNode CoreOp := {
              name := s!"{nd.name}_cf"
              op := nd.op
              inputs := #[inCF]
              outputs := #[(cfVid, { shape := #[1, d, 1, s], dtype := .fp16 })]
            }
            { stBase with
              nextVid := stBase.nextVid + 1
              cfTwin := vidMapSet stBase.cfTwin outId (cfVid, s, d)
              revNodes := cfNode :: stBase.revNodes }
          else stBase
        | _, _ => stBase
      else stBase
    | .elemBinary bop, [aId, bId], [(outId, outTy)] =>
      if vidFlagGet wantsCF outId && outTy.dtype == .fp16 then
        match outTy.shape.toList with
        | [1, s, d] =>
          if s > 0 && d > 0 then
            match vidMapGet stBase.cfTwin aId, vidMapGet stBase.cfTwin bId with
            | some (aCF, sA, dA), some (bCF, sB, dB) =>
              if sA == s && dA == d && sB == s && dB == d then
                let cfVid := stBase.nextVid
                let cfNode : IRNode CoreOp := {
                  name := s!"{nd.name}_cf"
                  op := .elemBinary bop
                  inputs := #[aCF, bCF]
                  outputs := #[(cfVid, { shape := #[1, d, 1, s], dtype := .fp16 })]
                }
                { stBase with
                  nextVid := stBase.nextVid + 1
                  cfTwin := vidMapSet stBase.cfTwin outId (cfVid, s, d)
                  revNodes := cfNode :: stBase.revNodes }
              else stBase
            | some (aCF, sA, dA), none =>
              if sA == s && dA == d then
                match in1Static with
                | some bInfo =>
                  match classifyBinaryConstCF s d bInfo with
                  | some (_, cSh, cBytes) =>
                    let cVid := stBase.nextVid
                    let cfVid := stBase.nextVid + 1
                    let cNode : IRNode CoreOp := {
                      name := s!"{nd.name}_cfb"
                      op := .const (.fp16 cBytes)
                      inputs := #[]
                      outputs := #[(cVid, { shape := cSh, dtype := .fp16 })]
                    }
                    let cfNode : IRNode CoreOp := {
                      name := s!"{nd.name}_cf"
                      op := .elemBinary bop
                      inputs := #[aCF, cVid]
                      outputs := #[(cfVid, { shape := #[1, d, 1, s], dtype := .fp16 })]
                    }
                    { stBase with
                      nextVid := stBase.nextVid + 2
                      cfTwin := vidMapSet stBase.cfTwin outId (cfVid, s, d)
                      revNodes := cfNode :: cNode :: stBase.revNodes }
                  | none => stBase
                | none => stBase
              else stBase
            | none, some (bCF, sB, dB) =>
              if sB == s && dB == d then
                match in0Static with
                | some aInfo =>
                  match classifyBinaryConstCF s d aInfo with
                  | some (_, cSh, cBytes) =>
                    let cVid := stBase.nextVid
                    let cfVid := stBase.nextVid + 1
                    let cNode : IRNode CoreOp := {
                      name := s!"{nd.name}_cfa"
                      op := .const (.fp16 cBytes)
                      inputs := #[]
                      outputs := #[(cVid, { shape := cSh, dtype := .fp16 })]
                    }
                    let cfNode : IRNode CoreOp := {
                      name := s!"{nd.name}_cf"
                      op := .elemBinary bop
                      inputs := #[cVid, bCF]
                      outputs := #[(cfVid, { shape := #[1, d, 1, s], dtype := .fp16 })]
                    }
                    { stBase with
                      nextVid := stBase.nextVid + 2
                      cfTwin := vidMapSet stBase.cfTwin outId (cfVid, s, d)
                      revNodes := cfNode :: cNode :: stBase.revNodes }
                  | none => stBase
                | none => stBase
              else stBase
            | none, none => stBase
          else stBase
        | _ => stBase
      else stBase
    | _, _, _ => stBase

/-- Fold `layoutLiftStep` over a topological list of CoreIR nodes. -/
def layoutLiftNodes (wantsCF : Array Bool) (st : LayoutLiftState) :
    List (IRNode CoreOp) → LayoutLiftState
  | [] => st
  | nd :: rest => layoutLiftNodes wantsCF (layoutLiftStep wantsCF st nd) rest

/-- Raw channels-first lifting pass parameterized by `wantsCF` (before `dce`). -/
def layoutLiftRawWith (g : SSAGraph CoreOp) (wantsCF : Array Bool) : SSAGraph CoreOp :=
  let maxId := maxVidInGraph g
  let initSt : LayoutLiftState := {
    nextVid := maxId
    tyMap := initInputTypes maxId g.inputs.toList
    staticMap := Array.replicate maxId none
    cfTwin := Array.replicate maxId none
    tr0321Map := Array.replicate maxId none
    sliceC1Map := Array.replicate maxId none
    trChunkMap := Array.replicate maxId none
    qkvViewMap := Array.replicate maxId none
    tr0132Map := Array.replicate maxId none
    sliceH2Map := Array.replicate maxId none
    trHWChunkMap := Array.replicate maxId none
    revNodes := []
  }
  let finalSt := layoutLiftNodes wantsCF initSt g.nodes.toList
  { g with nodes := finalSt.revNodes.reverse.toArray }

/-- Selective 0-ULP channels-first lifting pass (`MatMul([1, S, D], const [D, F]) → Conv1×1`
    with twin propagation across commuting unary/LUT/binary/transpose ops), followed by `dce`
    to strip all unreferenced intermediate transposes and constant materializations. -/
def layoutLiftCore (g : SSAGraph CoreOp) : SSAGraph CoreOp :=
  let maxId := maxVidInGraph g
  let wantsCF := buildWantsCF g maxId
  dce (layoutLiftRawWith g wantsCF)

end Vane.IR
