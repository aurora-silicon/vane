module

public import Vane.Spec.CoreFp16Sem

@[expose] public section

/-!
# Translation Validator for `CoreOp` → `AneProgram` Lowering

Pure, total, fail-closed translation validator `validateCoreToAne` invoked at the return site of
`Vane.Backend.LayoutSelect.lowerCoreToAne`.

- For out-of-scope CoreIR graphs (`extractMultiCoreDag? g = none`), fails closed with `.error`.
- For every in-scope `MultiCoreDagGraph g` (`extractMultiCoreDag? g = some cdesc`), maintains a
  value-equivalence relation `rel : List (ValueId × ValueId)` between `AneProgram` `ValueId`s
  and CoreIR `ValueId`s (recording every matching CoreIR node so live duplicate nodes and
  distinct CoreOps with identical lowering both validate cleanly), verifying that:
  1. `extractMultiDagAne? ane = some adesc` (guaranteeing `MultiDagAneProgram ane`),
  2. `adesc` and `cdesc` agree on `needsInputNeNorm`, static constants, runtime input packing
     plan, and runtime input count and 3D dimensions,
  3. every node in `adesc.nodes` matches at least one node in `cdesc.nodes` with identical
     hardware op semantics (`DagNodeOp` / `PeBinOp` with `rev = false`), related input
     `ValueId`s, and matching output dimensions,
  4. every output pair in `adesc.outputs` / `cdesc.outputs` is related in `relFinal` with
     matching output dimensions.
-/

namespace Vane.Backend.ValidateCoreToAne

open Vane.Pe
open Vane.IR
open Vane.Ane
open Vane.Spec

/-- Check whether `AneProgram` value `a` is related to CoreIR value `c` in `rel`. -/
def isRelated (rel : List (ValueId × ValueId)) (a c : ValueId) : Bool :=
  rel.any (fun p => p.1 == a && p.2 == c)

/-- Match `AneProgram` runtime inputs against CoreIR inputs in order, verifying equal count and 3D dims. -/
def matchInputs : List DagAneInput → List DagAneInput → Except String (List (ValueId × ValueId))
  | [], [] => .ok []
  | a :: as, c :: cs =>
    if a.dims != c.dims then
      .error s!"validateCoreToAne: input dims mismatch (ane={repr a.dims}, core={repr c.dims})"
    else
      matchInputs as cs >>= fun rest => .ok ((a.id, c.id) :: rest)
  | _, _ => .error "validateCoreToAne: input count mismatch between CoreIR and AneProgram"

/-- Match each `AneProgram` static constant input against all CoreIR static constant inputs with
    identical 3D dims and exact FP16 payload words (`staticData?`). -/
def matchStaticInputs (cStatics : List DagAneInput) :
    List DagAneInput → Except String (List (ValueId × ValueId))
  | [] => .ok []
  | a :: rest =>
    let hits := (cStatics.filter fun c =>
      c.dims == a.dims && c.staticData? == a.staticData?).map fun c => (a.id, c.id)
    if hits.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR static constant for ane=%{a.id} dims={repr a.dims}"
    else
      matchStaticInputs cStatics rest >>= fun tail => .ok (hits ++ tail)

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` unary node under relation `rel`. -/
def matchesCoreUnary (rel : List (ValueId × ValueId)) (aIn : ValueId)
    (aDims : TensorDims) (aOp : DagNodeOp) : DagAneNode → Bool
  | .unary cIn' _ cDims cOp => isRelated rel aIn cIn' && cDims == aDims && cOp == aOp
  | _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` binary node (`rev = false`) under `rel`. -/
def matchesCoreBinary (rel : List (ValueId × ValueId)) (aX aZ : ValueId)
    (aXDims aZDims aOutDims : TensorDims) (aOp : PeBinOp) : DagAneNode → Bool
  | .binary cX' cZ' _ cXDims cZDims cOutDims cOp cRev =>
    !cRev && isRelated rel aX cX' && isRelated rel aZ cZ' &&
    cXDims == aXDims && cZDims == aZDims && cOutDims == aOutDims &&
    cOp == aOp
  | _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` NE conv node under `rel`. -/
def matchesCoreNeConv (rel : List (ValueId × ValueId)) (aIn : ValueId)
    (aInDims aOutDims : TensorDims) (aKh aKw aSy aSx aPt aPl : Nat) (aIsDw : Bool)
    (aWeights : Array UInt16) (aBias? : Option (Array UInt16)) (aAct : ConvActDesc)
    (aHx : Nat := 1) (aVy : Nat := 1) (aEdgePad : Bool := false) :
    DagAneNode → Bool
  | .neConv cIn' _ cInDims cOutDims cKh cKw cSy cSx cPt cPl cIsDw cWeights cBias? cAct cHx cVy cEdgePad =>
    isRelated rel aIn cIn' &&
    cInDims == aInDims && cOutDims == aOutDims &&
    cKh == aKh && cKw == aKw && cSy == aSy && cSx == aSx &&
    cPt == aPt && cPl == aPl && cIsDw == aIsDw &&
    cWeights == aWeights && cBias? == aBias? && cAct == aAct &&
    cHx == aHx && cVy == aVy && cEdgePad == aEdgePad
  | _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` quantized NE conv node under `rel`. -/
def matchesCoreNeConvQuant (rel : List (ValueId × ValueId)) (aIn : ValueId)
    (aInDims aOutDims : TensorDims) (aKh aKw aPt aPl : Nat)
    (aQWeights : QuantConvWeights) (aBias? : Option (Array UInt16)) (aAct : ConvActDesc) :
    DagAneNode → Bool
  | .neConvQuant cIn' _ cInDims cOutDims cKh cKw cPt cPl cQWeights cBias? cAct =>
    isRelated rel aIn cIn' &&
    cInDims == aInDims && cOutDims == aOutDims &&
    cKh == aKh && cKw == aKw && cPt == aPt && cPl == aPl &&
    cQWeights == aQWeights && cBias? == aBias? && cAct == aAct
  | _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` PE pool node under `rel`. -/
def matchesCorePePool (rel : List (ValueId × ValueId)) (aIn : ValueId)
    (aInDims aOutDims : TensorDims) (aKh aKw aSy aSx aPt aPl : Nat) (aKind : Machine.PePoolKind) :
    DagAneNode → Bool
  | .pePool cIn' _ cInDims cOutDims cKh cKw cSy cSx cPt cPl cKind =>
    isRelated rel aIn cIn' &&
    cInDims == aInDims && cOutDims == aOutDims &&
    cKh == aKh && cKw == aKw && cSy == aSy && cSx == aSx &&
    cPt == aPt && cPl == aPl && cKind == aKind
  | _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` NE pool node under `rel`. -/
def matchesCoreNePool (rel : List (ValueId × ValueId)) (aIn : ValueId)
    (aInDims aOutDims : TensorDims) (aKh aKw aSy aSx aPt aPl : Nat) (aKind : Machine.NePoolKind) :
    DagAneNode → Bool
  | .nePool cIn' _ cInDims cOutDims cKh cKw cSy cSx cPt cPl cKind =>
    isRelated rel aIn cIn' &&
    cInDims == aInDims && cOutDims == aOutDims &&
    cKh == aKh && cKw == aKw && cSy == aSy && cSx == aSx &&
    cPt == aPt && cPl == aPl && cKind == aKind
  | _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` C-axis slice node under `rel`. -/
def matchesCoreCSlice (rel : List (ValueId × ValueId)) (aIn : ValueId)
    (aInDims aOutDims : TensorDims) (aCStart : Nat) : DagAneNode → Bool
  | .cSlice cIn' _ cInDims cOutDims cCStart =>
    isRelated rel aIn cIn' &&
    cInDims == aInDims && cOutDims == aOutDims && cCStart == aCStart
  | _ => false

/-- Check whether two `ValueId` lists are pointwise related under `rel`. -/
def allRelated (rel : List (ValueId × ValueId)) : List ValueId → List ValueId → Bool
  | [], [] => true
  | a :: as, c :: cs => isRelated rel a c && allRelated rel as cs
  | _, _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` C-axis concat node under `rel`. -/
def matchesCoreCConcat (rel : List (ValueId × ValueId)) (aInIds : List ValueId)
    (aInDims : List TensorDims) (aOutDims : TensorDims) : DagAneNode → Bool
  | .cConcat cInIds _ cInDims cOutDims =>
    allRelated rel aInIds cInIds && cInDims == aInDims && cOutDims == aOutDims
  | _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` PE reduce node under `rel`. -/
def matchesCorePeReduce (rel : List (ValueId × ValueId)) (aIn : ValueId)
    (aInDims aOutDims : TensorDims) (aRc aRh : Bool) (aKind : Machine.PeReduceKind) :
    DagAneNode → Bool
  | .peReduce cIn' _ cInDims cOutDims cRc cRh cKind =>
    isRelated rel aIn cIn' &&
    cInDims == aInDims && cOutDims == aOutDims &&
    cRc == aRc && cRh == aRh && cKind == aKind
  | _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` NE channel reduce node under `rel`. -/
def matchesCoreNeChannelReduce (rel : List (ValueId × ValueId)) (aIn : ValueId)
    (aInDims aOutDims : TensorDims) (aKind : Machine.NeChannelReduceKind) :
    DagAneNode → Bool
  | .neChannelReduce cIn' _ cInDims cOutDims cKind =>
    isRelated rel aIn cIn' &&
    cInDims == aInDims && cOutDims == aOutDims && cKind == aKind
  | _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` reshape node under `rel`. -/
def matchesCoreReshape (rel : List (ValueId × ValueId)) (aIn : ValueId)
    (aInDims aOutDims : TensorDims) (aApplyNorm : Bool) : DagAneNode → Bool
  | .reshape cIn' _ cInDims cOutDims cApplyNorm =>
    isRelated rel aIn cIn' &&
    cInDims == aInDims && cOutDims == aOutDims && cApplyNorm == aApplyNorm
  | _ => false

/-- Decidable semantic equivalence of two valid 4D permutations (`perm[0] = 0`) on `inDims`:
    every output axis gets the same dimension, and every non-trivial (`> 1`) axis maps identically. -/
def permsEquivOnDims (inDims : TensorDims) (p1 p2 : Array Nat) : Bool :=
  p1.size == 4 && p2.size == 4 && p1[0]! == 0 && p2[0]! == 0 &&
  isValidPerm p1 && isValidPerm p2 &&
  ([1, 2, 3] : List Nat).all fun i =>
    let d1 := dimAt inDims (p1.getD i 0)
    let d2 := dimAt inDims (p2.getD i 0)
    d1 == d2 && (d1 <= 1 || p1.getD i 0 == p2.getD i 0)

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` transpose node under `rel`. -/
def matchesCoreTranspose (rel : List (ValueId × ValueId)) (aIn : ValueId)
    (aInDims aOutDims : TensorDims) (aPerm : Array Nat) : DagAneNode → Bool
  | .transpose cIn' _ cInDims cOutDims cPerm =>
    isRelated rel aIn cIn' &&
    cInDims == aInDims && cOutDims == aOutDims &&
    permsEquivOnDims aInDims aPerm cPerm
  | _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` matmul transpose node under `rel`. -/
def matchesCoreMatmulTr (rel : List (ValueId × ValueId)) (aIn : ValueId)
    (aHeads aRows aCols : Nat) : DagAneNode → Bool
  | .matmulTr cIn' _ cHeads cRows cCols =>
    isRelated rel aIn cIn' && cHeads == aHeads && cRows == aRows && cCols == aCols
  | _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` NE matmul node under `rel`. -/
def matchesCoreNeMatmul (rel : List (ValueId × ValueId)) (aA aB : ValueId)
    (aHeads aM aK aN aM0 aTotalM : Nat) (aScaleBits : UInt16) : DagAneNode → Bool
  | .neMatmul cA' cB' _ cHeads cM cK cN cM0 cTotalM cScaleBits =>
    isRelated rel aA cA' && isRelated rel aB cB' &&
    cHeads == aHeads && cM == aM && cK == aK && cN == aN &&
    cM0 == aM0 && cTotalM == aTotalM && cScaleBits == aScaleBits
  | _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` matmul slice-join node under `rel`. -/
def matchesCoreMatmulJoin (rel : List (ValueId × ValueId)) (aInIds : List ValueId)
    (aHeads aTotalM aN : Nat) (aSliceMs : List Nat) : DagAneNode → Bool
  | .matmulJoin cInIds _ cHeads cTotalM cN cSliceMs =>
    allRelated rel aInIds cInIds &&
    cHeads == aHeads && cTotalM == aTotalM && cN == aN && cSliceMs == aSliceMs
  | _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` `constAnchor` node under `rel`. -/
def matchesCoreConstAnchor (rel : List (ValueId × ValueId)) (aIn : ValueId)
    (aInDims : TensorDims) : DagAneNode → Bool
  | .constAnchor cIn' _ cInDims => isRelated rel aIn cIn' && cInDims == aInDims
  | _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` general 4D `slice4D` node under `rel`. -/
def matchesCoreSlice4D (rel : List (ValueId × ValueId)) (aIn : ValueId)
    (aInDims aOutDims : TensorDims) (aC0 aH0 aW0 aCStep aHStep : Nat) : DagAneNode → Bool
  | .slice4D cIn' _ cInDims cOutDims cC0 cH0 cW0 cCStep cHStep =>
    isRelated rel aIn cIn' &&
    cInDims == aInDims && cOutDims == aOutDims &&
    cC0 == aC0 && cH0 == aH0 && cW0 == aW0 &&
    cCStep == aCStep && cHStep == aHStep
  | _ => false

/-- Check whether a CoreIR `DagAneNode` matches an `AneProgram` H/W-axis `hwConcat` node under `rel`. -/
def matchesCoreHwConcat (rel : List (ValueId × ValueId)) (aInIds : List ValueId)
    (aInDims : List TensorDims) (aOutDims : TensorDims) (aAxis : Nat) : DagAneNode → Bool
  | .hwConcat cInIds _ cInDims cOutDims cAxis =>
    allRelated rel aInIds cInIds && cInDims == aInDims && cOutDims == aOutDims && cAxis == aAxis
  | _ => false

/-- Propagate `rel` forward through CoreIR identity C-axis slices (`cStart = 0`, `outDims = inDims`),
    identity bit-preserving reshapes (`outDims = inDims`, `applyNorm = false`), and identity
    transposes (`perm = #[0, 1, 2, 3]`) which `LayoutSelect` elides as zero-copy no-ops. -/
def closeIdentitySlices : List DagAneNode → List (ValueId × ValueId) → List (ValueId × ValueId)
  | [], rel => rel
  | .cSlice cIn cOut cInD cOutD cStart :: rest, rel =>
    let rel' :=
      if cStart == 0 && cOutD == cInD then
        let added := (rel.filter (fun p => p.2 == cIn)).map (fun p => (p.1, cOut))
        added ++ rel
      else rel
    closeIdentitySlices rest rel'
  | .reshape cIn cOut cInD cOutD false :: rest, rel =>
    let rel' :=
      if cOutD == cInD then
        let added := (rel.filter (fun p => p.2 == cIn)).map (fun p => (p.1, cOut))
        added ++ rel
      else rel
    closeIdentitySlices rest rel'
  | .transpose cIn cOut cInD cOutD perm :: rest, rel =>
    let rel' :=
      if perm == #[0, 1, 2, 3] && cOutD == cInD then
        let added := (rel.filter (fun p => p.2 == cIn)).map (fun p => (p.1, cOut))
        added ++ rel
      else rel
    closeIdentitySlices rest rel'
  | _ :: rest, rel => closeIdentitySlices rest rel

/-- Find every matching CoreIR node for one lowered `DagAneNode` and return all matching CoreIR
    output `ValueId`s (failing if no match exists or if a binary node has `rev = true`). -/
def findMatchingCoreNodes (cnodes : List DagAneNode) (an : DagAneNode)
    (rel : List (ValueId × ValueId)) : Except String (List ValueId) :=
  match an with
  | .unary aIn _ aDims aOp =>
    let cOutIds := (cnodes.filter (matchesCoreUnary rel aIn aDims aOp)).map DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR unary node for op={repr aOp} dims={repr aDims} aneInput=%{aIn}"
    else
      .ok cOutIds
  | .binary aX aZ _ aXDims aZDims aOutDims aOp rev =>
    if rev then
      .error s!"validateCoreToAne: unexpected rev=true on binary op={repr aOp}"
    else
      let cOutIds :=
        (cnodes.filter (matchesCoreBinary rel aX aZ aXDims aZDims aOutDims aOp)).map DagAneNode.outId
      if cOutIds.isEmpty then
        .error s!"validateCoreToAne: no matching CoreIR binary node for op={repr aOp} dims={repr aOutDims} aneInputs=(%{aX}, %{aZ})"
      else
        .ok cOutIds
  | .neConv aIn _ aInDims aOutDims aKh aKw aSy aSx aPt aPl aIsDw aWeights aBias? aAct aHx aVy aEdgePad =>
    let cOutIds :=
      (cnodes.filter (matchesCoreNeConv rel aIn aInDims aOutDims aKh aKw aSy aSx aPt aPl aIsDw
        aWeights aBias? aAct aHx aVy aEdgePad)).map DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR neConv node ({aKh}x{aKw}, s={aSy}x{aSx}, p={aPt},{aPl}, dw={aIsDw}, hv={aHx}x{aVy}, ep={aEdgePad}) dims={repr aOutDims} aneInput=%{aIn}"
    else
      .ok cOutIds
  | .neConvQuant aIn _ aInDims aOutDims aKh aKw aPt aPl aQWeights aBias? aAct =>
    let cOutIds :=
      (cnodes.filter (matchesCoreNeConvQuant rel aIn aInDims aOutDims aKh aKw aPt aPl
        aQWeights aBias? aAct)).map DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR neConvQuant node ({aKh}x{aKw}, p={aPt},{aPl}, act={repr aAct}) dims={repr aOutDims} aneInput=%{aIn}"
    else
      .ok cOutIds
  | .pePool aIn _ aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind =>
    let cOutIds :=
      (cnodes.filter (matchesCorePePool rel aIn aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind)).map
        DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR pePool node ({aKh}x{aKw}, s={aSy}x{aSx}, p={aPt},{aPl}, kind={repr aKind}) dims={repr aOutDims} aneInput=%{aIn}"
    else
      .ok cOutIds
  | .nePool aIn _ aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind =>
    let cOutIds :=
      (cnodes.filter (matchesCoreNePool rel aIn aInDims aOutDims aKh aKw aSy aSx aPt aPl aKind)).map
        DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR nePool node ({aKh}x{aKw}, s={aSy}x{aSx}, p={aPt},{aPl}, kind={repr aKind}) dims={repr aOutDims} aneInput=%{aIn}"
    else
      .ok cOutIds
  | .cSlice aIn _ aInDims aOutDims aCStart =>
    let cOutIds :=
      (cnodes.filter (matchesCoreCSlice rel aIn aInDims aOutDims aCStart)).map DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR cSlice node (cStart={aCStart}) dims={repr aOutDims} aneInput=%{aIn}"
    else
      .ok cOutIds
  | .cConcat aInIds _ aInDims aOutDims =>
    let cOutIds :=
      (cnodes.filter (matchesCoreCConcat rel aInIds aInDims aOutDims)).map DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR cConcat node dims={repr aOutDims} aneInputs={aInIds}"
    else
      .ok cOutIds
  | .peReduce aIn _ aInDims aOutDims aRc aRh aKind =>
    let cOutIds :=
      (cnodes.filter (matchesCorePeReduce rel aIn aInDims aOutDims aRc aRh aKind)).map DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR peReduce node (rc={aRc}, rh={aRh}, kind={repr aKind}) dims={repr aOutDims} aneInput=%{aIn}"
    else
      .ok cOutIds
  | .neChannelReduce aIn _ aInDims aOutDims aKind =>
    let cOutIds :=
      (cnodes.filter (matchesCoreNeChannelReduce rel aIn aInDims aOutDims aKind)).map DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR neChannelReduce node (kind={repr aKind}) dims={repr aOutDims} aneInput=%{aIn}"
    else
      .ok cOutIds
  | .reshape aIn _ aInDims aOutDims aApplyNorm =>
    let cOutIds :=
      (cnodes.filter (matchesCoreReshape rel aIn aInDims aOutDims aApplyNorm)).map DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR reshape node (applyNorm={aApplyNorm}) dims={repr aInDims}->{repr aOutDims} aneInput=%{aIn}"
    else
      .ok cOutIds
  | .transpose aIn _ aInDims aOutDims aPerm =>
    let cOutIds :=
      (cnodes.filter (matchesCoreTranspose rel aIn aInDims aOutDims aPerm)).map DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR transpose node (perm={aPerm.toList}) dims={repr aInDims}->{repr aOutDims} aneInput=%{aIn}"
    else
      .ok cOutIds
  | .matmulTr aIn _ aHeads aRows aCols =>
    let cOutIds :=
      (cnodes.filter (matchesCoreMatmulTr rel aIn aHeads aRows aCols)).map DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR matmulTr node ({aHeads}x{aRows}x{aCols}) aneInput=%{aIn}"
    else
      .ok cOutIds
  | .neMatmul aA aB _ aHeads aM aK aN aM0 aTotalM aScaleBits =>
    let cOutIds :=
      (cnodes.filter (matchesCoreNeMatmul rel aA aB aHeads aM aK aN aM0 aTotalM aScaleBits)).map DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR neMatmul node (H={aHeads},M={aM}/{aTotalM}@+{aM0},K={aK},N={aN}) aneInputs=(%{aA}, %{aB})"
    else
      .ok cOutIds
  | .matmulJoin aInIds _ aHeads aTotalM aN aSliceMs =>
    let cOutIds :=
      (cnodes.filter (matchesCoreMatmulJoin rel aInIds aHeads aTotalM aN aSliceMs)).map DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR matmulJoin node (H={aHeads},M={aTotalM},N={aN}) aneInputs={aInIds}"
    else
      .ok cOutIds
  | .constAnchor aIn _ aInDims =>
    let cOutIds :=
      (cnodes.filter (matchesCoreConstAnchor rel aIn aInDims)).map DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR constAnchor node (inDims={repr aInDims}) aneInput=%{aIn}"
    else
      .ok cOutIds
  | .slice4D aIn _ aInDims aOutDims aC0 aH0 aW0 aCStep aHStep =>
    let cOutIds :=
      (cnodes.filter (matchesCoreSlice4D rel aIn aInDims aOutDims aC0 aH0 aW0 aCStep aHStep)).map DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR slice4D node (off=({aC0},{aH0},{aW0}), step=({aCStep},{aHStep})) dims={repr aOutDims} aneInput=%{aIn}"
    else
      .ok cOutIds
  | .hwConcat aInIds _ aInDims aOutDims aAxis =>
    let cOutIds :=
      (cnodes.filter (matchesCoreHwConcat rel aInIds aInDims aOutDims aAxis)).map DagAneNode.outId
    if cOutIds.isEmpty then
      .error s!"validateCoreToAne: no matching CoreIR hwConcat node (axis={aAxis}) dims={repr aOutDims} aneInputs={aInIds}"
    else
      .ok cOutIds

/-- One dense `.neConv` output-channel slice inside a lowered SOK-split phase-conv group. -/
structure SokConvSlice where
  outId : ValueId
  dims : TensorDims
  weights : Array UInt16
  bias? : Option (Array UInt16)
  deriving Repr, BEq

/-- Collect consecutive dense `.neConv` slice nodes sharing `(aIn, aInDims, kh, kw, sy, sx, pt, pl,
    act, hx, vy, edgePad)` followed immediately by the matching `.cConcat` join node. -/
def splitSokNeConvGroupLoop (aIn : ValueId) (aInDims : TensorDims)
    (kh kw sy sx pt pl : Nat) (act : ConvActDesc) (hx vy : Nat) (edgePad : Bool)
    (expH expW : Nat) :
    List SokConvSlice → List DagAneNode →
    Option (List SokConvSlice × ValueId × TensorDims × List DagAneNode)
  | acc, .neConv aIn' sOutId aInDims' sDims kh' kw' sy' sx' pt' pl' false sW sB? act' hx' vy' ep' :: rest =>
    if aIn' == aIn && aInDims' == aInDims &&
       kh' == kh && kw' == kw && sy' == sy && sx' == sx && pt' == pt && pl' == pl &&
       act' == act && hx' == hx && vy' == vy && ep' == edgePad &&
       sDims.h == expH && sDims.w == expW then
      splitSokNeConvGroupLoop aIn aInDims kh kw sy sx pt pl act hx vy edgePad expH expW
        ({ outId := sOutId, dims := sDims, weights := sW, bias? := sB? } :: acc) rest
    else none
  | acc, .cConcat jInIds jOutId jInDims jOutDims :: rest =>
    let slices := acc.reverse
    if slices.length >= 2 &&
       jInIds == slices.map (·.outId) &&
       jInDims == slices.map (·.dims) &&
       jOutDims.h == expH && jOutDims.w == expW &&
       (slices.map (fun s => s.dims.c)).foldl (· + ·) 0 == jOutDims.c then
      some (slices, jOutId, jOutDims, rest)
    else none
  | _, _ => none

/-- Entrypoint for recognizing an SOK-split dense `.neConv` group (`≥ 2` slices + `.cConcat`). -/
def splitSokNeConvGroup (an : DagAneNode) (rest : List DagAneNode) :
    Option (ValueId × TensorDims × Nat × Nat × Nat × Nat × Nat × Nat × ConvActDesc ×
      Nat × Nat × Bool × List SokConvSlice × ValueId × TensorDims × List DagAneNode) :=
  match an with
  | .neConv aIn sOutId aInDims sDims kh kw sy sx pt pl false sW sB? act hx vy edgePad =>
    let s0 : SokConvSlice := { outId := sOutId, dims := sDims, weights := sW, bias? := sB? }
    match splitSokNeConvGroupLoop aIn aInDims kh kw sy sx pt pl act hx vy edgePad sDims.h sDims.w [s0] rest with
    | some (slices, joinOutId, fullOutDims, rem) =>
      some (aIn, aInDims, kh, kw, sy, sx, pt, pl, act, hx, vy, edgePad, slices, joinOutId, fullOutDims, rem)
    | none => none
  | _ => none

private theorem splitSokNeConvGroupLoop_lt (aIn : ValueId) (aInDims : TensorDims)
    (kh kw sy sx pt pl : Nat) (act : ConvActDesc) (hx vy : Nat) (edgePad : Bool)
    (expH expW : Nat) :
    ∀ {acc : List SokConvSlice} {nds rem : List DagAneNode}
      {slices : List SokConvSlice} {joinOutId : ValueId} {fullOutDims : TensorDims},
      splitSokNeConvGroupLoop aIn aInDims kh kw sy sx pt pl act hx vy edgePad expH expW acc nds =
        some (slices, joinOutId, fullOutDims, rem) →
      rem.length < nds.length
  | _, [], _, _, _, _, h => by simp [splitSokNeConvGroupLoop] at h
  | acc, nd :: rest, rem, slices, joinOutId, fullOutDims, h => by
    cases nd with
    | neConv _ _ _ _ _ _ _ _ _ _ isDw _ _ _ _ _ _ =>
      cases isDw with
      | true => simp [splitSokNeConvGroupLoop] at h
      | false =>
        unfold splitSokNeConvGroupLoop at h
        split at h
        · have hlt := splitSokNeConvGroupLoop_lt aIn aInDims kh kw sy sx pt pl act hx vy edgePad expH expW h
          simp only [List.length_cons]; omega
        · cases h
    | cConcat _ _ _ _ =>
      unfold splitSokNeConvGroupLoop at h
      dsimp only at h
      split at h
      · cases h; simp only [List.length_cons]; omega
      · cases h
    | _ => simp [splitSokNeConvGroupLoop] at h

theorem splitSokNeConvGroup_lt {an : DagAneNode} {rest rem : List DagAneNode}
    {aIn joinOutId : ValueId} {aInDims fullOutDims : TensorDims}
    {kh kw sy sx pt pl hx vy : Nat} {act : ConvActDesc} {edgePad : Bool}
    {slices : List SokConvSlice}
    (h : splitSokNeConvGroup an rest =
      some (aIn, aInDims, kh, kw, sy, sx, pt, pl, act, hx, vy, edgePad, slices, joinOutId, fullOutDims, rem)) :
    rem.length < (an :: rest).length := by
  cases an with
  | neConv _ _ _ _ _ _ _ _ _ _ isDw _ _ _ _ _ _ =>
    cases isDw with
    | true => simp [splitSokNeConvGroup] at h
    | false =>
      unfold splitSokNeConvGroup at h
      dsimp only at h
      split at h
      · rename_i hLoop
        cases h
        have hlt := splitSokNeConvGroupLoop_lt _ _ _ _ _ _ _ _ _ _ _ _ _ _ hLoop
        simp only [List.length_cons]; omega
      · cases h
  | _ => simp [splitSokNeConvGroup] at h

/-- Verify that every SOK slice in `slices` has exact contiguous weight and optional bias slices
    from `cW` and `cB?` starting at channel offset `cOff`. -/
def sokSlicesMatchWeights (inC kh kw hx vy : Nat) (cW : Array UInt16) (cB? : Option (Array UInt16)) :
    Nat → List SokConvSlice → Bool
  | _, [] => true
  | cOff, s :: rest =>
    let phases := hx * vy
    let taps := kh * kw
    let dc := s.dims.c
    s.weights == cW.extract (cOff * phases * inC * taps) ((cOff + dc) * phases * inC * taps) &&
    s.bias? == cB?.map (fun b => b.extract (cOff * phases) ((cOff + dc) * phases)) &&
    sokSlicesMatchWeights inC kh kw hx vy cW cB? (cOff + dc) rest

/-- Check whether a CoreIR dense `.neConv` node matches a lowered SOK-split slice group + `.cConcat`. -/
def matchesCoreSokNeConv (rel : List (ValueId × ValueId)) (aIn : ValueId)
    (aInDims aOutDims : TensorDims) (aKh aKw aSy aSx aPt aPl : Nat)
    (aAct : ConvActDesc) (aHx aVy : Nat) (aEdgePad : Bool)
    (slices : List SokConvSlice) : DagAneNode → Bool
  | .neConv cIn' _ cInDims cOutDims cKh cKw cSy cSx cPt cPl false cWeights cBias? cAct cHx cVy cEdgePad =>
    isRelated rel aIn cIn' &&
    cInDims == aInDims && cOutDims == aOutDims &&
    cKh == aKh && cKw == aKw && cSy == aSy && cSx == aSx &&
    cPt == aPt && cPl == aPl &&
    cAct == aAct && cHx == aHx && cVy == aVy && cEdgePad == aEdgePad &&
    sokSlicesMatchWeights aInDims.c aKh aKw aHx aVy cWeights cBias? 0 slices
  | _ => false

/-- Validate every lowered `DagAneNode` in topological order, extending the equivalence relation
    with `(an.outId, cOut)` for every matching CoreIR node `cn` (including SOK-split dense
    `.neConv` slice groups joined by `.cConcat`). -/
def validateDagNodes (cnodes : List DagAneNode) (rel : List (ValueId × ValueId))
    (anodes : List DagAneNode) : Except String (List (ValueId × ValueId)) :=
  match anodes with
  | [] => .ok rel
  | an :: rest =>
    match findMatchingCoreNodes cnodes an rel with
    | .ok cOutIds =>
      let newPairs := cOutIds.map fun cOut => (an.outId, cOut)
      let rel' := closeIdentitySlices cnodes (newPairs ++ rel)
      validateDagNodes cnodes rel' rest
    | .error err =>
      match hSplit : splitSokNeConvGroup an rest with
      | none => .error err
      | some (aIn, aInDims, kh, kw, sy, sx, pt, pl, act, hx, vy, edgePad, slices, joinOutId, fullOutDims, rem) =>
        have _hlt : rem.length < (an :: rest).length := splitSokNeConvGroup_lt hSplit
        let cOutIds :=
          (cnodes.filter (matchesCoreSokNeConv rel aIn aInDims fullOutDims kh kw sy sx pt pl
            act hx vy edgePad slices)).map DagAneNode.outId
        if cOutIds.isEmpty then
          .error err
        else
          let newPairs := cOutIds.map fun cOut => (joinOutId, cOut)
          let rel' := closeIdentitySlices cnodes (newPairs ++ rel)
          validateDagNodes cnodes rel' rem
termination_by anodes.length

/-- Check that every lowered `AneProgram` output is related to the corresponding CoreIR output
    in `relFinal` with matching 3D dimensions. -/
def checkOutputsRelated (rel : List (ValueId × ValueId)) :
    Nat → List DagAneOutput → List DagAneOutput → Except String Unit
  | _, [], [] => .ok ()
  | oi, a :: as, c :: cs =>
    if !isRelated rel a.id c.id then
      let mapped := (rel.filter (fun p => p.1 == a.id)).map Prod.snd
      .error s!"validateCoreToAne: output ValueId mismatch (output[{oi}], ane=%{a.id} mapped to core={mapped}, expected core=%{c.id})"
    else if a.dims != c.dims then
      .error s!"validateCoreToAne: output dims mismatch (output[{oi}], ane={repr a.dims}, core={repr c.dims})"
    else
      checkOutputsRelated rel (oi + 1) as cs
  | _, _, _ =>
    .error "validateCoreToAne: output count mismatch between CoreIR and AneProgram"

/-- Fail-closed translation validator checking `lowerCoreToAne g opts = .ok ane` against `g`.
    Supports single- and multi-output graphs (`outputs.size ≥ 1`) and passes through buffer
    donations cleanly. Always fails closed whenever `extractMultiCoreDag? g = none`. -/
def validateCoreToAne (g : SSAGraph CoreOp) (ane : AneProgram) :
    Except String Unit :=
  match extractMultiCoreDag? g with
  | none =>
    .error "validateCoreToAne: CoreIR graph is outside the formally verified fp16 DAG subset"
  | some cdesc =>
    match extractMultiDagAne? ane with
    | none => .error "validateCoreToAne: lowered AneProgram is not a modelled fp16 PE/NE-Act/Conv/Pool/C-View DAG"
    | some adesc =>
      let cPlan := packRuntimeInputPlanList cdesc.inputs.toList (!cdesc.staticInputs.isEmpty) cdesc.nodes.toList
      let aPlan := packRuntimeInputPlan adesc.inputs.toList adesc.nodes.toList
      let planShape (p : RuntimeInputPackPlan) :=
        (p.isPacked, p.dedicatedRtIdxs,
         p.packedSlots.map (fun s => (s.rtIdx, s.inp.dims, s.byteOff, s.needsUnpack)),
         p.packedSurfDims, p.packedPhysIdx, p.staticPhysIdx)
      let cDagNorm := dagNeedsInputNeNorm cdesc.nodes.toList (cdesc.outputs.toList.map (·.id))
        (staticNormedIds cdesc.staticInputs.toList)
      let aDagNorm := dagNeedsInputNeNorm adesc.nodes.toList (adesc.outputs.toList.map (·.id))
        (staticNormedIds adesc.inputs.toList)
      if cdesc.needsInputNeNorm != adesc.needsInputNeNorm || cDagNorm != aDagNorm then
        .error "validateCoreToAne: CoreIR and lowered AneProgram disagree on needsInputNeNorm"
      else if cdesc.staticInputs.map (fun x => (x.dims, x.staticData?)) !=
              adesc.staticInputs.map (fun x => (x.dims, x.staticData?)) then
        .error "validateCoreToAne: static constant layout mismatch between CoreIR and AneProgram"
      else
        matchInputs adesc.runtimeInputs.toList cdesc.inputs.toList >>= fun relRt =>
        if planShape cPlan != planShape aPlan then
          .error "validateCoreToAne: runtime input packing plan mismatch between CoreIR and AneProgram"
        else
        matchStaticInputs cdesc.staticInputs.toList adesc.staticInputs.toList >>= fun relSt =>
        let rel0 := relSt ++ relRt
        let rel0' := closeIdentitySlices cdesc.nodes.toList rel0
        validateDagNodes cdesc.nodes.toList rel0' adesc.nodes.toList >>= fun relFinal =>
        checkOutputsRelated relFinal 0 adesc.outputs.toList cdesc.outputs.toList

end Vane.Backend.ValidateCoreToAne
