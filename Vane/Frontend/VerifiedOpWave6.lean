module

public import Vane.Frontend.VerifiedOpWave2
public import Vane.IR.Passes.Decompose

@[expose] public section

/-!
# Proof-Gated Verified ONNX Operator Lowering Registry — Wave 6 (`VerifiedOpWave6`)

Wave 6 verified ONNX lowering registry migrating 16 compute, pooling, linear algebra,
normalization, gather, and dequantization ONNX operators into proof-gated lowering
(moving the repository from 57 to 73 verified ONNX operators, with 16 remaining legacy operators):

1. Convolution (2): `Conv`, `ConvTranspose`
2. Spatial & Global Pooling (4): `AveragePool`, `GlobalAveragePool`, `GlobalMaxPool`, `MaxPool`
3. Linear Algebra (2): `Gemm`, `MatMul`
4. Normalization (6): `BatchNormalization`, `GroupNormalization`, `InstanceNormalization`,
   `LayerNormalization`, `RMSNormalization`, `SimplifiedLayerNormalization`
5. Indexed Gathering (1): `Gather`
6. Quantized Dequantization (1): `DequantizeLinear`

Enforced structurally by `lean-guard legacy-ratchet` and formally by the frozen specifications in
`Vane/Spec/FrozenVerifiedOpWave6.lean` and theorems in `Vane/Proofs/VerifiedOpWave6.lean`.
-/

namespace Vane.Frontend.VerifiedOpWave6

open Vane.Float16
open Vane.TaskStream
open Vane.Tiling
open Vane.Quant
open Vane.Lut
open Vane.Pool
open Vane.Conv
open Vane.IR
open Vane.Frontend.Onnx
open Vane.Frontend.VerifiedOpWave2

-- ============================================================================
-- 0. Pure Attribute Helpers & Node-Step Template
-- ============================================================================

/-- Look up an integer attribute with default value in an ONNX attribute array. -/
def attrIntWave6 (attrs : Array OnnxAttribute) (name : String) (defaultVal : Int) : Int :=
  match attrWave2? attrs name with
  | some a => a.i
  | none => defaultVal

/-- Look up an optional integer-list attribute in an ONNX attribute array. -/
def attrIntsWave6? (attrs : Array OnnxAttribute) (name : String) : Option (Array Int) :=
  (attrWave2? attrs name).map fun a => a.ints

/-- Pure emitted HighIR node step preserving `{lbl}` / `{lbl}_{suffix}` naming without passing
    `lbl` or `OnnxNode` into helpers. When `exactName? = some nm`, uses `nm` verbatim (e.g. for
    materialized named initializer constants). -/
structure Wave6NodeStep where
  suffix : String
  exactName? : Option String := none
  op : HighOp
  inputs : Array ValueId
  outputs : Array (ValueId × TensorType)
  deriving BEq, Inhabited

/-- Format the IR node name for a `Wave6NodeStep` given base label `lbl`. -/
def Wave6NodeStep.nodeName (st : Wave6NodeStep) (lbl : String) : String :=
  match st.exactName? with
  | some nm => nm
  | none => if st.suffix.isEmpty then lbl else s!"{lbl}_{st.suffix}"

/-- Join two optional IR node tag segments with `"_"`, omitting empty segments. -/
def joinWave6Tag (pfx suf : String) : String :=
  if pfx.isEmpty then suf
  else if suf.isEmpty then pfx
  else s!"{pfx}_{suf}"

-- ============================================================================
-- 1. Family 1: Convolution (`Conv`, `ConvTranspose`)
-- ============================================================================

/-- Semantic taxonomy of Wave 6 convolution ONNX operators. -/
inductive ConvOpKind where
  | conv
  | convTranspose
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Parse an ONNX `op_type` into a Wave 6 convolution operator, if supported. -/
def parseConvOp? : String → Option ConvOpKind
  | "Conv"          => some .conv
  | "ConvTranspose" => some .convTranspose
  | _               => none

/-- Compute concrete ONNX `Conv` pads `[pT, pL, pB, pR]` and output spatial dims `(ho, wo)`.
    Enforces positive strides (`sh > 0`, `sw > 0`), non-negative explicit pads, and padded extent
    `>=` kernel size fail-closed. -/
def computeConcreteConvPadsWave6
    (h w kh kw sh sw : Nat) (autoPad : String) (rawPads : Array Int) :
    Except String (Array Nat × Nat × Nat) :=
  if sh == 0 || sw == 0 then
    .error s!"Conv strides ({sh},{sw}) must be positive"
  else if kh == 0 || kw == 0 then
    .error s!"Conv kernel ({kh},{kw}) must be positive"
  else
    match autoPad with
    | "VALID" =>
      if h < kh || w < kw then
        .error s!"Conv VALID requires H>={kh} and W>={kw}, got ({h},{w})"
      else
        .ok (#[0, 0, 0, 0], (h - kh) / sh + 1, (w - kw) / sw + 1)
    | "SAME_UPPER" =>
      let ho := ceilDiv h sh
      let wo := ceilDiv w sw
      let padH := if (ho - 1) * sh + kh > h then (ho - 1) * sh + kh - h else 0
      let padW := if (wo - 1) * sw + kw > w then (wo - 1) * sw + kw - w else 0
      let pt := padH / 2
      let pl := padW / 2
      .ok (#[pt, pl, padH - pt, padW - pl], ho, wo)
    | "SAME_LOWER" =>
      let ho := ceilDiv h sh
      let wo := ceilDiv w sw
      let padH := if (ho - 1) * sh + kh > h then (ho - 1) * sh + kh - h else 0
      let padW := if (wo - 1) * sw + kw > w then (wo - 1) * sw + kw - w else 0
      let pt := (padH + 1) / 2
      let pl := (padW + 1) / 2
      .ok (#[pt, pl, padH - pt, padW - pl], ho, wo)
    | "" | "NOTSET" =>
      match rawPads.toList with
      | [p0, p1, p2, p3] =>
        if p0 < 0 then .error s!"Conv negative pad {p0}"
        else if p1 < 0 then .error s!"Conv negative pad {p1}"
        else if p2 < 0 then .error s!"Conv negative pad {p2}"
        else if p3 < 0 then .error s!"Conv negative pad {p3}"
        else
          let pt := p0.toNat; let pl := p1.toNat
          let pb := p2.toNat; let pr := p3.toNat
          if h + pt + pb < kh || w + pl + pr < kw then
            .error s!"Conv padded spatial dims ({h + pt + pb},{w + pl + pr}) < kernel ({kh},{kw})"
          else
            .ok (#[pt, pl, pb, pr], (h + pt + pb - kh) / sh + 1, (w + pl + pr - kw) / sw + 1)
      | _ =>
        .error s!"Conv pads must have length 4, got {rawPads.size}"
    | other =>
      .error s!"unsupported auto_pad '{other}'"

/-- Validated lowering plan for ONNX `Conv` (1D `[1,C,L]` or 2D `[1,C,H,W]`, standard or dilated). -/
structure ConvPlan where
  isConv1d : Bool
  cin : Nat
  h : Nat
  w : Nat
  cout : Nat
  cinPerG : Nat
  kh0 : Nat
  kw0 : Nat
  dh : Nat
  dw : Nat
  effKH : Nat
  effKW : Nat
  sh : Nat
  sw : Nat
  group : Nat
  pads : Array Nat
  ho : Nat
  wo : Nat
  hasBias : Bool
  outShape : Array Nat
  coreOp : CoreOp
  deriving BEq, Inhabited

/-- Pure kernel-reducible `auto_pad` canonicalizer avoiding `String.toUpper` on standard ONNX
    values (`"NOTSET"`, `""`, `"VALID"`, `"SAME_UPPER"`, `"SAME_LOWER"`). -/
def normalizeAutoPadWave6 (s : String) : String :=
  match s with
  | "" | "NOTSET" | "notset" => "NOTSET"
  | "VALID" | "valid" => "VALID"
  | "SAME_UPPER" | "same_upper" => "SAME_UPPER"
  | "SAME_LOWER" | "same_lower" => "SAME_LOWER"
  | other => other.toUpper

/-- Parse and validate ONNX `Conv` attributes, shapes, dilations, strides, pads, groups, and
    optional bias shape fail-closed into a `ConvPlan`. -/
def parseConvDilationsWave6 (isConv1d : Bool) (attrs : Array OnnxAttribute) :
    Except String (Nat × Nat) :=
  if isConv1d then
    match attrIntsWave6? attrs "dilations" with
    | some dils =>
      match dils.toList with
      | [d0] =>
        if d0 <= 0 then .error s!"Conv1d dilations must be 1 positive int, got {dils.toList}"
        else .ok (1, d0.toNat)
      | _ => .error s!"Conv1d dilations must be 1 positive int, got {dils.toList}"
    | none => .ok (1, 1)
  else
    match attrIntsWave6? attrs "dilations" with
    | some dils =>
      match dils.toList with
      | [d0, d1] =>
        if d0 <= 0 || d1 <= 0 then
          .error s!"Conv dilations must be 2 positive ints, got {dils.toList}"
        else .ok (d0.toNat, d1.toNat)
      | _ => .error s!"Conv dilations must be 2 positive ints, got {dils.toList}"
    | none => .ok (1, 1)

def parseConvGeomWave6 (isConv1d : Bool) (attrs : Array OnnxAttribute)
    (xShape wShape : Array Nat) :
    Except String (Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Nat × Array Int) :=
  if isConv1d then
    match wShape.toList with
    | [co, cpg, kw1] =>
      let kOk : Except String Unit := match attrIntsWave6? attrs "kernel_shape" with
        | some kShape =>
          if kShape.size != 1 || kShape[0]! != (kw1 : Int) then
            .error s!"Conv1d kernel_shape {kShape.toList} != weight kernel dim [{kw1}]"
          else .ok ()
        | none => .ok ()
      match kOk with
      | .error e => .error e
      | .ok () =>
        let swRes : Except String Nat := match attrIntsWave6? attrs "strides" with
          | some stArr =>
            match stArr.toList with
            | [s0] =>
              if s0 <= 0 then .error s!"Conv1d strides must be 1 positive int, got {stArr.toList}"
              else .ok s0.toNat
            | _ => .error s!"Conv1d strides must be 1 positive int, got {stArr.toList}"
          | none => .ok 1
        match swRes with
        | .error e => .error e
        | .ok sw1 =>
          let rpRes : Except String (Array Int) := match attrIntsWave6? attrs "pads" with
            | some ps =>
              match ps.toList with
              | [p0, p1] => .ok #[0, p0, 0, p1]
              | _ => .error s!"Conv1d pads must have length 2, got {ps.toList}"
            | none => .ok #[0, 0, 0, 0]
          match rpRes with
          | .error e => .error e
          | .ok rp => .ok (xShape[1]!, 1, xShape[2]!, co, cpg, 1, kw1, 1, sw1, rp)
    | _ => .error s!"Conv1d weight must be 3D [Cout,Cin/G,K], got shape {wShape.toList}"
  else
    match wShape.toList with
    | [co, cpg, kh2, kw2] =>
      let kOk : Except String Unit := match attrIntsWave6? attrs "kernel_shape" with
        | some kShape =>
          if kShape.size != 2 || kShape[0]! != (kh2 : Int) || kShape[1]! != (kw2 : Int) then
            .error s!"Conv kernel_shape {kShape.toList} != weight kernel dims [{kh2},{kw2}]"
          else .ok ()
        | none => .ok ()
      match kOk with
      | .error e => .error e
      | .ok () =>
        let stRes : Except String (Nat × Nat) := match attrIntsWave6? attrs "strides" with
          | some stArr =>
            match stArr.toList with
            | [s0, s1] =>
              if s0 <= 0 || s1 <= 0 then
                .error s!"strides must be 2 positive ints, got {stArr.toList}"
              else .ok (s0.toNat, s1.toNat)
            | _ => .error s!"strides must be 2 positive ints, got {stArr.toList}"
          | none => .ok (1, 1)
        match stRes with
        | .error e => .error e
        | .ok (sh2, sw2) =>
          let rpRes : Except String (Array Int) := match attrIntsWave6? attrs "pads" with
            | some ps =>
              if ps.size != 4 then .error s!"pads must have length 4, got {ps.toList}"
              else .ok ps
            | none => .ok #[0, 0, 0, 0]
          match rpRes with
          | .error e => .error e
          | .ok rp => .ok (xShape[1]!, xShape[2]!, xShape[3]!, co, cpg, kh2, kw2, sh2, sw2, rp)
    | _ => .error s!"weight must be 4D [Cout,Cin/G,kH,kW], got shape {wShape.toList}"

def planConvWave6
    (attrs : Array OnnxAttribute)
    (xShape wShape : Array Nat) (bShape? : Option (Array Nat)) :
    Except String ConvPlan :=
  if xShape.size != 4 && xShape.size != 3 then
    .error s!"Conv requires 4D [1,C,H,W] or 3D [1,C,L] input, got rank {xShape.size} ({xShape.toList})"
  else
    let isConv1d := xShape.size == 3
    if xShape[0]! != 1 then
      .error s!"Conv batch dimension N={xShape[0]!} != 1"
    else
      match parseConvDilationsWave6 isConv1d attrs with
      | .error e => .error e
      | .ok (dh, dw) =>
        match attrStringCheckedWave2 attrs "auto_pad" "NOTSET" with
        | .error e => .error e
        | .ok apRaw =>
          let autoPad := normalizeAutoPadWave6 apRaw
          match parseConvGeomWave6 isConv1d attrs xShape wShape with
          | .error e => .error e
          | .ok (cin, h, w, cout, cinPerG, kh0, kw0, sh, sw, rawPads) =>
            if cin == 0 || h == 0 || w == 0 || cout == 0 || cinPerG == 0 || kh0 == 0 || kw0 == 0 then
              .error s!"Conv dims must all be positive (input={xShape.toList}, weight={wShape.toList})"
            else
              let groupInt := attrIntWave6 attrs "group" 1
              if groupInt <= 0 then
                .error s!"invalid group={groupInt}"
              else
                let group := groupInt.toNat
                if cin % group != 0 || cout % group != 0 || cin / group != cinPerG then
                  .error s!"incompatible Conv channels cin={cin} cout={cout} group={group} weight_cin_per_g={cinPerG}"
                else
                  let effKH := (kh0 - 1) * dh + 1
                  let effKW := (kw0 - 1) * dw + 1
                  match computeConcreteConvPadsWave6 h w effKH effKW sh sw autoPad rawPads with
                  | .error e => .error e
                  | .ok (pads, ho, wo) =>
                    let biasRes : Except String Bool := match bShape? with
                      | none => .ok false
                      | some bSh =>
                        if bSh.size != 1 || bSh[0]! != cout then
                          .error s!"bias must have shape [{cout}], got {bSh.toList}"
                        else .ok true
                    match biasRes with
                    | .error e => .error e
                    | .ok hasBias =>
                      let outShape := if isConv1d then #[1, cout, wo] else #[1, cout, ho, wo]
                      let cop : CoreOp := .conv effKH effKW sh sw pads group hasBias .none
                      .ok {
                        isConv1d := isConv1d, cin := cin, h := h, w := w, cout := cout, cinPerG := cinPerG,
                        kh0 := kh0, kw0 := kw0, dh := dh, dw := dw, effKH := effKH, effKW := effKW,
                        sh := sh, sw := sw, group := group, pads := pads, ho := ho, wo := wo,
                        hasBias := hasBias, outShape := outShape, coreOp := cop
                      }

/-- Build the core `CoreOp.conv` node step for a validated `ConvPlan` given ready 4D SSA inputs
    `xVid`, `wVid`, optional `bVid?`, and output SSA ID `outVid`. Used directly by `Lower.lean`
    for standard 2D `Conv` (`suffix := ""`) and as the core step inside 1D/dilated wrappers. -/
def buildConv2dCoreWave6Steps
    (plan : ConvPlan) (xVid wVid : ValueId) (bVid? : Option ValueId) (outVid : ValueId) :
    ValueId × Array Wave6NodeStep × ValueId :=
  let convInps := match bVid? with | some bv => #[xVid, wVid, bv] | none => #[xVid, wVid]
  let convOutTy : TensorType := { shape := #[1, plan.cout, plan.ho, plan.wo], dtype := .fp16 }
  (outVid, #[{
    suffix := if plan.isConv1d then "conv" else ""
    op := .core plan.coreOp
    inputs := convInps
    outputs := #[(outVid, convOutTy)]
  }], outVid + 1)

/-- Compute concrete ONNX `ConvTranspose` pads `[pT, pL, pB, pR]` and output spatial dims `(ho, wo)`. -/
def computeConvTransposePadsWave6
    (h w kh kw sh sw dh dw opH opW : Nat)
    (autoPad : String) (rawPads? : Option (Array Int)) (outShape? : Option (Array Int)) :
    Except String (Array Nat × Nat × Nat) :=
  if h == 0 || w == 0 || kh == 0 || kw == 0 || sh == 0 || sw == 0 || dh == 0 || dw == 0 then
    .error s!"ConvTranspose geometry dims must all be positive"
  else
    let ekH := (kh - 1) * dh + 1
    let ekW := (kw - 1) * dw + 1
    let baseH := sh * (h - 1) + ekH
    let baseW := sw * (w - 1) + ekW
    let rawH := baseH + opH
    let rawW := baseW + opW
    let maxOpH := Nat.max sh dh
    let maxOpW := Nat.max sw dw
    let validAuto := autoPad == "" || autoPad == "NOTSET" || autoPad == "VALID" ||
      autoPad == "SAME_UPPER" || autoPad == "SAME_LOWER"
    if !validAuto then
      .error s!"ConvTranspose unsupported auto_pad '{autoPad}'"
    else
      let checkDerivedIn (pt pl pb pr oh ow : Nat) : Except String Unit :=
        if oh + pt + pb < opH + ekH || ow + pl + pr < opW + ekW then
          .error s!"ConvTranspose output dims [{oh},{ow}] with pads [{pt},{pl},{pb},{pr}] smaller than output_padding+effective kernel [{opH + ekH},{opW + ekW}]"
        else
          let derivedH := (oh + pt + pb - opH - ekH) / sh + 1
          let derivedW := (ow + pl + pr - opW - ekW) / sw + 1
          if derivedH != h || derivedW != w then
            .error s!"ConvTranspose output dims [{oh},{ow}] incompatible with input [{h},{w}] (derived input [{derivedH},{derivedW}])"
          else if oh + pt + pb >= baseH + maxOpH || ow + pl + pr >= baseW + maxOpW then
            .error s!"ConvTranspose output dims [{oh},{ow}] incompatible with input [{h},{w}] (exceeds max output_padding [{maxOpH - 1},{maxOpW - 1}])"
          else .ok ()
      match outShape? with
      | some os =>
        match os.toList with
        | [os0, os1] =>
          if os0 <= 0 || os1 <= 0 then
            .error s!"ConvTranspose output_shape must be 2 positive ints, got {os.toList}"
          else
            let oh := os0.toNat; let ow := os1.toNat
            if autoPad == "VALID" then
              if oh < rawH || ow < rawW then
                .error s!"ConvTranspose output_shape [{oh},{ow}] incompatible with auto_pad='VALID' (requires >= [{rawH},{rawW}])"
              else match checkDerivedIn 0 0 0 0 oh ow with
                | .error e => .error e
                | .ok () => .ok (#[0, 0, 0, 0], oh, ow)
            else
              let totalPadH := if rawH >= oh then rawH - oh else 0
              let totalPadW := if rawW >= ow then rawW - ow else 0
              let (pt, pl) :=
                if autoPad == "SAME_UPPER" then (totalPadH / 2, totalPadW / 2)
                else ((totalPadH + 1) / 2, (totalPadW + 1) / 2)
              let pb := totalPadH - pt; let pr := totalPadW - pl
              match checkDerivedIn pt pl pb pr oh ow with
              | .error e => .error e
              | .ok () => .ok (#[pt, pl, pb, pr], oh, ow)
        | _ => .error s!"ConvTranspose output_shape must be 2 positive ints, got {os.toList}"
      | none =>
        match autoPad with
        | "VALID" =>
          .ok (#[0, 0, 0, 0], rawH, rawW)
        | "SAME_UPPER" =>
          let oh := h * sh; let ow := w * sw
          let totalPadH := if rawH >= oh then rawH - oh else 0
          let totalPadW := if rawW >= ow then rawW - ow else 0
          let pt := totalPadH / 2; let pl := totalPadW / 2
          let pb := totalPadH - pt; let pr := totalPadW - pl
          match checkDerivedIn pt pl pb pr oh ow with
          | .error e => .error e
          | .ok () => .ok (#[pt, pl, pb, pr], oh, ow)
        | "SAME_LOWER" =>
          let oh := h * sh; let ow := w * sw
          let totalPadH := if rawH >= oh then rawH - oh else 0
          let totalPadW := if rawW >= ow then rawW - ow else 0
          let pt := (totalPadH + 1) / 2; let pl := (totalPadW + 1) / 2
          let pb := totalPadH - pt; let pr := totalPadW - pl
          match checkDerivedIn pt pl pb pr oh ow with
          | .error e => .error e
          | .ok () => .ok (#[pt, pl, pb, pr], oh, ow)
        | _ =>
          let rawPads := rawPads?.getD #[0, 0, 0, 0]
          match rawPads.toList with
          | [p0, p1, p2, p3] =>
            if p0 < 0 then .error s!"ConvTranspose negative pad {p0}"
            else if p1 < 0 then .error s!"ConvTranspose negative pad {p1}"
            else if p2 < 0 then .error s!"ConvTranspose negative pad {p2}"
            else if p3 < 0 then .error s!"ConvTranspose negative pad {p3}"
            else
              let pt := p0.toNat; let pl := p1.toNat
              let pb := p2.toNat; let pr := p3.toNat
              if rawH <= pt + pb || rawW <= pl + pr then
                .error s!"ConvTranspose pads [{pt},{pl},{pb},{pr}] leave non-positive output dims from raw [{rawH},{rawW}]"
              else .ok (#[pt, pl, pb, pr], rawH - pt - pb, rawW - pl - pr)
          | _ => .error s!"ConvTranspose pads must have length 4, got {rawPads.size}"

/-- Compute minimal hardware-native `(padBefore, padAfter, pk, convDim)` for one polyphase axis
    given input extent `dim`, target grid extent `gridDim >= 1`, and active input-offset range
    `[minD, maxD]`. Guarantees `pk >= 1`, `padBefore < pk`, `convDim >= gridDim`,
    `0 <= d + padBefore < pk` for all `d ∈ [minD, maxD]`, and avoids the H16 `2×2` `padBefore=0`
    overhang condition. -/
def computePolyphaseAxisGeometryWave6 (dim gridDim : Nat) (minD maxD : Int) :
    Nat × Nat × Nat × Nat :=
  let pt0 : Nat := Nat.max
    (if minD < 0 then (-minD).toNat else 0)
    (if gridDim > dim then gridDim - dim else 0)
  let needKFromMax : Nat :=
    if (pt0 : Int) + maxD + 1 > 0 then ((pt0 : Int) + maxD + 1).toNat else 1
  let pk0 : Nat := Nat.max 1 (Nat.max (pt0 + 1) needKFromMax)
  let pb0 : Nat :=
    if gridDim + pk0 - 1 > dim + pt0 then gridDim + pk0 - 1 - (dim + pt0) else 0
  let (pt, pk, pb) :=
    if pk0 == 2 && pt0 == 0 && pb0 > 0 then (1, 3, pb0)
    else (pt0, pk0, pb0)
  let convDim := dim + pt + pb - pk + 1
  (pt, pb, pk, convDim)

/-- Validated lowering plan for ONNX `ConvTranspose` on 4D `[1, Cin, H, W]`. -/
structure ConvTransposePlan where
  cin : Nat
  h : Nat
  w : Nat
  cout : Nat
  cinPerG : Nat
  coutPerG : Nat
  kh : Nat
  kw : Nat
  sh : Nat
  sw : Nat
  dh : Nat
  dw : Nat
  opH : Nat
  opW : Nat
  group : Nat
  pads : Array Nat
  ho : Nat
  wo : Nat
  hasBias : Bool
  outShape : Array Nat
  deriving BEq, Inhabited

/-- Parse and validate ONNX `ConvTranspose` attributes, shapes, strides, dilations,
    `output_padding`, `output_shape`, `auto_pad`/`pads`, groups, and optional bias shape
    fail-closed into a `ConvTransposePlan`. -/
def planConvTransposeWave6
    (attrs : Array OnnxAttribute)
    (xShape wShape : Array Nat) (bShape? : Option (Array Nat)) (allowViewOps : Bool) :
    Except String ConvTransposePlan :=
  match xShape.toList with
  | [n, cin, h, w] =>
    if n != 1 then
      .error s!"ConvTranspose batch dimension N={n} != 1"
    else if cin == 0 || h == 0 || w == 0 then
      .error s!"ConvTranspose input dims [1,{cin},{h},{w}] must all be > 0"
    else
      match wShape.toList with
      | [wCin, coutPerG, kh, kw] =>
        if wCin != cin || coutPerG == 0 || kh == 0 || kw == 0 then
          .error s!"incompatible ConvTranspose weight shape {wShape.toList} for Cin={cin}"
        else
          let kOk : Except String Unit := match attrIntsWave6? attrs "kernel_shape" with
            | some kShape =>
              if kShape.size != 2 || kShape[0]! != (kh : Int) || kShape[1]! != (kw : Int) then
                .error s!"ConvTranspose kernel_shape {kShape.toList} != weight kernel dims [{kh},{kw}]"
              else .ok ()
            | none => .ok ()
          match kOk with
          | .error e => .error e
          | .ok () =>
            let groupInt := attrIntWave6 attrs "group" 1
            if groupInt <= 0 then
              .error s!"ConvTranspose invalid group={groupInt}"
            else
              let group := groupInt.toNat
              if cin % group != 0 then
                .error s!"incompatible ConvTranspose channels Cin={cin} not divisible by group={group}"
              else
                let cinPerG := cin / group
                let cout := coutPerG * group
                let stRes : Except String (Nat × Nat) := match attrIntsWave6? attrs "strides" with
                  | some st =>
                    match st.toList with
                    | [s0, s1] =>
                      if s0 <= 0 || s1 <= 0 then
                        .error s!"ConvTranspose strides must be 2 positive ints, got {st.toList}"
                      else .ok (s0.toNat, s1.toNat)
                    | _ => .error s!"ConvTranspose strides must be 2 positive ints, got {st.toList}"
                  | none => .ok (1, 1)
                match stRes with
                | .error e => .error e
                | .ok (sh, sw) =>
                  let dilRes : Except String (Nat × Nat) := match attrIntsWave6? attrs "dilations" with
                    | some ds =>
                      match ds.toList with
                      | [d0, d1] =>
                        if d0 <= 0 || d1 <= 0 then
                          .error s!"ConvTranspose dilations must be 2 positive ints, got {ds.toList}"
                        else .ok (d0.toNat, d1.toNat)
                      | _ => .error s!"ConvTranspose dilations must be 2 positive ints, got {ds.toList}"
                    | none => .ok (1, 1)
                  match dilRes with
                  | .error e => .error e
                  | .ok (dh, dw) =>
                    let opRes : Except String (Nat × Nat) := match attrIntsWave6? attrs "output_padding" with
                      | some ops =>
                        match ops.toList with
                        | [o0, o1] =>
                          let maxH := Nat.max sh dh; let maxW := Nat.max sw dw
                          if o0 < 0 || o1 < 0 || o0 >= (maxH : Int) || o1 >= (maxW : Int) then
                            .error s!"ConvTranspose invalid output_padding {ops.toList} (must satisfy 0 <= opH < max({sh},{dh}) and 0 <= opW < max({sw},{dw}))"
                          else .ok (o0.toNat, o1.toNat)
                        | _ => .error s!"ConvTranspose output_padding must have length 2, got {ops.toList}"
                      | none => .ok (0, 0)
                    match opRes with
                    | .error e => .error e
                    | .ok (opH, opW) =>
                      match attrStringCheckedWave2 attrs "auto_pad" "NOTSET" with
                      | .error e => .error e
                      | .ok apRaw =>
                        let autoPad := normalizeAutoPadWave6 apRaw
                        match computeConvTransposePadsWave6 h w kh kw sh sw dh dw opH opW
                            autoPad (attrIntsWave6? attrs "pads") (attrIntsWave6? attrs "output_shape") with
                        | .error e => .error e
                        | .ok (pads, ho, wo) =>
                          if (sh > 1 || sw > 1) && !allowViewOps then
                            .error s!"ConvTranspose with strides=({sh},{sw}) requires --allow-view-ops=true"
                          else
                            let biasRes : Except String Bool := match bShape? with
                              | none => .ok false
                              | some bSh =>
                                if bSh.size != 1 || bSh[0]! != cout then
                                  .error s!"ConvTranspose bias must have shape [{cout}], got {bSh.toList}"
                                else .ok true
                            match biasRes with
                            | .error e => .error e
                            | .ok hasBias =>
                              .ok {
                                cin := cin, h := h, w := w, cout := cout, cinPerG := cinPerG, coutPerG := coutPerG,
                                kh := kh, kw := kw, sh := sh, sw := sw, dh := dh, dw := dw, opH := opH, opW := opW,
                                group := group, pads := pads, ho := ho, wo := wo, hasBias := hasBias,
                                outShape := #[1, cout, ho, wo]
                              }
      | _ =>
        .error s!"ConvTranspose weight must be 4D [Cin,Cout/G,kH,kW], got shape {wShape.toList}"
  | _ =>
    .error s!"ConvTranspose requires 4D [1,C,H,W] input, got rank {xShape.size} ({xShape.toList})"

-- ============================================================================
-- 2. Family 2: Spatial & Global Pooling (`MaxPool`, `AveragePool`,
--    `GlobalAveragePool`, `GlobalMaxPool`)
-- ============================================================================

/-- Semantic taxonomy of Wave 6 pooling ONNX operators. -/
inductive PoolOpKind where
  | maxPool
  | averagePool
  | globalAveragePool
  | globalMaxPool
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Parse an ONNX `op_type` into a Wave 6 pooling operator, if supported. -/
def parsePoolOp? : String → Option PoolOpKind
  | "MaxPool"           => some .maxPool
  | "AveragePool"       => some .averagePool
  | "GlobalAveragePool" => some .globalAveragePool
  | "GlobalMaxPool"     => some .globalMaxPool
  | _                   => none

/-- Validated lowering plan for 2D local pooling (`MaxPool`, `AveragePool`). -/
structure LocalPoolPlan where
  kind : PoolKind
  kh : Nat
  kw : Nat
  sh : Nat
  sw : Nat
  padMode : PoolPad
  excludePad : Bool
  outShape : Array Nat
  coreOp : CoreOp
  deriving BEq, Inhabited

/-- Parse and validate ONNX `MaxPool` / `AveragePool` attributes and 4D shape fail-closed into
    a `LocalPoolPlan` matching `resolvePoolBackend`. -/
def planLocalPoolWave6
    (target : Target) (kind : PoolKind) (attrs : Array OnnxAttribute) (xShape : Array Nat) :
    Except String LocalPoolPlan :=
  match xShape.toList with
  | [n, c, h, w] =>
    if n != 1 then
      .error s!"{kind.opName} batch dimension N={n} != 1"
    else
      match attrIntsWave6? attrs "kernel_shape" with
      | none => .error "missing kernel_shape attribute"
      | some kShape =>
        let kRes : Except String (Nat × Nat) := match kShape.toList with
          | [k0, k1] =>
            if k0 <= 0 || k1 <= 0 then
              .error s!"kernel_shape attribute must be 2 positive ints, got {kShape.toList}"
            else .ok (k0.toNat, k1.toNat)
          | _ => .error s!"kernel_shape attribute must be 2 positive ints, got {kShape.toList}"
        match kRes with
        | .error e => .error e
        | .ok (kh, kw) =>
          if attrIntWave6 attrs "ceil_mode" 0 != 0 then
            .error "ceil_mode != 0 is not supported"
          else
            let dOk : Except String Unit := match attrIntsWave6? attrs "dilations" with
              | some dils =>
                if dils.size != 2 || dils[0]! != 1 || dils[1]! != 1 then
                  .error s!"unsupported dilations {dils.toList} (only [1,1] is supported)"
                else .ok ()
              | none => .ok ()
            match dOk with
            | .error e => .error e
            | .ok () =>
              let stRes : Except String (Nat × Nat) := match attrIntsWave6? attrs "strides" with
                | some st =>
                  match st.toList with
                  | [s0, s1] =>
                    if s0 <= 0 || s1 <= 0 then
                      .error s!"pool strides must be 2 positive ints, got {st.toList}"
                    else .ok (s0.toNat, s1.toNat)
                  | _ => .error s!"pool strides must be 2 positive ints, got {st.toList}"
                | none => .ok (1, 1)
              match stRes with
              | .error e => .error e
              | .ok (sh, sw) =>
                match attrStringCheckedWave2 attrs "auto_pad" "NOTSET" with
                | .error e => .error e
                | .ok apRaw =>
                  let autoPad := normalizeAutoPadWave6 apRaw
                  let pRes : Except String (Nat × Nat × Nat × Nat) := match attrIntsWave6? attrs "pads" with
                    | some ps =>
                      match ps.toList with
                      | [p0, p1, p2, p3] =>
                        if p0 < 0 then .error s!"negative pool pad {p0}"
                        else if p1 < 0 then .error s!"negative pool pad {p1}"
                        else if p2 < 0 then .error s!"negative pool pad {p2}"
                        else if p3 < 0 then .error s!"negative pool pad {p3}"
                        else .ok (p0.toNat, p1.toNat, p2.toNat, p3.toNat)
                      | _ => .error s!"pads must have length 4, got {ps.toList}"
                    | none => .ok (0, 0, 0, 0)
                  match pRes with
                  | .error e => .error e
                  | .ok (ptRaw, plRaw, pbRaw, prRaw) =>
                    let pmRes : Except String PoolPad := match autoPad with
                      | "VALID" => .ok .valid
                      | "SAME_UPPER" => .ok .same
                      | "SAME_LOWER" =>
                        let ohTmp := ceilDiv h sh
                        let padH := if (ohTmp - 1) * sh + kh > h then (ohTmp - 1) * sh + kh - h else 0
                        let owTmp := ceilDiv w sw
                        let padW := if (owTmp - 1) * sw + kw > w then (owTmp - 1) * sw + kw - w else 0
                        let pt := (padH + 1) / 2; let pb := padH - pt
                        let pl := (padW + 1) / 2; let pr := padW - pl
                        if pt == 0 && pb == 0 && pl == 0 && pr == 0 then .ok .valid else .ok (.custom pt pb pl pr)
                      | "" | "NOTSET" =>
                        if ptRaw == 0 && pbRaw == 0 && plRaw == 0 && prRaw == 0 then .ok .valid
                        else .ok (.custom ptRaw pbRaw plRaw prRaw)
                      | other => .error s!"unsupported auto_pad '{other}'"
                    match pmRes with
                    | .error e => .error e
                    | .ok padMode =>
                      let excl := match kind with
                        | .avg => attrIntWave6 attrs "count_include_pad" 0 == 0
                        | .max => true
                      let pspec : PoolSpec := {
                        target := target, op := kind, dims := { c := c, h := h, w := w },
                        kh := kh, kw := kw, sh := sh, sw := sw, pad := padMode, excludePad := excl
                      }
                      match resolvePoolBackend pspec with
                      | .error e => .error e
                      | .ok (_, gh, gw) =>
                        .ok {
                          kind := kind, kh := kh, kw := kw, sh := sh, sw := sw,
                          padMode := padMode, excludePad := excl,
                          outShape := #[1, c, gh.out, gw.out],
                          coreOp := .pool kind kh kw sh sw padMode excl
                        }
  | _ =>
    .error s!"{kind.opName} requires 4D [1,C,H,W] input, got rank {xShape.size} ({xShape.toList})"

/-- Build the single CoreIR `CoreOp.pool` node step for a validated `LocalPoolPlan`. -/
def buildLocalPoolWave6Steps (plan : LocalPoolPlan) (xVid outVid : ValueId) :
    ValueId × Array Wave6NodeStep × ValueId :=
  let outTy : TensorType := { shape := plan.outShape, dtype := .fp16 }
  (outVid, #[{
    suffix := ""
    op := .core plan.coreOp
    inputs := #[xVid]
    outputs := #[(outVid, outTy)]
  }], outVid + 1)

/-- Validated lowering plan for global spatial pooling (`GlobalAveragePool`, `GlobalMaxPool`). -/
structure GlobalPoolPlan where
  redOp : ReduceOp
  outShape : Array Nat
  coreOp : CoreOp
  deriving BEq, Inhabited

/-- Parse and validate ONNX `GlobalAveragePool` / `GlobalMaxPool` on 4D `[1, C, H, W]`. -/
def planGlobalPoolWave6 (isMax : Bool) (xShape : Array Nat) : Except String GlobalPoolPlan :=
  match xShape.toList with
  | [1, c, h, w] =>
    if c == 0 || h == 0 || w == 0 then
      .error s!"GlobalPool input dims [1,{c},{h},{w}] must all be > 0"
    else
      let redOp : ReduceOp := if isMax then .max else .mean
      .ok {
        redOp := redOp,
        outShape := #[1, c, 1, 1],
        coreOp := .reduce redOp #[2, 3] true 0
      }
  | _ =>
    .error s!"GlobalPool requires 4D [1,C,H,W] input, got rank {xShape.size} ({xShape.toList})"

/-- Build the single CoreIR `CoreOp.reduce` node step for a validated `GlobalPoolPlan`. -/
def buildGlobalPoolWave6Steps (plan : GlobalPoolPlan) (xVid outVid : ValueId) :
    ValueId × Array Wave6NodeStep × ValueId :=
  let outTy : TensorType := { shape := plan.outShape, dtype := .fp16 }
  (outVid, #[{
    suffix := ""
    op := .core plan.coreOp
    inputs := #[xVid]
    outputs := #[(outVid, outTy)]
  }], outVid + 1)

-- ============================================================================
-- 3. Family 3: Linear Algebra (`Gemm`, `MatMul`)
-- ============================================================================

/-- Semantic taxonomy of Wave 6 linear-algebra ONNX operators. -/
inductive LinearOpKind where
  | gemm
  | matMul
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Parse an ONNX `op_type` into a Wave 6 linear-algebra operator, if supported. -/
def parseLinearOp? : String → Option LinearOpKind
  | "Gemm"   => some .gemm
  | "MatMul" => some .matMul
  | _        => none

/-- Validated lowering plan for ONNX `Gemm(A, B[, C])` -> `1×1` dense `CoreOp.conv`. -/
structure GemmPlan where
  cin : Nat
  cout : Nat
  transB : Bool
  alpha : Float
  beta : Float
  hasBias : Bool
  wShape : Array Nat
  outShape : Array Nat
  coreOp : CoreOp
  deriving BEq, Inhabited

/-- Parse and validate ONNX `Gemm` attributes, input shape (`[1, Cin]` or `[1, Cin, 1, 1]`),
    2D constant weight shape, and optional bias element count fail-closed into a `GemmPlan`. -/
def planGemmWave6
    (attrs : Array OnnxAttribute)
    (xShape wShape : Array Nat) (bElems? : Option Nat) :
    Except String GemmPlan :=
  let inRes : Except String (Bool × Nat) := match xShape.toList with
    | [1, c] =>
      if c == 0 then .error "Gemm input Cin must be > 0"
      else .ok (true, c)
    | [1, c, 1, 1] =>
      if c == 0 then .error "Gemm input Cin must be > 0"
      else .ok (false, c)
    | [1, c, h, w] =>
      .error s!"Gemm requires 2D input [1, Cin] (normalized [1, Cin, 1, 1]), got [1, {c}, {h}, {w}]"
    | _ =>
      .error s!"Gemm requires 2D [1,Cin] or 4D [1,Cin,1,1] input, got rank {xShape.size} ({xShape.toList})"
  match inRes with
  | .error e => .error e
  | .ok (is2D, cin) =>
    match wShape.toList with
    | [b0, b1] =>
      let transA := attrIntWave6 attrs "transA" 0
      let transBInt := attrIntWave6 attrs "transB" 0
      let alpha := attrFloatWave2 attrs "alpha" 1.0
      let beta := attrFloatWave2 attrs "beta" 1.0
      if transA != 0 then
        .error s!"transA={transA} is not supported (expected 0)"
      else
        let transB := transBInt != 0
        let coutRes : Except String Nat :=
          if transB then
            if b1 != cin then
              .error s!"weight shape [{b0},{b1}] (transB=1) incompatible with Cin={cin}"
            else .ok b0
          else
            if b0 != cin then
              .error s!"weight shape [{b0},{b1}] (transB=0) incompatible with Cin={cin}"
            else .ok b1
        match coutRes with
        | .error e => .error e
        | .ok cout =>
          if cout == 0 then
            .error "Gemm output Cout must be > 0"
          else
            let biasRes : Except String Bool := match bElems? with
              | none => .ok false
              | some n =>
                if n != 1 && n != cout then
                  .error s!"bias length {n} incompatible with Cout={cout}"
                else .ok true
            match biasRes with
            | .error e => .error e
            | .ok hasBias =>
              let outShape := if is2D then #[1, cout] else #[1, cout, 1, 1]
              .ok {
                cin := cin, cout := cout, transB := transB, alpha := alpha, beta := beta,
                hasBias := hasBias, wShape := #[cout, cin, 1, 1], outShape := outShape,
                coreOp := .conv 1 1 1 1 #[0, 0, 0, 0] 1 hasBias .none
              }
    | _ => .error s!"weight must be 2D, got shape {wShape.toList}"

/-- Build the CoreIR `1×1` dense `CoreOp.conv` node step for a validated `GemmPlan` given input
    `xVid`, packed weight `wVid`, optional packed bias `bVid?`, and output SSA ID `outVid`. -/
def buildGemmCoreWave6Steps
    (plan : GemmPlan) (xVid wVid : ValueId) (bVid? : Option ValueId) (outVid : ValueId) :
    ValueId × Array Wave6NodeStep × ValueId :=
  let convInps := match bVid? with | some bv => #[xVid, wVid, bv] | none => #[xVid, wVid]
  let outTy : TensorType := { shape := plan.outShape, dtype := .fp16 }
  (outVid, #[{
    suffix := ""
    op := .core plan.coreOp
    inputs := convInps
    outputs := #[(outVid, outTy)]
  }], outVid + 1)

/-- Validated lowering plan for static-weight `MatMul(X, const W)` -> `1×1` `CoreOp.conv`. -/
structure StaticMatMulPlan where
  cin : Nat
  cout : Nat
  wShape : Array Nat
  outShape : Array Nat
  coreOp : CoreOp
  deriving BEq, Inhabited

/-- Parse and validate static-weight `MatMul(X, const W)` on 2D `[1, Cin]` or 4D `[1, Cin, H, W]`. -/
def planStaticMatMulWave6 (xShape wShape : Array Nat) : Except String StaticMatMulPlan :=
  let inRes : Except String (Nat × Option (Nat × Nat)) := match xShape.toList with
    | [1, c] =>
      if c == 0 then .error "static MatMul Cin must be > 0"
      else .ok (c, none)
    | [1, c, h, w] =>
      if c == 0 || h == 0 || w == 0 then .error s!"static MatMul input dims [1,{c},{h},{w}] must all be > 0"
      else .ok (c, some (h, w))
    | _ =>
      .error s!"static-weight MatMul requires 2D [1,C] or 4D [1,C,H,W] input, got rank {xShape.size} ({xShape.toList})"
  match inRes with
  | .error e => .error e
  | .ok (cin, outDims?) =>
    match wShape.toList with
    | [b0, cout] =>
      if b0 != cin then
        .error s!"weight shape [{b0},{cout}] incompatible with Cin={cin}"
      else if cout == 0 then
        .error "static MatMul Cout must be > 0"
      else
        let outShape := match outDims? with
          | none => #[1, cout]
          | some (h, w) => #[1, cout, h, w]
        .ok {
          cin := cin, cout := cout, wShape := #[cout, cin, 1, 1], outShape := outShape,
          coreOp := .conv 1 1 1 1 #[0, 0, 0, 0] 1 false .none
        }
    | _ => .error s!"static MatMul weight must be 2D, got shape {wShape.toList}"

/-- Build the CoreIR `1×1` `CoreOp.conv` node step for a validated `StaticMatMulPlan` given input
    `xVid`, packed weight `wVid`, and output SSA ID `outVid`. -/
def buildStaticMatMulCoreWave6Steps
    (plan : StaticMatMulPlan) (xVid wVid outVid : ValueId) :
    ValueId × Array Wave6NodeStep × ValueId :=
  let outTy : TensorType := { shape := plan.outShape, dtype := .fp16 }
  (outVid, #[{
    suffix := ""
    op := .core plan.coreOp
    inputs := #[xVid, wVid]
    outputs := #[(outVid, outTy)]
  }], outVid + 1)

/-- Validated lowering plan for dynamic `MatMul(A, B)` -> `CoreOp.matmul false false 1.0`. -/
structure DynamicMatMulPlan where
  outShape : Array Nat
  coreOp : CoreOp
  deriving BEq, Inhabited

/-- Compute output shape and `CoreOp.matmul` for dynamic `MatMul(A, B)` on 3D `[B, M, K] × [B, K, N]`,
    4D batched `[1, H, M, K] × [1, H, K, N]` (`M > 1 ∨ K > 1`), or head-stacked 4D
    `[1, H*M, 1, K] × [1, H*K, 1, N]` (`H_a = H_b = 1`, validated downstream by `LayoutSelect`
    after `CoreFuse` transpose folding). Enforces leading batch/head equality and inner-K
    equality fail-closed for all 3D and standard 4D batched shapes. -/
def planDynamicMatMulWave6 (aShape bShape : Array Nat) : Except String DynamicMatMulPlan :=
  match aShape.toList, bShape.toList with
  | [ha, ma, ka], [hb, kb, nb] =>
    if ha == 0 || ma == 0 || ka == 0 || hb == 0 || kb == 0 || nb == 0 then
      .error s!"MatMul 3D dims must all be > 0 (A={aShape.toList}, B={bShape.toList})"
    else if ha != hb then
      .error s!"3D MatMul head/batch count mismatch ({ha} != {hb})"
    else if ka != kb then
      .error s!"3D MatMul inner dimension mismatch A.K={ka} != B.K={kb}"
    else
      .ok { outShape := #[ha, ma, nb], coreOp := .matmul false false f16PosOne }
  | [1, ca, ha, wa], [1, cb, hb, wb] =>
    if ca == 0 || ha == 0 || wa == 0 || cb == 0 || hb == 0 || wb == 0 then
      .error s!"MatMul 4D dims must all be > 0 (A={aShape.toList}, B={bShape.toList})"
    else if ha > 1 || hb > 1 then
      if ca != cb then
        .error s!"4D MatMul head count mismatch ({ca} != {cb})"
      else if wa != hb then
        .error s!"4D MatMul inner dimension mismatch A.K={wa} != B.K={hb}"
      else
        .ok { outShape := #[1, ca, ha, wb], coreOp := .matmul false false f16PosOne }
    else
      .ok { outShape := #[1, ca, 1, wb], coreOp := .matmul false false f16PosOne }
  | _, _ =>
    .error s!"dynamic MatMul requires matching 3D [H,M,K] or 4D [1,C,H,W] inputs, got A={aShape.toList} B={bShape.toList}"

/-- Build the single CoreIR `CoreOp.matmul` node step for a validated `DynamicMatMulPlan`. -/
def buildDynamicMatMulWave6Steps
    (plan : DynamicMatMulPlan) (aVid bVid outVid : ValueId) :
    ValueId × Array Wave6NodeStep × ValueId :=
  let outTy : TensorType := { shape := plan.outShape, dtype := .fp16 }
  (outVid, #[{
    suffix := ""
    op := .core plan.coreOp
    inputs := #[aVid, bVid]
    outputs := #[(outVid, outTy)]
  }], outVid + 1)

-- ============================================================================
-- 4. Family 4: Normalization (`BatchNormalization`, `LayerNormalization`,
--    `RMSNormalization`, `SimplifiedLayerNormalization`,
--    `InstanceNormalization`, `GroupNormalization`)
-- ============================================================================

/-- Semantic taxonomy of Wave 6 normalization ONNX operators. -/
inductive NormOpKind where
  | batchNorm
  | layerNorm
  | rmsNorm
  | simplifiedLayerNorm
  | instanceNorm
  | groupNorm
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Parse an ONNX `op_type` into a Wave 6 normalization operator, if supported. -/
def parseNormOp? : String → Option NormOpKind
  | "BatchNormalization"           => some .batchNorm
  | "LayerNormalization"           => some .layerNorm
  | "RMSNormalization"             => some .rmsNorm
  | "SimplifiedLayerNormalization" => some .simplifiedLayerNorm
  | "InstanceNormalization"        => some .instanceNorm
  | "GroupNormalization"           => some .groupNorm
  | _                              => none

/-- Validated lowering plan for ONNX `BatchNormalization` (inference mode only). -/
structure BatchNormPlan where
  is3D : Bool
  eps : Float
  channels : Nat
  x4Shape : Array Nat
  outShape : Array Nat
  highOp : HighOp
  deriving BEq, Inhabited

/-- Parse and validate ONNX `BatchNormalization` attributes, input arity, and shape fail-closed. -/
def planBatchNormWave6 (attrs : Array OnnxAttribute) (xShape : Array Nat) (numInputs : Nat) :
    Except String BatchNormPlan :=
  if numInputs < 5 then
    .error "expected 5 inputs (X, scale, B, mean, var)"
  else if attrIntWave6 attrs "training_mode" 0 != 0 then
    .error "BatchNormalization training_mode != 0 is not supported (inference mode only)"
  else
    let shRes : Except String (Bool × Nat × Array Nat) := match xShape.toList with
      | [1, c, h, w] =>
        if c == 0 || h == 0 || w == 0 then
          .error s!"BatchNormalization input dims [1,{c},{h},{w}] must all be > 0"
        else .ok (false, c, #[1, c, h, w])
      | [n, c, l] =>
        if n != 1 then
          .error s!"3D BatchNormalization batch dimension N={n} != 1"
        else if c == 0 || l == 0 then
          .error s!"3D BatchNormalization input dims [1,{c},{l}] must all be > 0"
        else .ok (true, c, #[1, c, 1, l])
      | [1, c] =>
        if c == 0 then
          .error "2D BatchNormalization channels C must be > 0"
        else .ok (false, c, #[1, c])
      | _ =>
        .error s!"BatchNormalization requires 4D [1,C,H,W], 3D [1,C,L], or 2D [1,C] input, got {xShape.toList}"
    match shRes with
    | .error e => .error e
    | .ok (is3D, channels, x4Shape) =>
      let eps := attrFloatWave2 attrs "epsilon" 1e-5
      if eps.isNaN || eps.isInf || eps < 0.0 then
        .error s!"BatchNormalization invalid epsilon {eps}"
      else
        .ok {
          is3D := is3D, eps := eps, channels := channels,
          x4Shape := x4Shape, outShape := xShape, highOp := .batchNorm eps
        }

/-- Validated lowering plan for ONNX `LayerNormalization`. -/
structure LayerNormPlan where
  axis : Int
  redAxes : Array Nat
  redShape : Array Nat
  normAxis : Nat
  normDim : Nat
  eps : Float
  hasBias : Bool
  outShape : Array Nat
  highOp : HighOp
  deriving BEq, Inhabited

/-- Parse and validate ONNX `LayerNormalization` attributes and input shape via
    `Vane.IR.resolveLayerNormConfig` fail-closed into a `LayerNormPlan`. -/
def planLayerNormWave6
    (attrs : Array OnnxAttribute) (xShape : Array Nat) (numInputs : Nat) (hasBias : Bool) :
    Except String LayerNormPlan :=
  if numInputs < 2 then
    .error "LayerNormalization requires at least 2 inputs (X, Scale[, B])"
  else
    let axis := attrIntWave6 attrs "axis" (-1)
    match resolveLayerNormConfig xShape axis "LayerNormalization" with
    | .error e => .error e
    | .ok (redAxes, redShape, normAxis, normDim) =>
      let eps := attrFloatWave2 attrs "epsilon" 1e-5
      if eps.isNaN || eps.isInf || eps < 0.0 then
        .error s!"LayerNormalization invalid epsilon {eps}"
      else match validateFiniteFp16ScalarWave2 eps "LayerNormalization epsilon" with
        | .error e => .error e
        | .ok _ =>
          .ok {
            axis := axis, redAxes := redAxes, redShape := redShape,
            normAxis := normAxis, normDim := normDim, eps := eps, hasBias := hasBias,
            outShape := xShape, highOp := .layerNorm axis eps true hasBias
          }

/-- Validated lowering plan for ONNX `RMSNormalization` / `SimplifiedLayerNormalization`. -/
structure RmsNormPlan where
  isSimplified : Bool
  axis : Int
  axNat : Nat
  normDim : Nat
  eps : Float
  redShape : Array Nat
  scaleCanonShape : Array Nat
  hasInvStdOut : Bool
  outShape : Array Nat
  highOp : HighOp
  deriving BEq, Inhabited

/-- Parse and validate ONNX `RMSNormalization` / `SimplifiedLayerNormalization` attributes,
    axis, scale shape, epsilon, and output arity via `Vane.IR.resolveRmsNormAxis` and
    `Vane.IR.isValidRmsNormScaleShape` fail-closed into an `RmsNormPlan`. -/
def planRmsNormWave6
    (isSimplified : Bool) (attrs : Array OnnxAttribute)
    (xShape scShape : Array Nat) (nonEmptyOutputs : Array Bool) :
    Except String RmsNormPlan :=
  let opName := if isSimplified then "SimplifiedLayerNormalization" else "RMSNormalization"
  let axis := attrIntWave6 attrs "axis" (-1)
  let rank := xShape.size
  match resolveRmsNormAxis rank axis opName with
  | .error e => .error e
  | .ok axNat =>
    let axisOk : Except String Unit :=
      if rank == 4 then
        if axNat == 1 then
          if xShape[2]! != 1 || xShape[3]! != 1 then
            .error s!"4D {opName} with axis=1 normalizes over [C,H,W]={xShape.extract 1 4 |>.toList}, which is only supported when H=1 and W=1 (got H={xShape[2]!}, W={xShape[3]!}); use axis=-1 (W) or reshape/transpose so the normalized axis is last"
          else .ok ()
        else if axNat != 3 then
          .error s!"4D {opName} axis {axis} not supported (supported: C [axis=1 with H=W=1] or W [axis=3/-1])"
        else .ok ()
      else if rank == 3 then
        if axNat != 2 then
          .error s!"3D {opName} axis {axis} not supported (expected -1 or 2)"
        else .ok ()
      else if rank == 2 then
        if axNat != 1 then
          .error s!"2D {opName} axis {axis} not supported (expected -1 or 1)"
        else .ok ()
      else
        .error s!"{opName} requires 4D, 3D, or 2D input, got rank {rank}"
    match axisOk with
    | .error e => .error e
    | .ok () =>
      let normDim := xShape[axNat]!
      if !isValidRmsNormScaleShape scShape axNat normDim rank then
        .error s!"RMSNorm Scale shape {scShape.toList} incompatible with normalized axis {axNat} (normDim={normDim}, input rank {rank})"
      else
        let invRes : Except String Bool :=
          if !isSimplified then
            if nonEmptyOutputs.size > 1 && (nonEmptyOutputs.extract 1 nonEmptyOutputs.size).any id then
              .error s!"RMSNormalization expects 1 output, got {nonEmptyOutputs.size}"
            else .ok false
          else
            if nonEmptyOutputs.size > 2 && (nonEmptyOutputs.extract 2 nonEmptyOutputs.size).any id then
              .error s!"SimplifiedLayerNormalization expects at most 2 outputs (Y[, inv_std_var]), got {nonEmptyOutputs.size}"
            else .ok (nonEmptyOutputs.size >= 2 && nonEmptyOutputs[1]!)
        match invRes with
        | .error e => .error e
        | .ok hasInvStdOut =>
          let eps := attrFloatWave2 attrs "epsilon" 1e-5
          if eps.isNaN || eps.isInf || eps < 0.0 then
            .error s!"{opName} invalid epsilon {eps}"
          else match validateFiniteFp16ScalarWave2 eps s!"{opName} epsilon" with
            | .error e => .error e
            | .ok _ =>
              let scElems := scShape.foldl (· * ·) 1
              let scaleCanonShape : Array Nat :=
                if scElems == 1 then #[]
                else (Array.replicate rank 1).set! axNat normDim
              .ok {
                isSimplified := isSimplified, axis := axis, axNat := axNat, normDim := normDim,
                eps := eps, redShape := xShape.set! axNat 1, scaleCanonShape := scaleCanonShape,
                hasInvStdOut := hasInvStdOut, outShape := xShape, highOp := .rmsNorm axis eps true
              }

/-- Validate that `dims` is a valid per-channel/per-group normalization parameter shape
    (`[n]` or `[1, n, 1, 1]`). -/
def isValidChannelParamShapeWave6 (dims : Array Nat) (n : Nat) : Bool :=
  dims == #[n] || dims == #[1, n, 1, 1]

/-- Pure 6- or 7-step `CoreOpTemplate` DAG (`0 = x`, `k + 1 = step k`) for 4D spatial
    normalization over axes `[2, 3]` (`H, W`):
    `mean = reduceMean([2,3])`, `diff = x - mean`, `sq = diff * diff`, `var = reduceMean([2,3])`,
    `varEps = var + eps` (skipped when `epsBits` is `±0.0`), `invStd = rsqrt(0)(varEps)`,
    `norm = diff * invStd`. Matches `Lower.lean`'s `emitSpatialNormCoreIR` bit-for-bit. -/
def spatialNormCoreTemplates (epsBits : UInt16) : Array (CoreOpTemplate × Bool) :=
  -- Bool = true -> redTy `[1, C, 1, 1]`, false -> xTy `[1, C, H, W]`
  if (epsBits &&& 0x7fff) == 0 then #[
    ({ suffix := "mean",   op := .reduce .mean #[2, 3] true 0, inputRefs := #[0] },    true),
    ({ suffix := "diff",   op := .elemBinary .sub,             inputRefs := #[0, 1] }, false),
    ({ suffix := "sq",     op := .elemBinary .mul,             inputRefs := #[2, 2] }, false),
    ({ suffix := "var",    op := .reduce .mean #[2, 3] true 0, inputRefs := #[3] },    true),
    ({ suffix := "invstd", op := .lut (.lut (.rsqrt 0.0)),     inputRefs := #[4] },    true),
    ({ suffix := "norm",   op := .elemBinary .mul,             inputRefs := #[2, 5] }, false)
  ]
  else #[
    ({ suffix := "mean",   op := .reduce .mean #[2, 3] true 0,  inputRefs := #[0] },    true),
    ({ suffix := "diff",   op := .elemBinary .sub,              inputRefs := #[0, 1] }, false),
    ({ suffix := "sq",     op := .elemBinary .mul,              inputRefs := #[2, 2] }, false),
    ({ suffix := "var",    op := .reduce .mean #[2, 3] true 0,  inputRefs := #[3] },    true),
    ({ suffix := "vareps", op := .elemUnary (.scalarAdd epsBits), inputRefs := #[4] },  true),
    ({ suffix := "invstd", op := .lut (.lut (.rsqrt 0.0)),      inputRefs := #[5] },    true),
    ({ suffix := "norm",   op := .elemBinary .mul,              inputRefs := #[2, 6] }, false)
  ]

/-- Build the verified 6- or 7-node CoreIR spatial normalization DAG (`mean`, `diff`, `sq`,
    `var`, optional `vareps`, `invstd`, `norm`) for 4D `[1, C, H, W]` from
    `spatialNormCoreTemplates epsBits`. Used directly by both `Lower.lean` and the frozen spec. -/
def buildSpatialNormCoreWave6Steps
    (xVid : ValueId) (c h w : Nat) (epsBits : UInt16) (tagPrefix : String) (nextId0 : ValueId) :
    ValueId × Array Wave6NodeStep × ValueId :=
  let xTy : TensorType := { shape := #[1, c, h, w], dtype := .fp16 }
  let redTy : TensorType := { shape := #[1, c, 1, 1], dtype := .fp16 }
  let tmpls := spatialNormCoreTemplates epsBits
  let steps : Array Wave6NodeStep := Array.ofFn (n := tmpls.size) fun k =>
    let (st, isRed) := tmpls[k.val]
    let outVid := nextId0 + k.val
    let inVids := st.inputRefs.map fun r => if r == 0 then xVid else nextId0 + (r - 1)
    {
      suffix := joinWave6Tag tagPrefix st.suffix
      op := .core st.op
      inputs := inVids
      outputs := #[(outVid, if isRed then redTy else xTy)]
    }
  (nextId0 + tmpls.size - 1, steps, nextId0 + tmpls.size)

/-- Validated lowering plan for ONNX `InstanceNormalization` on 4D `[1, C, H, W]`. -/
structure InstanceNormPlan where
  c : Nat
  h : Nat
  w : Nat
  epsBits : UInt16
  outShape : Array Nat
  deriving BEq, Inhabited

/-- Parse and validate ONNX `InstanceNormalization` attributes and shapes fail-closed. -/
def planInstanceNormWave6
    (attrs : Array OnnxAttribute) (xShape scShape bShape : Array Nat) :
    Except String InstanceNormPlan :=
  match xShape.toList with
  | [1, c, h, w] =>
    if c == 0 || h == 0 || w == 0 then
      .error s!"InstanceNormalization input dims [1,{c},{h},{w}] must all be > 0"
    else if !isValidChannelParamShapeWave6 scShape c then
      .error s!"InstanceNormalization scale shape {scShape.toList} incompatible with C={c} (expected [{c}] or [1,{c},1,1])"
    else if !isValidChannelParamShapeWave6 bShape c then
      .error s!"InstanceNormalization B shape {bShape.toList} incompatible with C={c} (expected [{c}] or [1,{c},1,1])"
    else
      let eps := attrFloatWave2 attrs "epsilon" 1e-5
      if eps.isNaN || eps.isInf || eps < 0.0 then
        .error s!"InstanceNormalization epsilon {eps} must be finite and >= 0"
      else match validateFiniteFp16ScalarWave2 eps "InstanceNormalization epsilon" with
        | .error e => .error e
        | .ok epsBits =>
          .ok { c := c, h := h, w := w, epsBits := epsBits, outShape := #[1, c, h, w] }
  | _ =>
    .error s!"InstanceNormalization requires 4D [1,C,H,W] input, got {xShape.toList}"

/-- Validated lowering plan for ONNX `GroupNormalization` on 4D `[1, C, H, W]`. -/
structure GroupNormPlan where
  c : Nat
  h : Nat
  w : Nat
  numGroups : Nat
  cpg : Nat
  gh : Nat
  epsBits : UInt16
  isPerChannel : Bool
  degenerateToIN : Bool
  groupShape : Array Nat
  outShape : Array Nat
  deriving BEq, Inhabited

/-- Parse and validate ONNX `GroupNormalization` attributes, `num_groups` divisibility,
    `allowViewOps`, `scale`/`B` shape mode (opset 18 per-group `[G]` vs opset 21 per-channel `[C]`),
    and grouped spatial height bound fail-closed. -/
def planGroupNormWave6
    (attrs : Array OnnxAttribute) (xShape scShape bShape : Array Nat) (allowViewOps : Bool) :
    Except String GroupNormPlan :=
  match xShape.toList with
  | [1, c, h, w] =>
    if c == 0 || h == 0 || w == 0 then
      .error s!"GroupNormalization input dims [1,{c},{h},{w}] must all be > 0"
    else match attrWave2? attrs "num_groups" with
      | none => .error "GroupNormalization missing required 'num_groups' attribute"
      | some ngAttr =>
        if ngAttr.i <= 0 then
          .error s!"GroupNormalization num_groups={ngAttr.i} must be >= 1"
        else
          let g := ngAttr.i.toNat
          if c % g != 0 then
            .error s!"GroupNormalization channels C={c} must be divisible by num_groups={g}"
          else if scShape != bShape then
            .error s!"GroupNormalization mismatched scale shape {scShape.toList} != B shape {bShape.toList}"
          else
            let modeRes : Except String Bool :=
              if isValidChannelParamShapeWave6 scShape c then .ok true
              else if isValidChannelParamShapeWave6 scShape g then .ok false
              else .error s!"GroupNormalization scale/B shape {scShape.toList} incompatible with C={c} or num_groups={g} (expected [{c}], [1,{c},1,1], [{g}], or [1,{g},1,1])"
            match modeRes with
            | .error e => .error e
            | .ok isPerChannel =>
              let degen := g == c
              if !degen && !allowViewOps then
                .error s!"GroupNormalization with num_groups={g} != C={c} requires --allow-view-ops=true"
              else
                let cpg := c / g
                let gh := cpg * h
                if !degen && gh > 65535 then
                  .error s!"GroupNormalization grouped spatial height (C/G)*H={gh} exceeds maximum 65535"
                else
                  let eps := attrFloatWave2 attrs "epsilon" 1e-5
                  if eps.isNaN || eps.isInf || eps < 0.0 then
                    .error s!"GroupNormalization epsilon {eps} must be finite and >= 0"
                  else match validateFiniteFp16ScalarWave2 eps "GroupNormalization epsilon" with
                    | .error e => .error e
                    | .ok epsBits =>
                      .ok {
                        c := c, h := h, w := w, numGroups := g, cpg := cpg, gh := gh,
                        epsBits := epsBits, isPerChannel := isPerChannel, degenerateToIN := degen,
                        groupShape := #[1, g, gh, w], outShape := #[1, c, h, w]
                      }
  | _ =>
    .error s!"GroupNormalization requires 4D [1,C,H,W] input, got {xShape.toList}"

-- ============================================================================
-- 5. Family 5: Indexed Gathering (`Gather`)
-- ============================================================================

/-- Pure predicate identifying ONNX `Gather`. -/
def isVerifiedGatherOp (opType : String) : Bool :=
  opType == "Gather"

/-- Normalize an ONNX `Gather` `axis` attribute against tensor `rank >= 1` fail-closed. -/
def normalizeGatherAxisWave6 (axis0 : Int) (rank : Nat) : Except String Nat :=
  if rank == 0 then
    .error "Gather requires rank >= 1 data, got scalar"
  else
    let axInt := if axis0 < 0 then axis0 + (rank : Int) else axis0
    if axInt < 0 || axInt >= (rank : Int) then
      .error s!"Gather axis {axis0} out of range [{-(rank : Int)}, {rank - 1}] for rank {rank}"
    else
      .ok axInt.toNat

/-- Normalize a list of signed `Gather` indices against `axisDim` fail-closed (structural recursion
    for clean induction proofs). -/
def normalizeGatherIndicesList (axisDim : Nat) (axis : Nat) : List Int → Except String (List Nat)
  | [] => .ok []
  | k :: rest =>
    let kNorm := if k < 0 then k + (axisDim : Int) else k
    if kNorm < 0 || kNorm >= (axisDim : Int) then
      .error s!"Gather index {k} out of range [{-(axisDim : Int)}, {axisDim - 1}] for axis {axis} dim {axisDim}"
    else
      (normalizeGatherIndicesList axisDim axis rest).map (kNorm.toNat :: ·)

/-- Normalize an array of signed `Gather` indices against `axisDim` fail-closed. -/
def normalizeGatherIndicesWave6 (rawIdx : Array Int) (axisDim axis : Nat) :
    Except String (Array Nat) :=
  (normalizeGatherIndicesList axisDim axis rawIdx.toList).map List.toArray

/-- Compute the exact ONNX `Gather(data, indices, axis)` output shape:
    `dataShape[:axis] ++ idxShape ++ dataShape[axis+1:]`. -/
def computeGatherOutShapeWave6 (dataShape idxShape : Array Nat) (axis : Nat) : Array Nat :=
  (dataShape.extract 0 axis) ++ idxShape ++ (dataShape.extract (axis + 1) dataShape.size)

/-- Structural recursion helper coalescing consecutive indices into maximal `(start, len)` runs. -/
def coalesceRunsAux (curStart curLen : Nat) : List Nat → List (Nat × Nat)
  | [] => [(curStart, curLen)]
  | idx :: rest =>
    if idx == curStart + curLen then
      coalesceRunsAux curStart (curLen + 1) rest
    else
      (curStart, curLen) :: coalesceRunsAux idx 1 rest

/-- Coalesce a list of non-negative indices into maximal contiguous `(start, len)` runs. -/
def coalesceContiguousRunsList : List Nat → List (Nat × Nat)
  | [] => []
  | idx :: rest => coalesceRunsAux idx 1 rest

/-- Coalesce an array of non-negative indices into maximal contiguous `(start, len)` runs
    (e.g. `#[1, 2, 3, 0, 1]` -> `#[(1, 3), (0, 2)]`). -/
def coalesceContiguousRunsWave6 (indices : Array Nat) : Array (Nat × Nat) :=
  (coalesceContiguousRunsList indices.toList).toArray

/-- Check whether every slice start and concat prefix offset of `runs` along axis 3 (`W`) is
    32-element (64B) aligned for direct slice+concat lowering. -/
def isDirectWAlignedRuns : List (Nat × Nat) → Nat → Bool
  | [], _ => true
  | (start, len) :: rest, cum =>
    if start % 32 != 0 then false
    else if cum > 0 && cum % 32 != 0 then false
    else isDirectWAlignedRuns rest (cum + len)

/-- Validated lowering plan for runtime 4D `Gather(data, const indices, axis)`. -/
structure RuntimeGatherPlan where
  axis : Nat
  axisDim : Nat
  normIdx : Array Nat
  runs : Array (Nat × Nat)
  isIdentityElide : Bool
  directWAligned : Bool
  outShape : Array Nat
  deriving BEq, Inhabited

/-- Parse and validate runtime 4D `Gather` attributes, 1D indices, axis, bounds, identity
    elision, and `allowViewOps` fail-closed into a `RuntimeGatherPlan`. -/
def planRuntimeGatherWave6
    (attrs : Array OnnxAttribute) (xShape idxShape : Array Nat)
    (rawIdx : Array Int) (allowViewOps : Bool) :
    Except String RuntimeGatherPlan :=
  match xShape.toList with
  | [1, c, h, w] =>
    if c == 0 || h == 0 || w == 0 then
      .error s!"runtime Gather input dims [1,{c},{h},{w}] must all be > 0"
    else if idxShape.size != 1 then
      .error s!"runtime Gather requires 1D indices tensor, got shape {idxShape.toList}"
    else if rawIdx.isEmpty || rawIdx.size != idxShape[0]! then
      .error s!"Gather indices element count {rawIdx.size} != shape {idxShape.toList}"
    else
      let axis0 := attrIntWave6 attrs "axis" 0
      match normalizeGatherAxisWave6 axis0 4 with
      | .error e => .error e
      | .ok axis =>
        let axisDim := xShape[axis]!
        match normalizeGatherIndicesWave6 rawIdx axisDim axis with
        | .error e => .error e
        | .ok normIdx =>
          if axis == 0 then
            if normIdx.size != 1 then
              .error s!"Gather along batch axis 0 with {normIdx.size} indices produces batch N={normIdx.size} != 1"
            else
              .ok {
                axis := 0, axisDim := 1, normIdx := normIdx, runs := #[(0, 1)],
                isIdentityElide := true, directWAligned := true, outShape := xShape
              }
          else if (axis == 2 || axis == 3) && normIdx.size > 65535 then
            .error s!"Gather output dim {normIdx.size} along axis {axis} exceeds maximum 65535"
          else
            let runs := coalesceContiguousRunsWave6 normIdx
            let isId := runs.size == 1 && runs[0]!.1 == 0 && runs[0]!.2 == axisDim
            if !isId && !allowViewOps then
              .error s!"non-trivial runtime Gather along axis {axis} requires --allow-view-ops=true"
            else
              .ok {
                axis := axis, axisDim := axisDim, normIdx := normIdx, runs := runs,
                isIdentityElide := isId,
                directWAligned := isDirectWAlignedRuns runs.toList 0,
                outShape := xShape.set! axis normIdx.size
              }
  | _ =>
    .error s!"runtime Gather requires 4D [1,C,H,W] input, got {xShape.toList}"

/-- Structural recursion helper for `buildAxisGatherRunsWave6Steps`:
    processes coalesced `(start, len)` runs starting at index `ri`, preserving both production
    optimizations:
    1. Full-axis run `(0, axisDim)` passes `inVid` directly without emitting a redundant slice;
    2. Repeated identical `(start, len)` runs reuse the previously emitted slice SSA ID. -/
def buildAxisGatherRunsAux
    (inVid : ValueId) (inShape : Array Nat) (dtype : DType) (axis : Nat)
    (singleRun : Bool) (tagPrefix : String) :
    Nat → List (Nat × Nat) → Array Wave6NodeStep → List ((Nat × Nat) × ValueId) →
    Array ValueId → ValueId →
    Array Wave6NodeStep × List ((Nat × Nat) × ValueId) × Array ValueId × ValueId
  | _, [], steps, cache, catInps, nextId =>
    (steps, cache, catInps, nextId)
  | ri, (start, len) :: rest, steps, cache, catInps, nextId =>
    if start == 0 && len == inShape.getD axis 0 then
      buildAxisGatherRunsAux inVid inShape dtype axis singleRun tagPrefix
        (ri + 1) rest steps cache (catInps.push inVid) nextId
    else
      match cache.find? (fun e => e.1 == (start, len)) with
      | some (_, existingVid) =>
        buildAxisGatherRunsAux inVid inShape dtype axis singleRun tagPrefix
          (ri + 1) rest steps cache (catInps.push existingVid) nextId
      | none =>
        let sv := nextId
        let beg := (#[0, 0, 0, 0] : Array Nat).set! axis start
        let en := inShape.set! axis (start + len)
        let slTy : TensorType := { shape := inShape.set! axis len, dtype := dtype }
        let step : Wave6NodeStep := {
          suffix := if singleRun then tagPrefix else joinWave6Tag tagPrefix s!"sl{ri}"
          op := .core (.slice beg en #[1, 1, 1, 1])
          inputs := #[inVid]
          outputs := #[(sv, slTy)]
        }
        buildAxisGatherRunsAux inVid inShape dtype axis singleRun tagPrefix
          (ri + 1) rest (steps.push step) (((start, len), sv) :: cache) (catInps.push sv) (nextId + 1)

/-- Build the contiguous-run `CoreOp.slice` (+ `CoreOp.concat` when `runs.size >= 2`) steps along
    `axis ∈ {1, 2, 3}` with full-axis passthrough and repeated-slice deduplication. Used directly
    by both `Lower.lean` and the frozen spec. -/
def buildAxisGatherRunsWave6Steps
    (inVid : ValueId) (inShape : Array Nat) (dtype : DType) (axis : Nat)
    (runs : Array (Nat × Nat)) (outLen : Nat) (tagPrefix : String) (nextId0 : ValueId) :
    ValueId × Array Wave6NodeStep × ValueId :=
  let (steps, _, catInps, nextId) :=
    buildAxisGatherRunsAux inVid inShape dtype axis (runs.size == 1) tagPrefix
      0 runs.toList #[] [] (Array.mkEmpty runs.size) nextId0
  if catInps.size == 1 then
    (catInps[0]!, steps, nextId)
  else
    let outVid := nextId
    let outTy : TensorType := { shape := inShape.set! axis outLen, dtype := dtype }
    let catStep : Wave6NodeStep := {
      suffix := tagPrefix
      op := .core (.concat axis)
      inputs := catInps
      outputs := #[(outVid, outTy)]
    }
    (outVid, steps.push catStep, nextId + 1)

-- ============================================================================
-- 6. Family 6: Quantized Dequantization (`DequantizeLinear`)
-- ============================================================================

/-- Pure predicate identifying ONNX `DequantizeLinear`. -/
def isVerifiedDequantizeLinearOp (opType : String) : Bool :=
  opType == "DequantizeLinear"

/-- Validated lowering plan for ONNX `DequantizeLinear(x, x_scale[, x_zero_point])`. -/
structure DequantizeLinearPlan where
  fmt : QuantFormat
  xDataType : Nat
  cout : Nat
  isPerTensor : Bool
  outShape : Array Nat
  qDType : DType
  deriving BEq, Inhabited

/-- Parse and validate ONNX `DequantizeLinear` attributes (`block_size`, `axis`), input dtype
    (`INT8`/`UINT8`), scale shape/length, and optional zero_point dtype/shape/length fail-closed. -/
def planDequantizeLinearWave6
    (attrs : Array OnnxAttribute)
    (xDims : Array Nat) (xDataType : Nat)
    (sDims : Array Nat) (sLen : Nat)
    (zpInfo? : Option (Nat × Array Nat × Nat)) :
    Except String DequantizeLinearPlan :=
  let blockSize := attrIntWave6 attrs "block_size" 0
  if blockSize != 0 then
    .error s!"DequantizeLinear block_size={blockSize} is not supported (only block_size=0)"
  else if xDims.isEmpty then
    .error "DequantizeLinear x must have rank >= 1"
  else
    let fmtRes : Except String QuantFormat :=
      if xDataType == onnxInt8 then .ok QuantFormat.int8
      else if xDataType == onnxUint8 then .ok QuantFormat.uint8
      else .error s!"DequantizeLinear x unsupported dataType {xDataType} (expected INT8 or UINT8)"
    match fmtRes with
    | .error e => .error e
    | .ok fmt =>
      let cout := xDims[0]!
      let isScalarScale := sDims.isEmpty || sDims == #[1]
      let scaleOk : Except String Unit :=
        if isScalarScale then
          if sLen != 1 then
            .error s!"DequantizeLinear scalar x_scale length {sLen} != 1"
          else .ok ()
        else
          if sDims.size != 1 then
            .error s!"DequantizeLinear x_scale shape {sDims.toList} must be scalar []/[1] or 1D [{cout}]"
          else
            let axisAttr := attrIntWave6 attrs "axis" 1
            let axisNorm := if axisAttr < 0 then axisAttr + (xDims.size : Int) else axisAttr
            if axisNorm < 0 || axisNorm >= (xDims.size : Int) then
              .error s!"DequantizeLinear axis={axisAttr} out of range for rank {xDims.size}"
            else if axisNorm != 0 then
              .error s!"DequantizeLinear per-channel axis={axisAttr} (normalized {axisNorm}) is not supported (only axis=0 per-output-channel is supported)"
            else if sDims[0]! != cout || sLen != cout then
              .error s!"DequantizeLinear x_scale shape {sDims.toList} (len={sLen}) != expected [{cout}] along axis=0"
            else .ok ()
      match scaleOk with
      | .error e => .error e
      | .ok () =>
        let zpOk : Except String Unit := match zpInfo? with
          | none => .ok ()
          | some (zDt, zDims, zLen) =>
            if zDt != xDataType then
              .error s!"DequantizeLinear x_zero_point dataType {zDt} != x dataType {xDataType}"
            else if zDims != sDims then
              .error s!"DequantizeLinear x_zero_point shape {zDims.toList} != x_scale shape {sDims.toList}"
            else
              let zpAxOk : Except String Unit :=
                if zLen > 1 then
                  let axisAttr := attrIntWave6 attrs "axis" 1
                  let axisNorm := if axisAttr < 0 then axisAttr + (xDims.size : Int) else axisAttr
                  if axisNorm != 0 then
                    .error s!"DequantizeLinear per-channel axis={axisAttr} (normalized {axisNorm}) is not supported (only axis=0 per-output-channel is supported)"
                  else .ok ()
                else .ok ()
              match zpAxOk with
              | .error e => .error e
              | .ok () =>
                if zLen != 1 && zLen != cout then
                  .error s!"DequantizeLinear zero_point length {zLen} != 1 or Cout={cout}"
                else .ok ()
        match zpOk with
        | .error e => .error e
        | .ok () =>
          .ok {
            fmt := fmt, xDataType := xDataType, cout := cout, isPerTensor := isScalarScale,
            outShape := xDims, qDType := DType.ofQuantFormat fmt
          }

/-- Expand and canonicalize `DequantizeLinear` zero-point bytes (`1` -> per-channel replicate,
    `cout` -> verbatim, all-zero `int8` -> `none`). -/
def expandZeroPointsWave6 (fmt : QuantFormat) (zb : Array UInt8) (cout : Nat) :
    Except String (Option (Array UInt8)) :=
  if zb.size == 1 then
    let expanded := Array.replicate cout zb[0]!
    if fmt == .int8 && expanded.all (· == 0) then .ok none else .ok (some expanded)
  else if zb.size == cout then
    if fmt == .int8 && zb.all (· == 0) then .ok none else .ok (some zb)
  else
    .error s!"DequantizeLinear zero_point length {zb.size} != 1 or Cout={cout}"

/-- Emit the canonical 2-node `CoreOp` sequence for `DequantizeLinear`:
    `{lbl}_qconst : CoreOp.const (.quant qSpec)` followed by `{lbl} : CoreOp.dequantize fmt`. -/
def dequantizeLinearStepsWave6
    (plan : DequantizeLinearPlan) (qSpec : QuantWeightSpec) (baseId : ValueId) :
    Array Wave6NodeStep :=
  let qPay : ConstPayload := .quant qSpec
  let qTy : TensorType := { shape := plan.outShape, dtype := qPay.dtype }
  let dqTy : TensorType := { shape := plan.outShape, dtype := .fp16 }
  #[
    { suffix := "qconst", op := .core (.const qPay), inputs := #[], outputs := #[(baseId, qTy)] },
    { suffix := "", op := .core (.dequantize plan.fmt), inputs := #[baseId], outputs := #[(baseId + 1, dqTy)] }
  ]

-- ============================================================================
-- 7. Canonical Sorted Wave 6 Registry List (16 ONNX Ops)
-- ============================================================================

/-- Strictly sorted canonical list of all 16 Wave 6 ONNX `op_type`s dispatched through the
    proof-gated Wave 6 verified lowering registry. Strictly disjoint from Waves 1, 2, 3, 4 and
    `Vane/Frontend/legacy-onnx-ops.txt`. -/
def verifiedOnnxOpsWave6 : Array String := #[
  "AveragePool",
  "BatchNormalization",
  "Conv",
  "ConvTranspose",
  "DequantizeLinear",
  "Gather",
  "Gemm",
  "GlobalAveragePool",
  "GlobalMaxPool",
  "GroupNormalization",
  "InstanceNormalization",
  "LayerNormalization",
  "MatMul",
  "MaxPool",
  "RMSNormalization",
  "SimplifiedLayerNormalization"
]

end Vane.Frontend.VerifiedOpWave6
