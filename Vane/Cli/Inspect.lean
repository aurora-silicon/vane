module

import Vane.Sections
import Vane.Spec.Machine

namespace Vane.Cli

open Vane.Float16
open Vane.Hwx
open Vane.Sections
open Vane.Verify

private def requireInspectArg (flag : String) (rest : List String) :
    Except String (String × List String) :=
  match rest with
  | v :: tl => pure (v, tl)
  | [] => throw s!"missing value for {flag}"

private def formatBarSlots (slots : Array UInt8) : String :=
  let parts := slots.toList.map fun s => toString s.toNat
  "[" ++ String.intercalate ", " parts ++ "]"

-- ============================================================================
-- Pure-Stdlib Total JSON Parser (shared by CLI manifest commands)
-- ============================================================================

public inductive MiniJson where
  | null
  | bool  (b : Bool)
  | num   (n : Int)
  | float
  | str   (s : String)
  | arr   (xs : Array MiniJson)
  | obj   (kvs : Array (String × MiniJson))

private def jsonSkipWs (cs : Array Char) (pos : Nat) : Nat :=
  if h : pos < cs.size then
    let c := cs[pos]'h
    if c == ' ' || c == '\t' || c == '\n' || c == '\r' then
      jsonSkipWs cs (pos + 1)
    else pos
  else pos
termination_by cs.size - pos

private def jsonHexDigit (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (10 + (c.toNat - 'a'.toNat))
  else if 'A' ≤ c && c ≤ 'F' then some (10 + (c.toNat - 'A'.toNat))
  else none

private def jsonParseHex4 (cs : Array Char) (pos : Nat) : Except String Nat :=
  if h : pos + 3 < cs.size then
    match jsonHexDigit (cs[pos]'(by omega)),
          jsonHexDigit (cs[pos + 1]'(by omega)),
          jsonHexDigit (cs[pos + 2]'(by omega)),
          jsonHexDigit (cs[pos + 3]'h) with
    | some d0, some d1, some d2, some d3 =>
      .ok ((d0 <<< 12) ||| (d1 <<< 8) ||| (d2 <<< 4) ||| d3)
    | _, _, _, _ => .error s!"json: invalid \\uXXXX hex escape at char {pos}"
  else
    .error "json: truncated \\uXXXX escape"

private def jsonParseStringAux (cs : Array Char) (pos : Nat) (acc : String) :
    Except String (String × Nat) :=
  if h : pos < cs.size then
    let c := cs[pos]'h
    if c == '"' then
      .ok (acc, pos + 1)
    else if c == '\\' then
      if h2 : pos + 1 < cs.size then
        let esc := cs[pos + 1]'h2
        if esc == 'u' then do
          let u ← jsonParseHex4 cs (pos + 2)
          if 0xD800 ≤ u && u ≤ 0xDBFF then
            if hPair : pos + 7 < cs.size then
              if cs[pos + 6]'(by omega) == '\\' && cs[pos + 7]'hPair == 'u' then
                let lo ← jsonParseHex4 cs (pos + 8)
                if 0xDC00 ≤ lo && lo ≤ 0xDFFF then
                  let cp := 0x10000 + ((u - 0xD800) <<< 10) + (lo - 0xDC00)
                  jsonParseStringAux cs (pos + 12) (acc.push (Char.ofNat cp))
                else
                  .error s!"json: invalid low surrogate \\u{lo} at char {pos + 6}"
              else
                .error s!"json: unpaired high surrogate at char {pos}"
            else
              .error s!"json: truncated high surrogate pair at char {pos}"
          else if 0xDC00 ≤ u && u ≤ 0xDFFF then
            .error s!"json: unpaired low surrogate at char {pos}"
          else
            jsonParseStringAux cs (pos + 6) (acc.push (Char.ofNat u))
        else
          let ch? : Option Char :=
            match esc with
            | '"' => some '"'
            | '\\' => some '\\'
            | '/' => some '/'
            | 'b' => some (Char.ofNat 0x08)
            | 'f' => some (Char.ofNat 0x0c)
            | 'n' => some '\n'
            | 'r' => some '\r'
            | 't' => some '\t'
            | _ => none
          match ch? with
          | some ch => jsonParseStringAux cs (pos + 2) (acc.push ch)
          | none => .error s!"json: unsupported escape '\\{esc}' at char {pos}"
      else
        .error "json: unterminated string escape"
    else
      jsonParseStringAux cs (pos + 1) (acc.push c)
  else
    .error "json: unterminated string literal"
termination_by cs.size - pos

private def jsonParseDigitsAux (cs : Array Char) (pos : Nat) (acc : Nat) (saw : Bool) :
    Except String (Nat × Nat) :=
  if h : pos < cs.size then
    let c := cs[pos]'h
    if '0' ≤ c && c ≤ '9' then
      jsonParseDigitsAux cs (pos + 1) (acc * 10 + (c.toNat - '0'.toNat)) true
    else if saw then
      .ok (acc, pos)
    else
      .error s!"json: expected digit at char {pos}"
  else if saw then
    .ok (acc, pos)
  else
    .error s!"json: unexpected EOF in number"
termination_by cs.size - pos

private def jsonParseFloatTail (cs : Array Char) (pos : Nat) : Except String (Bool × Nat) := do
  let (hasFrac, p1) ←
    if h : pos < cs.size then
      if cs[pos]'h == '.' then do
        let (_, pF) ← jsonParseDigitsAux cs (pos + 1) 0 false
        .ok (true, pF)
      else
        .ok (false, pos)
    else
      .ok (false, pos)
  if h2 : p1 < cs.size then
    let ch := cs[p1]'h2
    if ch == 'e' || ch == 'E' then do
      let pSign :=
        if h3 : p1 + 1 < cs.size then
          let s := cs[p1 + 1]'h3
          if s == '+' || s == '-' then p1 + 2 else p1 + 1
        else
          p1 + 1
      let (_, pE) ← jsonParseDigitsAux cs pSign 0 false
      .ok (true, pE)
    else
      .ok (hasFrac, p1)
  else
    .ok (hasFrac, p1)

private def jsonExpectWord (cs : Array Char) (pos : Nat) (word : List Char) : Option Nat :=
  match word with
  | [] => some pos
  | ch :: rest =>
    if h : pos < cs.size then
      if cs[pos]'h == ch then jsonExpectWord cs (pos + 1) rest else none
    else none

private def jsonParseValAux (cs : Array Char) : Nat → Nat → Except String (MiniJson × Nat)
  | 0, _ => .error "json: parser fuel exhausted"
  | fuel + 1, rawPos => do
    let pos := jsonSkipWs cs rawPos
    if h : pos < cs.size then
      let c := cs[pos]'h
      if c == '"' then
        let (s, next) ← jsonParseStringAux cs (pos + 1) ""
        .ok (.str s, next)
      else if c == '[' then
        jsonParseArrAux cs fuel (pos + 1) #[]
      else if c == '{' then
        jsonParseObjAux cs fuel (pos + 1) #[]
      else if c == 't' then
        match jsonExpectWord cs pos ['t', 'r', 'u', 'e'] with
        | some next => .ok (.bool true, next)
        | none => .error s!"json: invalid token at char {pos}"
      else if c == 'f' then
        match jsonExpectWord cs pos ['f', 'a', 'l', 's', 'e'] with
        | some next => .ok (.bool false, next)
        | none => .error s!"json: invalid token at char {pos}"
      else if c == 'n' then
        match jsonExpectWord cs pos ['n', 'u', 'l', 'l'] with
        | some next => .ok (.null, next)
        | none => .error s!"json: invalid token at char {pos}"
      else if c == '-' || ('0' ≤ c && c ≤ '9') then
        let (neg, p0) := if c == '-' then (true, pos + 1) else (false, pos)
        let (mag, p1) ← jsonParseDigitsAux cs p0 0 false
        let (isFloat, p2) ← jsonParseFloatTail cs p1
        if isFloat then
          .ok (.float, p2)
        else
          let v : Int := if neg then -(mag : Int) else (mag : Int)
          .ok (.num v, p2)
      else
        .error s!"json: unexpected character '{c}' at char {pos}"
    else
      .error "json: unexpected EOF"
where
  jsonParseArrAux (cs : Array Char) : Nat → Nat → Array MiniJson → Except String (MiniJson × Nat)
    | 0, _, _ => .error "json: array parser fuel exhausted"
    | fuel + 1, rawPos, acc => do
      let pos := jsonSkipWs cs rawPos
      if h : pos < cs.size then
        if cs[pos]'h == ']' && acc.isEmpty then
          .ok (.arr acc, pos + 1)
        else
          let (v, p1) ← jsonParseValAux cs fuel pos
          let p2 := jsonSkipWs cs p1
          if h2 : p2 < cs.size then
            let ch := cs[p2]'h2
            if ch == ',' then
              jsonParseArrAux cs fuel (p2 + 1) (acc.push v)
            else if ch == ']' then
              .ok (.arr (acc.push v), p2 + 1)
            else
              .error s!"json: expected ',' or ']' in array at char {p2}"
          else
            .error "json: unterminated array"
      else
        .error "json: unterminated array"

  jsonParseObjAux (cs : Array Char) : Nat → Nat → Array (String × MiniJson) → Except String (MiniJson × Nat)
    | 0, _, _ => .error "json: object parser fuel exhausted"
    | fuel + 1, rawPos, acc => do
      let pos := jsonSkipWs cs rawPos
      if h : pos < cs.size then
        if cs[pos]'h == '}' && acc.isEmpty then
          .ok (.obj acc, pos + 1)
        else if cs[pos]'h == '"' then
          let (k, p1) ← jsonParseStringAux cs (pos + 1) ""
          let p2 := jsonSkipWs cs p1
          if h2 : p2 < cs.size then
            if cs[p2]'h2 != ':' then
              .error s!"json: expected ':' after key '{k}' at char {p2}"
            else
              let (v, p3) ← jsonParseValAux cs fuel (p2 + 1)
              let p4 := jsonSkipWs cs p3
              if h4 : p4 < cs.size then
                let ch := cs[p4]'h4
                if ch == ',' then
                  jsonParseObjAux cs fuel (p4 + 1) (acc.push (k, v))
                else if ch == '}' then
                  .ok (.obj (acc.push (k, v)), p4 + 1)
                else
                  .error s!"json: expected ',' or '}}' in object at char {p4}"
              else
                .error "json: unterminated object"
          else
            .error "json: unexpected EOF after object key"
        else
          .error s!"json: expected string key in object at char {pos}"
      else
        .error "json: unterminated object"

public def parseMiniJson (src : String) : Except String MiniJson := do
  let cs := src.toList.toArray
  let (v, next) ← jsonParseValAux cs (cs.size + 16) 0
  let tail := jsonSkipWs cs next
  if tail != cs.size then
    .error s!"json: trailing characters at char {tail}"
  else
    .ok v

public def jsonObjField? (kvs : Array (String × MiniJson)) (key : String) : Option MiniJson :=
  (kvs.find? fun p => p.1 == key).map Prod.snd

public def jsonReqNat (kvs : Array (String × MiniJson)) (key : String) : Except String Nat :=
  match jsonObjField? kvs key with
  | some (.num n) => if n ≥ 0 then .ok n.toNat else .error s!"manifest: '{key}' must be non-negative"
  | some _ => .error s!"manifest: '{key}' must be an integer"
  | none => .error s!"manifest: missing required integer field '{key}'"

public def jsonOptNat (kvs : Array (String × MiniJson)) (key : String) (dflt : Nat) : Except String Nat :=
  match jsonObjField? kvs key with
  | none | some .null => .ok dflt
  | some (.num n) => if n ≥ 0 then .ok n.toNat else .error s!"manifest: '{key}' must be non-negative"
  | some _ => .error s!"manifest: '{key}' must be an integer"

public def jsonReqStr (kvs : Array (String × MiniJson)) (key : String) : Except String String :=
  match jsonObjField? kvs key with
  | some (.str s) => if s.isEmpty then .error s!"manifest: '{key}' must be non-empty" else .ok s
  | some _ => .error s!"manifest: '{key}' must be a string"
  | none => .error s!"manifest: missing required string field '{key}'"

public def jsonOptStr (kvs : Array (String × MiniJson)) (key : String) : Except String (Option String) :=
  match jsonObjField? kvs key with
  | none | some .null => .ok none
  | some (.str s) => if s.isEmpty then .ok none else .ok (some s)
  | some _ => .error s!"manifest: '{key}' must be a string or null"

public def jsonReqArr (kvs : Array (String × MiniJson)) (key : String) : Except String (Array MiniJson) :=
  match jsonObjField? kvs key with
  | some (.arr xs) => .ok xs
  | some _ => .error s!"manifest: '{key}' must be an array"
  | none => .error s!"manifest: missing required array field '{key}'"

public def jsonOptArr (kvs : Array (String × MiniJson)) (key : String) : Except String (Array MiniJson) :=
  match jsonObjField? kvs key with
  | none | some .null => .ok #[]
  | some (.arr xs) => .ok xs
  | some _ => .error s!"manifest: '{key}' must be an array"

-- ============================================================================
-- Pure FP16 Strided Surface Unpacking & Numerical Comparison (`compare-surface`)
-- ============================================================================

/-- Strided FP16 output surface layout extracted from a Vane stage manifest. -/
public structure SurfaceLayout where
  name        : String := ""
  n           : Nat
  c           : Nat
  h           : Nat
  w           : Nat
  batchStride : Nat
  planeStride : Nat
  rowStride   : Nat
  byteOffset  : Nat := 0
  deriving Repr, BEq

/-- Elementwise FP16 comparison metrics between two unpacked output surfaces. -/
public structure SurfaceCompareResult where
  maxAbsErr           : Float
  maxRelErr           : Float
  rmse                : Float
  exactFp16Count      : Nat
  totalElements       : Nat
  maxUlpErr           : Nat
  nonfiniteMismatches : Nat
  passed              : Bool
  deriving Repr

private def f16IsNaNCmp (h : UInt16) : Bool :=
  (h &&& 0x7c00) == 0x7c00 && (h &&& 0x03ff) != 0

private def f16IsInfCmp (h : UInt16) : Bool :=
  (h &&& 0x7fff) == 0x7c00

private def f16OrderedIntCmp (h : UInt16) : Int :=
  let mag : Int := (h &&& 0x7fff).toNat
  if (h &&& 0x8000) != 0 then -mag else mag

private def f16UlpDistanceCmp (a b : UInt16) : Nat :=
  (f16OrderedIntCmp a - f16OrderedIntCmp b).natAbs

private def jsonNatArray (xs : Array MiniJson) (fieldName : String) : Except String (Array Nat) := do
  let mut out : Array Nat := Array.mkEmpty xs.size
  for item in xs do
    match item with
    | .num v =>
      if v < 0 then
        throw s!"manifest: '{fieldName}' entries must be non-negative"
      out := out.push v.toNat
    | _ => throw s!"manifest: '{fieldName}' entries must be integers"
  return out

private def parseOutputSlotLayout (j : MiniJson) : Except String SurfaceLayout := do
  let .obj kvs := j
    | throw "manifest: output entry must be a JSON object"
  let name := (← jsonOptStr kvs "name").getD ""
  let n ← jsonReqNat kvs "n"
  let c ← jsonReqNat kvs "channels"
  let h ← jsonReqNat kvs "height"
  let w ← jsonReqNat kvs "width"
  let bs ← jsonOptNat kvs "batch_stride" 0
  let ps ← jsonOptNat kvs "plane_stride" 0
  let rs ← jsonOptNat kvs "row_stride" 0
  let off ← jsonOptNat kvs "offset" 0
  return {
    name := name
    n := n
    c := c
    h := h
    w := w
    batchStride := bs
    planeStride := ps
    rowStride := rs
    byteOffset := off
  }

private def parseSurfaceOutputLayout (kvs : Array (String × MiniJson)) : Except String SurfaceLayout := do
  let name := (← jsonOptStr kvs "short_name").getD ""
  let shapeRaw ← jsonReqArr kvs "shape"
  let stridesRaw ← jsonReqArr kvs "strides"
  let shape ← jsonNatArray shapeRaw "shape"
  let strides ← jsonNatArray stridesRaw "strides"
  if shape.size != 4 || strides.size != 3 then
    throw s!"invalid output surface shape (len {shape.size}) or strides (len {strides.size})"
  let off ← jsonOptNat kvs "offset" 0
  return {
    name := name
    n := shape[0]!
    c := shape[1]!
    h := shape[2]!
    w := shape[3]!
    batchStride := strides[0]!
    planeStride := strides[1]!
    rowStride := strides[2]!
    byteOffset := off
  }

/-- Parse output surface layouts from a Vane stage manifest JSON string.
    Prefers the logical `"outputs"` array when present and non-empty (covering
    multi-output packed surfaces cleanly); otherwise falls back to the `"output"`
    entry in `"surfaces"`. -/
public def parseManifestOutputs (manifestSrc : String) : Except String (Array SurfaceLayout) := do
  let root ← parseMiniJson manifestSrc
  let .obj kvs := root
    | throw "manifest root must be a JSON object"
  let outputsArr ← jsonOptArr kvs "outputs"
  if !outputsArr.isEmpty then
    return ← outputsArr.mapM parseOutputSlotLayout
  let surfacesArr ← jsonOptArr kvs "surfaces"
  let mut outSurfs : Array SurfaceLayout := #[]
  for item in surfacesArr do
    match item with
    | .obj skvs =>
      match jsonObjField? skvs "direction" with
      | some (.str "output") =>
        let lay ← parseSurfaceOutputLayout skvs
        outSurfs := outSurfs.push lay
      | _ => pure ()
    | _ => throw "manifest: surface entry must be a JSON object"
  if outSurfs.isEmpty then
    throw "manifest contains no output surface"
  return outSurfs

private def resolveSurfaceStrides (n c h w batchStride planeStride rowStride : Nat) :
    Except String (Nat × Nat × Nat × Nat) := do
  if n == 0 || c == 0 || h == 0 || w == 0 then
    throw s!"invalid tensor dimensions ({n}, {c}, {h}, {w}): all must be > 0"
  let minRow := w * 2
  let rs := if rowStride == 0 then minRow else rowStride
  if rs < minRow then
    throw s!"row_stride {rs} < width*2 ({minRow})"
  let minPlane := h * rs
  let ps := if planeStride == 0 then minPlane else planeStride
  if ps < minPlane then
    throw s!"plane_stride {ps} < height*row_stride ({minPlane})"
  let minBatch := c * ps
  let bs := if batchStride == 0 then minBatch else batchStride
  if bs < minBatch then
    throw s!"batch_stride {bs} < channels*plane_stride ({minBatch})"
  return (bs, ps, rs, n * bs)

/-- Unpack active little-endian IEEE-754 binary16 elements from a strided byte surface,
    ignoring any row/plane/batch padding bytes outside the active tensor coordinates. -/
public def unpackSurfaceFP16 (data : ByteArray) (layout : SurfaceLayout) :
    Except String (Array UInt16) := do
  let (bs, ps, rs, span) ←
    resolveSurfaceStrides layout.n layout.c layout.h layout.w
      layout.batchStride layout.planeStride layout.rowStride
  let reqEnd := layout.byteOffset + span
  if data.size < reqEnd then
    throw s!"buffer size {data.size} < required end {reqEnd} (offset={layout.byteOffset}, span={span})"
  let total := layout.n * layout.c * layout.h * layout.w
  let mut out : Array UInt16 := Array.mkEmpty total
  for ni in [:layout.n] do
    let bOff := layout.byteOffset + ni * bs
    for ci in [:layout.c] do
      let pOff := bOff + ci * ps
      for hi in [:layout.h] do
        let rOff := pOff + hi * rs
        for wi in [:layout.w] do
          let off := rOff + 2 * wi
          let lo := (data.get! off).toUInt16
          let hiB := (data.get! (off + 1)).toUInt16
          out := out.push (lo ||| (hiB <<< 8))
  return out

private def posInfFloat : Float := Float.ofBits 0x7ff0000000000000

/-- Elementwise comparison of two IEEE-754 binary16 arrays with exact NaN/Inf/signed-zero,
    absolute/relative tolerance, RMSE, and ULP-distance semantics. -/
public def compareFP16Arrays (actual expected : Array UInt16)
    (atol rtol : Float) (maxUlp : Option Nat) : Except String SurfaceCompareResult := do
  if actual.size != expected.size then
    throw s!"element count mismatch: actual {actual.size} != expected {expected.size}"
  if atol.isNaN || rtol.isNaN || atol < 0.0 || rtol < 0.0 then
    throw "tolerances --atol and --rtol must be non-negative non-NaN numbers"
  let total := actual.size
  if total == 0 then
    return {
      maxAbsErr := 0.0
      maxRelErr := 0.0
      rmse := 0.0
      exactFp16Count := 0
      totalElements := 0
      maxUlpErr := 0
      nonfiniteMismatches := 0
      passed := true
    }
  let mut maxAbs : Float := 0.0
  let mut maxRel : Float := 0.0
  let mut sqErrSum : Float := 0.0
  let mut finiteCount : Nat := 0
  let mut exactCount : Nat := 0
  let mut maxUlpErr : Nat := 0
  let mut nonfiniteMismatches : Nat := 0
  let mut tolOK : Bool := true
  for i in [:total] do
    let ah := actual[i]!
    let eh := expected[i]!
    let aNaN := f16IsNaNCmp ah
    let eNaN := f16IsNaNCmp eh
    if aNaN || eNaN then
      if aNaN && eNaN then
        exactCount := exactCount + 1
      else
        nonfiniteMismatches := nonfiniteMismatches + 1
    else
      let aInf := f16IsInfCmp ah
      let eInf := f16IsInfCmp eh
      if aInf || eInf then
        if aInf && eInf && (ah &&& 0x8000) == (eh &&& 0x8000) then
          exactCount := exactCount + 1
        else
          nonfiniteMismatches := nonfiniteMismatches + 1
      else
        finiteCount := finiteCount + 1
        let af := f16ToFloat ah
        let ef := f16ToFloat eh
        if af == ef then
          exactCount := exactCount + 1
        let diff := Float.abs (af - ef)
        if diff > maxAbs then
          maxAbs := diff
        sqErrSum := sqErrSum + diff * diff
        let denom := Float.abs ef
        let rel : Float :=
          if diff == 0.0 then 0.0
          else if denom > 0.0 then diff / denom
          else posInfFloat
        if rel > maxRel then
          maxRel := rel
        let ulp := f16UlpDistanceCmp ah eh
        if ulp > maxUlpErr then
          maxUlpErr := ulp
        if diff > atol + rtol * denom then
          tolOK := false
  let rmse : Float :=
    if finiteCount > 0 then Float.sqrt (sqErrSum / Float.ofNat finiteCount) else 0.0
  let ulpOK : Bool :=
    match maxUlp with
    | none => true
    | some lim => maxUlpErr ≤ lim
  return {
    maxAbsErr := maxAbs
    maxRelErr := maxRel
    rmse := rmse
    exactFp16Count := exactCount
    totalElements := total
    maxUlpErr := maxUlpErr
    nonfiniteMismatches := nonfiniteMismatches
    passed := nonfiniteMismatches == 0 && tolOK && ulpOK
  }

/-- Unpack and compare raw actual and expected output surface buffers against a manifest JSON string. -/
public def compareSurfaceBytes (manifestSrc : String) (actualBytes expectedBytes : ByteArray)
    (atol rtol : Float) (maxUlp : Option Nat) : Except String SurfaceCompareResult := do
  let layouts ← parseManifestOutputs manifestSrc
  if h : layouts.size == 1 then
    let lay := layouts[0]'(by simp_all)
    let aVals ← unpackSurfaceFP16 actualBytes lay
    let eVals ← unpackSurfaceFP16 expectedBytes lay
    return ← compareFP16Arrays aVals eVals atol rtol maxUlp
  let mut actAll : Array UInt16 := #[]
  let mut expAll : Array UInt16 := #[]
  for lay in layouts do
    let aVals ← unpackSurfaceFP16 actualBytes lay
    let eVals ← unpackSurfaceFP16 expectedBytes lay
    actAll := actAll ++ aVals
    expAll := expAll ++ eVals
  compareFP16Arrays actAll expAll atol rtol maxUlp

/-- Read manifest, actual, and expected surface files from disk and compare all output elements. -/
public def compareSurfaceFiles (manifestPath actualPath expectedPath : System.FilePath)
    (atol rtol : Float) (maxUlp : Option Nat) : IO (Except String SurfaceCompareResult) := do
  let manifestSrc ← try
    IO.FS.readFile manifestPath
  catch e =>
    return .error s!"read manifest '{manifestPath}': {e}"
  let actualBytes ← try
    IO.FS.readBinFile actualPath
  catch e =>
    return .error s!"read actual '{actualPath}': {e}"
  let expectedBytes ← try
    IO.FS.readBinFile expectedPath
  catch e =>
    return .error s!"read expected '{expectedPath}': {e}"
  return compareSurfaceBytes manifestSrc actualBytes expectedBytes atol rtol maxUlp

private def pow10Float (k : Nat) : Float := Id.run do
  let mut acc : Float := 1.0
  for _ in [:k] do
    acc := acc * 10.0
  return acc

private def trimTrailingZeros (s : String) : String :=
  let cs := s.toList.reverse.dropWhile (· == '0')
  String.ofList cs.reverse

/-- Pure-Lean significant-digit formatter producing valid JSON / `%g`-style decimal
    or scientific notation (`d.ddddde±dd`) without `%f` underflow truncation of
    subnormal FP16 diffs (`2^-24 ≈ 5.96e-8`). -/
private def formatFiniteFloatSig (v : Float) (sigDigits : Nat) : String :=
  if v == 0.0 then
    "0"
  else Id.run do
    let neg := v < 0.0
    let mut x := Float.abs v
    let mut exp10 : Int := 0
    for _ in [:25] do
      if x >= 1e16 then
        x := x / 1e16
        exp10 := exp10 + 16
      else
        break
    for _ in [:20] do
      if x >= 10.0 then
        x := x / 10.0
        exp10 := exp10 + 1
      else
        break
    for _ in [:25] do
      if x < 1e-16 then
        x := x * 1e16
        exp10 := exp10 - 16
      else
        break
    for _ in [:20] do
      if x < 1.0 then
        x := x * 10.0
        exp10 := exp10 - 1
      else
        break
    let p := Nat.max 1 (Nat.min 15 sigDigits)
    let scale := pow10Float (p - 1)
    let limit := pow10Float p
    let mut scaled := Float.floor (x * scale + 0.5)
    if scaled >= limit then
      scaled := Float.floor (scaled / 10.0 + 0.5)
      exp10 := exp10 + 1
    let mut digits := toString scaled.toUInt64.toNat
    if digits.length < p then
      digits := String.ofList (List.replicate (p - digits.length) '0') ++ digits
    let body :=
      if -4 ≤ exp10 && exp10 < 6 then
        if exp10 < 0 then
          let leadZeros := (-exp10 - 1).toNat
          let trimmed := trimTrailingZeros digits
          "0." ++ String.ofList (List.replicate leadZeros '0') ++ trimmed
        else
          let intLen := exp10.toNat + 1
          if intLen ≥ digits.length then
            digits ++ String.ofList (List.replicate (intLen - digits.length) '0')
          else
            let intPart := (digits.take intLen).toString
            let fracPart := trimTrailingZeros (digits.drop intLen).toString
            if fracPart.isEmpty then intPart else intPart ++ "." ++ fracPart
      else
        let lead := (digits.take 1).toString
        let frac := trimTrailingZeros (digits.drop 1).toString
        let mant := if frac.isEmpty then lead else lead ++ "." ++ frac
        let expStr := if exp10 < 0 then s!"e-{exp10.natAbs}" else s!"e+{exp10.toNat}"
        mant ++ expStr
    return if neg then "-" ++ body else body

private def formatJsonFloat (v : Float) : String :=
  if v.isNaN then "\"NaN\""
  else if v.isInf then
    if v < 0.0 then "\"-Infinity\"" else "\"Infinity\""
  else formatFiniteFloatSig v 10

private def formatTextFloat (v : Float) : String :=
  if v.isNaN then "NaN"
  else if v.isInf then
    if v < 0.0 then "-Inf" else "+Inf"
  else formatFiniteFloatSig v 6

public def formatComparisonJson (res : SurfaceCompareResult) : String :=
  "{\n" ++
  s!"  \"exact_fp16_count\": {res.exactFp16Count},\n" ++
  s!"  \"max_abs_err\": {formatJsonFloat res.maxAbsErr},\n" ++
  s!"  \"max_rel_err\": {formatJsonFloat res.maxRelErr},\n" ++
  s!"  \"max_ulp_err\": {res.maxUlpErr},\n" ++
  s!"  \"nonfinite_mismatches\": {res.nonfiniteMismatches},\n" ++
  s!"  \"passed\": {if res.passed then "true" else "false"},\n" ++
  s!"  \"rmse\": {formatJsonFloat res.rmse},\n" ++
  s!"  \"total_elements\": {res.totalElements}\n" ++
  "}"

public def formatComparisonText (res : SurfaceCompareResult) : String :=
  s!"passed={if res.passed then "true" else "false"} " ++
  s!"max_abs={formatTextFloat res.maxAbsErr} " ++
  s!"max_rel={formatTextFloat res.maxRelErr} " ++
  s!"rmse={formatTextFloat res.rmse} " ++
  s!"max_ulp={res.maxUlpErr} " ++
  s!"exact={res.exactFp16Count}/{res.totalElements} " ++
  s!"nonfinite_mismatches={res.nonfiniteMismatches}"

public structure CompareSurfaceFlags where
  manifestPath? : Option String := none
  actualPath?   : Option String := none
  expectedPath? : Option String := none
  atol          : Float := 1e-3
  rtol          : Float := 1e-3
  maxUlp        : Option Nat := none
  asJson        : Bool := false
  deriving Repr

private def parseNonNegFloatFlag (flag val : String) : Except String Float := do
  match parseFloat? val with
  | some f =>
    if f.isNaN || f < 0.0 then
      throw s!"invalid {flag} '{val}' (expected non-negative number)"
    return f
  | none => throw s!"invalid {flag} '{val}' (expected floating-point number)"

private def parseMaxUlpFlag (val : String) : Except String (Option Nat) :=
  if val.startsWith "+" then
    match (val.drop 1).toString.toNat? with
    | some n => .ok (some n)
    | none => .error s!"invalid --max-ulp '{val}' (expected integer)"
  else
    match val.toInt? with
    | some i => if i < 0 then .ok none else .ok (some i.toNat)
    | none => .error s!"invalid --max-ulp '{val}' (expected integer)"

private def splitFlagEq (arg : String) : Option (String × String) :=
  if arg.startsWith "--" then
    match arg.splitOn "=" with
    | k :: v :: rest => some (k, String.intercalate "=" (v :: rest))
    | _ => none
  else
    none

public def parseCompareSurfaceFlags (args : List String) : Except String CompareSurfaceFlags := do
  let mut cfg : CompareSurfaceFlags := {}
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--manifest" :: tl =>
      let (v, tl') ← requireInspectArg "--manifest" tl
      cfg := { cfg with manifestPath? := some v }; rest := tl'
    | "--actual" :: tl =>
      let (v, tl') ← requireInspectArg "--actual" tl
      cfg := { cfg with actualPath? := some v }; rest := tl'
    | "--expected" :: tl =>
      let (v, tl') ← requireInspectArg "--expected" tl
      cfg := { cfg with expectedPath? := some v }; rest := tl'
    | "--atol" :: tl =>
      let (v, tl') ← requireInspectArg "--atol" tl
      let f ← parseNonNegFloatFlag "--atol" v
      cfg := { cfg with atol := f }; rest := tl'
    | "--rtol" :: tl =>
      let (v, tl') ← requireInspectArg "--rtol" tl
      let f ← parseNonNegFloatFlag "--rtol" v
      cfg := { cfg with rtol := f }; rest := tl'
    | "--max-ulp" :: tl =>
      let (v, tl') ← requireInspectArg "--max-ulp" tl
      let u ← parseMaxUlpFlag v
      cfg := { cfg with maxUlp := u }; rest := tl'
    | "--json" :: tl =>
      cfg := { cfg with asJson := true }; rest := tl
    | arg :: tl =>
      match splitFlagEq arg with
      | some ("--manifest", v) => cfg := { cfg with manifestPath? := some v }; rest := tl
      | some ("--actual", v) => cfg := { cfg with actualPath? := some v }; rest := tl
      | some ("--expected", v) => cfg := { cfg with expectedPath? := some v }; rest := tl
      | some ("--atol", v) =>
        let f ← parseNonNegFloatFlag "--atol" v
        cfg := { cfg with atol := f }; rest := tl
      | some ("--rtol", v) =>
        let f ← parseNonNegFloatFlag "--rtol" v
        cfg := { cfg with rtol := f }; rest := tl
      | some ("--max-ulp", v) =>
        let u ← parseMaxUlpFlag v
        cfg := { cfg with maxUlp := u }; rest := tl
      | some ("--json", "true") => cfg := { cfg with asJson := true }; rest := tl
      | some ("--json", "false") => cfg := { cfg with asJson := false }; rest := tl
      | _ =>
        if arg.startsWith "-" then
          throw s!"unknown argument '{arg}' for compare-surface"
        else
          throw s!"unexpected positional argument '{arg}' for compare-surface"
    | [] => break
  return cfg

/-- Compare strided FP16 actual vs. expected output surfaces described by a Vane manifest.
    Exit codes: `0` = pass, `1` = numerical mismatch, `2` = CLI/parse/I/O error. -/
public def cmdCompareSurface (args : List String) : IO UInt32 := do
  let cfg ← match parseCompareSurfaceFlags args with
    | .ok c => pure c
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 2
  let some manPath := cfg.manifestPath?
    | do IO.eprintln "error: --manifest, --actual, and --expected are all required"; return 2
  let some actPath := cfg.actualPath?
    | do IO.eprintln "error: --manifest, --actual, and --expected are all required"; return 2
  let some expPath := cfg.expectedPath?
    | do IO.eprintln "error: --manifest, --actual, and --expected are all required"; return 2
  if manPath.isEmpty || actPath.isEmpty || expPath.isEmpty then
    IO.eprintln "error: --manifest, --actual, and --expected are all required"
    return 2
  let res ← match ← compareSurfaceFiles
      (System.FilePath.mk manPath)
      (System.FilePath.mk actPath)
      (System.FilePath.mk expPath)
      cfg.atol cfg.rtol cfg.maxUlp with
    | .ok r => pure r
    | .error e =>
      IO.eprintln s!"error: {e}"
      return 2
  if cfg.asJson then
    IO.println (formatComparisonJson res)
  else
    IO.println (formatComparisonText res)
  return if res.passed then 0 else 1

public def cmdValidate (args : List String) : IO UInt32 := do
  let mut hwxPath : Option String := none
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--hwx" :: tl =>
      match requireInspectArg "--hwx" tl with
      | .ok (v, tl') => hwxPath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--check-tasks" :: tl =>
      rest := tl
    | flag :: _ =>
      IO.eprintln s!"error: unknown argument '{flag}' for validate"
      return 1
    | [] => break

  let some path := hwxPath
    | do IO.eprintln "error: --hwx <path> is required"; return 1

  let hwxBytes ← try
    IO.FS.readBinFile path
  catch e =>
    IO.eprintln s!"error: failed to read '{path}': {e}"
    return 1

  let info ← match validateHwx hwxBytes with
    | .ok i => pure i
    | .error e =>
      IO.eprintln s!"HWX validation failed: {e}"
      return 1

  let summary ← match verifyHwxTasksSummary hwxBytes info (requireKnownTask := true) with
    | .ok s => pure s
    | .error e =>
      IO.eprintln s!"task-legality validation failed: {e}"
      return 1

  let secs ← match buildSections hwxBytes with
    | .ok s => pure s
    | .error e =>
      IO.eprintln s!"LOAD section derivation failed: {e}"
      return 1
  match validateSectionsWithInfo info secs with
  | .ok () => pure ()
  | .error e =>
    IO.eprintln s!"LOAD section validation failed: {e}"
    return 1

  let surfDesc := info.surfaces.toList.map fun s =>
    s!"{s.shortName}({s.direction.name} {s.n}x{s.channels}x{s.height}x{s.width} span={s.span}B)"
  IO.println s!"status: ok"
  IO.println s!"target: {info.target.name}"
  IO.println s!"surfaces ({info.surfaces.size}): {String.intercalate ", " surfDesc}"
  IO.println s!"tasks: {info.taskStream.taskCount} (records={info.records}, text={info.textSection.size}B, relocs={info.relocCount})"
  if summary.total > 0 then
    IO.println s!"verified_tasks: {summary.total} (conv={summary.neConv}, ne_act={summary.neAct}, pe={summary.peOp}, pe_pool={summary.pePool}, pe_reduce={summary.peReduce}, ne_pool={summary.nePool}, ne_chan_reduce={summary.neChannelReduce}, ne_view={summary.neView}, ne_matmul={summary.neMatmul})"
    if summary.neConv > 0 then
      IO.println s!"verified_conv_tasks: {summary.neConv}"
  IO.println s!"bar_refs: {formatBarSlots info.taskStream.barSlots}"
  IO.println s!"kernel: {match info.kernelSection with | some k => s!"{k.size}B" | none => "none"}, scratch: {match info.scratchSection with | some sc => s!"{sc.size}B" | none => "none"}"
  IO.println s!"sections: generic={secs.generic.size}B operation={secs.operation.size}B procedure={secs.procedure.size}B text-properties={secs.textProperties.size}B"
  return 0

/-- Run a compiled program in the core machine model (`Vane.Spec.Machine`, fp16 instance).
    Takes one `--input` per input surface, in surface order.
    Input and output files use the raw strided FP16 surface format. -/
public def cmdSimHwx (args : List String) : IO UInt32 := do
  let mut hwxPath : Option String := none
  let mut inputPaths : Array String := #[]
  let mut outPath : Option String := none
  let mut rest := args
  while !rest.isEmpty do
    match rest with
    | "--hwx" :: tl =>
      match requireInspectArg "--hwx" tl with
      | .ok (v, tl') => hwxPath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--input" :: tl =>
      match requireInspectArg "--input" tl with
      | .ok (v, tl') => inputPaths := inputPaths.push v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | "--out" :: tl | "--output-out" :: tl =>
      match requireInspectArg "--out" tl with
      | .ok (v, tl') => outPath := some v; rest := tl'
      | .error e => IO.eprintln s!"error: {e}"; return 1
    | flag :: _ =>
      IO.eprintln s!"error: unknown argument '{flag}' for sim-hwx"
      return 1
    | [] => break

  let some hPath := hwxPath
    | do IO.eprintln "error: --hwx <program.hwx> is required"; return 1
  let some oPath := outPath
    | do IO.eprintln "error: --out <out.bin> is required"; return 1
  if inputPaths.isEmpty then
    IO.eprintln "error: at least one --input <in.bin> is required"
    return 1

  let hwxBytes ← try IO.FS.readBinFile hPath catch e =>
    IO.eprintln s!"error: failed to read '{hPath}': {e}"; return 1
  let mut inputs : Array ByteArray := Array.mkEmpty inputPaths.size
  for p in inputPaths do
    let bs ← try IO.FS.readBinFile p catch e =>
      IO.eprintln s!"error: failed to read input '{p}': {e}"; return 1
    inputs := inputs.push bs

  let outs ← match Vane.Spec.Machine.runBytes hwxBytes inputs with
    | .ok o => pure o
    | .error e =>
      IO.eprintln s!"error: core machine model: {e}"
      return 1
  let some out := outs[0]?
    | do IO.eprintln "error: core machine model returned no output surface"; return 1

  let path := System.FilePath.mk oPath
  try
    if let some parent := path.parent then
      if parent.toString != "" then
        IO.FS.createDirAll parent
    IO.FS.writeBinFile path out
  catch e =>
    IO.eprintln s!"error: failed to write output '{oPath}': {e}"
    return 1
  IO.println s!"sim-hwx: out={out.size}B"
  return 0

end Vane.Cli
