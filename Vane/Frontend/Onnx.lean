module

import Vane.Binary
import Vane.Float16

public section

namespace Vane.Frontend.Onnx

open Vane.Binary
open Vane.Float16

-- ============================================================================
-- Protobuf Wire Format Constants & Low-Level Decoder / Encoder
-- ============================================================================

def wireVarint  : UInt8 := 0
def wireFixed64 : UInt8 := 1
def wireBytes   : UInt8 := 2
def wireFixed32 : UInt8 := 5

/-- Maximum nested message depth permitted during protobuf decoding. -/
def maxProtoDepth : Nat := 32

-- ONNX TensorProto.DataType enum values per onnx.proto3.
def onnxFloat16 : Nat := 10

-- ONNX TensorProto.DataLocation enum values per onnx.proto3.
def onnxDataDefault : Nat := 0

-- ONNX AttributeProto.AttributeType enum values for unsupported subgraphs.
private def onnxAttrTypeGraph  : Nat := 5
private def onnxAttrTypeGraphs : Nat := 10

private def u32ToInt32 (u : UInt32) : Int :=
  if u >= ((1 : UInt32) <<< 31) then
    (u.toNat : Int) - ((1 : Nat) <<< 32 : Int)
  else
    (u.toNat : Int)

private def u64ToInt64 (u : UInt64) : Int :=
  if u >= ((1 : UInt64) <<< 63) then
    (u.toNat : Int) - ((1 : Nat) <<< 64 : Int)
  else
    (u.toNat : Int)

/-- Mutable cursor over a protobuf wire byte buffer. -/
structure ProtoCursor where
  buf : ByteArray
  pos : Nat := 0
  deriving BEq, Inhabited

def ProtoCursor.done (c : ProtoCursor) : Bool :=
  c.pos >= c.buf.size

def ProtoCursor.remaining (c : ProtoCursor) : Nat :=
  c.buf.size - c.pos

/-- Decode a base-128 unsigned 64-bit protobuf varint (at most 10 bytes). -/
def readVarint (c : ProtoCursor) : Except String (UInt64 × ProtoCursor) := do
  let mut pos := c.pos
  let mut val : UInt64 := 0
  for i in [:10] do
    if pos >= c.buf.size then
      throw s!"protobuf truncated varint at offset {pos}"
    let b := c.buf.get! pos
    pos := pos + 1
    let shift : UInt64 := (7 * i).toUInt64
    if i == 9 && b > 0x01 then
      throw s!"protobuf varint overflow at offset {pos - 1}"
    val := val ||| ((b &&& 0x7f).toUInt64 <<< shift)
    if (b &&& 0x80) == 0 then
      return (val, { c with pos := pos })
  throw s!"protobuf varint exceeds 10 bytes at offset {pos}"

/-- Read and validate the next protobuf field tag `(fieldNum, wireType)`.
    Rejects wire types 3, 4, 6, 7 and invalid field numbers (`0` or `> 2^29 - 1`). -/
def nextTag (c : ProtoCursor) : Except String (Nat × UInt8 × ProtoCursor) := do
  let (tag, c') ← readVarint c
  let wt : UInt8 := (tag &&& 0x07).toUInt8
  let fn : Nat := (tag >>> 3).toNat
  if fn == 0 || fn > ((1 : Nat) <<< 29) - 1 then
    throw s!"protobuf invalid field number {fn}"
  if wt != wireVarint && wt != wireFixed64 && wt != wireBytes && wt != wireFixed32 then
    throw s!"protobuf unsupported wire type {wt.toNat} for field {fn}"
  pure (fn, wt, c')

def readFixed32 (c : ProtoCursor) : Except String (UInt32 × ProtoCursor) := do
  if c.remaining < 4 then
    throw s!"protobuf truncated fixed32 at offset {c.pos}"
  let v ← readU32LE c.buf c.pos
  pure (v, { c with pos := c.pos + 4 })

def readFloat32 (c : ProtoCursor) : Except String (Float × UInt32 × ProtoCursor) := do
  let (u, c') ← readFixed32 c
  pure (f32BitsToFloat u, u, c')

def readFixed64 (c : ProtoCursor) : Except String (UInt64 × ProtoCursor) := do
  if c.remaining < 8 then
    throw s!"protobuf truncated fixed64 at offset {c.pos}"
  let v ← readU64LE c.buf c.pos
  pure (v, { c with pos := c.pos + 8 })

def readFloat64 (c : ProtoCursor) : Except String (Float × ProtoCursor) := do
  let (u, c') ← readFixed64 c
  pure (Float.ofBits u, c')

def readProtoBytes (c : ProtoCursor) : Except String (ByteArray × ProtoCursor) := do
  let (n64, c1) ← readVarint c
  let n := n64.toNat
  if n > c1.remaining then
    throw s!"protobuf length-delimited field size {n} exceeds remaining {c1.remaining} bytes"
  let out := c1.buf.extract c1.pos (c1.pos + n)
  pure (out, { c1 with pos := c1.pos + n })

def readProtoString (c : ProtoCursor) : Except String (String × ProtoCursor) := do
  let (bs, c1) ← readProtoBytes c
  match String.fromUTF8? bs with
  | some s => pure (s, c1)
  | none => throw s!"protobuf string at offset {c.pos} is not valid UTF-8"

def skipField (c : ProtoCursor) (wt : UInt8) : Except String ProtoCursor :=
  if wt == wireVarint then do
    let (_, c') ← readVarint c
    pure c'
  else if wt == wireFixed64 then do
    let (_, c') ← readFixed64 c
    pure c'
  else if wt == wireBytes then do
    let (_, c') ← readProtoBytes c
    pure c'
  else if wt == wireFixed32 then do
    let (_, c') ← readFixed32 c
    pure c'
  else
    throw s!"protobuf cannot skip unsupported wire type {wt.toNat}"

def readPackedInt64 (bs : ByteArray) : Except String (Array Int) := do
  let mut cur : ProtoCursor := { buf := bs, pos := 0 }
  let mut out : Array Int := #[]
  for _ in [:bs.size] do
    if cur.done then break
    let (v, cur') ← readVarint cur
    out := out.push (u64ToInt64 v)
    cur := cur'
  pure out

def readPackedInt32 (bs : ByteArray) : Except String (Array Int) := do
  let mut cur : ProtoCursor := { buf := bs, pos := 0 }
  let mut out : Array Int := #[]
  for _ in [:bs.size] do
    if cur.done then break
    let (v, cur') ← readVarint cur
    out := out.push (u32ToInt32 (v &&& 0xffffffff).toUInt32)
    cur := cur'
  pure out

def readPackedFloat32 (bs : ByteArray) : Except String (Array Float × Array UInt32) := do
  if bs.size % 4 != 0 then
    throw s!"protobuf packed float32 length {bs.size} is not a multiple of 4"
  let n := bs.size / 4
  let mut out : Array Float := Array.mkEmpty n
  let mut bits : Array UInt32 := Array.mkEmpty n
  for i in [:n] do
    let u ← readU32LE bs (4 * i)
    out := out.push (f32BitsToFloat u)
    bits := bits.push u
  pure (out, bits)

def readPackedFloat64 (bs : ByteArray) : Except String (Array Float) := do
  if bs.size % 8 != 0 then
    throw s!"protobuf packed float64 length {bs.size} is not a multiple of 8"
  let n := bs.size / 8
  let mut out : Array Float := Array.mkEmpty n
  for i in [:n] do
    let u ← readU64LE bs (8 * i)
    out := out.push (Float.ofBits u)
  pure out

-- ============================================================================
-- ONNX AST Data Structures
-- ============================================================================

structure OnnxDim where
  hasValue : Bool := false
  value : Int := 0
  param : String := ""
  deriving Repr, BEq, Inhabited

structure OnnxValueInfo where
  name : String := ""
  elemType : Nat := 0
  hasShape : Bool := false
  dims : Array OnnxDim := #[]
  deriving Repr, BEq, Inhabited

structure OnnxTensor where
  name : String := ""
  dims : Array Int := #[]
  dataType : Nat := 0
  floatData : Array Float := #[]
  floatDataBits : Array UInt32 := #[]
  int32Data : Array Int := #[]
  int64Data : Array Int := #[]
  doubleData : Array Float := #[]
  rawData : ByteArray := ByteArray.empty
  dataLocation : Nat := onnxDataDefault
  deriving BEq, Inhabited

structure OnnxAttribute where
  name : String := ""
  attrType : Nat := 0
  f : Float := 0.0
  fBits : UInt32 := 0
  i : Int := 0
  s : ByteArray := ByteArray.empty
  t : Option OnnxTensor := none
  floats : Array Float := #[]
  floatsBits : Array UInt32 := #[]
  ints : Array Int := #[]
  strings : Array ByteArray := #[]
  deriving BEq, Inhabited

structure OnnxNode where
  inputs : Array String := #[]
  outputs : Array String := #[]
  name : String := ""
  opType : String := ""
  domain : String := ""
  attributes : Array OnnxAttribute := #[]
  deriving BEq, Inhabited

structure OnnxOpsetImport where
  domain : String := ""
  version : Int := 0
  deriving Repr, BEq, Inhabited

structure OnnxGraph where
  name : String := ""
  nodes : Array OnnxNode := #[]
  initializers : Array OnnxTensor := #[]
  inputs : Array OnnxValueInfo := #[]
  outputs : Array OnnxValueInfo := #[]
  deriving BEq, Inhabited

structure OnnxModel where
  irVersion : Int := 0
  producerName : String := ""
  opsetImports : Array OnnxOpsetImport := #[]
  graph : OnnxGraph := {}
  hasGraph : Bool := false
  deriving BEq, Inhabited

-- ============================================================================
-- Fuel-Bounded ONNX Proto3 Message Decoders (Zero `partial def`, Depth Cap 32)
-- ============================================================================

private def checkDepth (remDepth : Nat) : Except String Nat :=
  match remDepth with
  | 0 => throw s!"protobuf recursion depth limit {maxProtoDepth} exceeded"
  | d + 1 => pure d

private def decodeDimensionProto (buf : ByteArray) : Except String OnnxDim := do
  let mut cur : ProtoCursor := { buf := buf, pos := 0 }
  let mut d : OnnxDim := {}
  for _ in [:buf.size] do
    if cur.done then break
    let (fn, wt, cur1) ← nextTag cur
    match fn with
    | 1 => -- dim_value (int64)
      if wt != wireVarint then throw s!"Dimension.dim_value: unexpected wire type {wt.toNat}"
      let (v, cur2) ← readVarint cur1
      d := { d with hasValue := true, value := u64ToInt64 v }
      cur := cur2
    | 2 => -- dim_param (string)
      if wt != wireBytes then throw s!"Dimension.dim_param: unexpected wire type {wt.toNat}"
      let (s, cur2) ← readProtoString cur1
      d := { d with param := s }
      cur := cur2
    | _ =>
      cur ← skipField cur1 wt
  pure d

private def decodeTensorShapeProto (buf : ByteArray) (remDepth : Nat) : Except String (Array OnnxDim) := do
  let mut cur : ProtoCursor := { buf := buf, pos := 0 }
  let mut dims : Array OnnxDim := #[]
  for _ in [:buf.size] do
    if cur.done then break
    let (fn, wt, cur1) ← nextTag cur
    match fn with
    | 1 => -- dim (repeated Dimension)
      if wt != wireBytes then throw s!"TensorShapeProto.dim: unexpected wire type {wt.toNat}"
      let (sub, cur2) ← readProtoBytes cur1
      let _ ← checkDepth remDepth
      let dim ← decodeDimensionProto sub
      dims := dims.push dim
      cur := cur2
    | _ =>
      cur ← skipField cur1 wt
  pure dims

private def decodeTypeTensorProto (buf : ByteArray) (remDepth : Nat) (vi : OnnxValueInfo) : Except String OnnxValueInfo := do
  let mut cur : ProtoCursor := { buf := buf, pos := 0 }
  let mut out := vi
  for _ in [:buf.size] do
    if cur.done then break
    let (fn, wt, cur1) ← nextTag cur
    match fn with
    | 1 => -- elem_type
      if wt != wireVarint then throw s!"TypeProto.Tensor.elem_type: unexpected wire type {wt.toNat}"
      let (v, cur2) ← readVarint cur1
      out := { out with elemType := v.toNat }
      cur := cur2
    | 2 => -- shape (TensorShapeProto)
      if wt != wireBytes then throw s!"TypeProto.Tensor.shape: unexpected wire type {wt.toNat}"
      let (sub, cur2) ← readProtoBytes cur1
      let dNext ← checkDepth remDepth
      let dims ← decodeTensorShapeProto sub dNext
      out := { out with hasShape := true, dims := dims }
      cur := cur2
    | _ =>
      cur ← skipField cur1 wt
  pure out

private def decodeTypeProto (buf : ByteArray) (remDepth : Nat) (vi : OnnxValueInfo) : Except String OnnxValueInfo := do
  let mut cur : ProtoCursor := { buf := buf, pos := 0 }
  let mut out := vi
  for _ in [:buf.size] do
    if cur.done then break
    let (fn, wt, cur1) ← nextTag cur
    match fn with
    | 1 => -- tensor_type (TypeProto.Tensor)
      if wt != wireBytes then throw s!"TypeProto.tensor_type: unexpected wire type {wt.toNat}"
      let (sub, cur2) ← readProtoBytes cur1
      let dNext ← checkDepth remDepth
      out ← decodeTypeTensorProto sub dNext out
      cur := cur2
    | 4 => throw "TypeProto.sequence_type is not supported"
    | 5 => throw "TypeProto.map_type is not supported"
    | 8 => throw "TypeProto.sparse_tensor_type is not supported"
    | 9 => throw "TypeProto.optional_type is not supported"
    | _ =>
      cur ← skipField cur1 wt
  pure out

private def decodeValueInfoProto (buf : ByteArray) (remDepth : Nat) : Except String OnnxValueInfo := do
  let mut cur : ProtoCursor := { buf := buf, pos := 0 }
  let mut vi : OnnxValueInfo := {}
  for _ in [:buf.size] do
    if cur.done then break
    let (fn, wt, cur1) ← nextTag cur
    match fn with
    | 1 => -- name
      if wt != wireBytes then throw s!"ValueInfoProto.name: unexpected wire type {wt.toNat}"
      let (s, cur2) ← readProtoString cur1
      vi := { vi with name := s }
      cur := cur2
    | 2 => -- type (TypeProto)
      if wt != wireBytes then throw s!"ValueInfoProto.type: unexpected wire type {wt.toNat}"
      let (sub, cur2) ← readProtoBytes cur1
      let dNext ← checkDepth remDepth
      vi ← decodeTypeProto sub dNext vi
      cur := cur2
    | _ =>
      cur ← skipField cur1 wt
  pure vi

private def decodeTensorProto (buf : ByteArray) : Except String OnnxTensor := do
  let mut cur : ProtoCursor := { buf := buf, pos := 0 }
  let mut t : OnnxTensor := {}
  for _ in [:buf.size] do
    if cur.done then break
    let (fn, wt, cur1) ← nextTag cur
    match fn with
    | 1 => -- dims (repeated int64, packed or unpacked)
      if wt == wireVarint then
        let (v, cur2) ← readVarint cur1
        t := { t with dims := t.dims.push (u64ToInt64 v) }
        cur := cur2
      else if wt == wireBytes then
        let (sub, cur2) ← readProtoBytes cur1
        let vs ← readPackedInt64 sub
        t := { t with dims := t.dims ++ vs }
        cur := cur2
      else
        throw s!"TensorProto.dims: unexpected wire type {wt.toNat}"
    | 2 => -- data_type
      if wt != wireVarint then throw s!"TensorProto.data_type: unexpected wire type {wt.toNat}"
      let (v, cur2) ← readVarint cur1
      t := { t with dataType := v.toNat }
      cur := cur2
    | 3 => -- segment (TensorProto.Segment): fail closed instead of silently ignoring
      throw "TensorProto.segment: segmented tensors are unsupported"
    | 4 => -- float_data (packed or unpacked)
      if wt == wireFixed32 then
        let (f, u, cur2) ← readFloat32 cur1
        t := { t with floatData := t.floatData.push f, floatDataBits := t.floatDataBits.push u }
        cur := cur2
      else if wt == wireBytes then
        let (sub, cur2) ← readProtoBytes cur1
        let (fs, us) ← readPackedFloat32 sub
        t := { t with floatData := t.floatData ++ fs, floatDataBits := t.floatDataBits ++ us }
        cur := cur2
      else
        throw s!"TensorProto.float_data: unexpected wire type {wt.toNat}"
    | 5 => -- int32_data (packed or unpacked)
      if wt == wireVarint then
        let (v, cur2) ← readVarint cur1
        t := { t with int32Data := t.int32Data.push (u32ToInt32 (v &&& 0xffffffff).toUInt32) }
        cur := cur2
      else if wt == wireBytes then
        let (sub, cur2) ← readProtoBytes cur1
        let vs ← readPackedInt32 sub
        t := { t with int32Data := t.int32Data ++ vs }
        cur := cur2
      else
        throw s!"TensorProto.int32_data: unexpected wire type {wt.toNat}"
    | 6 => -- string_data (repeated bytes): fail closed
      throw "TensorProto.string_data: string tensors are unsupported"
    | 7 => -- int64_data (packed or unpacked)
      if wt == wireVarint then
        let (v, cur2) ← readVarint cur1
        t := { t with int64Data := t.int64Data.push (u64ToInt64 v) }
        cur := cur2
      else if wt == wireBytes then
        let (sub, cur2) ← readProtoBytes cur1
        let vs ← readPackedInt64 sub
        t := { t with int64Data := t.int64Data ++ vs }
        cur := cur2
      else
        throw s!"TensorProto.int64_data: unexpected wire type {wt.toNat}"
    | 8 => -- name
      if wt != wireBytes then throw s!"TensorProto.name: unexpected wire type {wt.toNat}"
      let (s, cur2) ← readProtoString cur1
      t := { t with name := s }
      cur := cur2
    | 9 => -- raw_data
      if wt != wireBytes then throw s!"TensorProto.raw_data: unexpected wire type {wt.toNat}"
      let (bs, cur2) ← readProtoBytes cur1
      t := { t with rawData := bs }
      cur := cur2
    | 10 => -- double_data (packed or unpacked)
      if wt == wireFixed64 then
        let (f, cur2) ← readFloat64 cur1
        t := { t with doubleData := t.doubleData.push f }
        cur := cur2
      else if wt == wireBytes then
        let (sub, cur2) ← readProtoBytes cur1
        let fs ← readPackedFloat64 sub
        t := { t with doubleData := t.doubleData ++ fs }
        cur := cur2
      else
        throw s!"TensorProto.double_data: unexpected wire type {wt.toNat}"
    | 11 => -- uint64_data (packed or unpacked): fail closed
      throw "TensorProto.uint64_data: uint64 tensor data is unsupported"
    | 13 => -- external_data (repeated StringStringEntryProto): reject external tensor data
      throw "TensorProto.external_data: external tensor data is unsupported"
    | 14 => -- data_location
      if wt != wireVarint then throw s!"TensorProto.data_location: unexpected wire type {wt.toNat}"
      let (v, cur2) ← readVarint cur1
      if v.toNat != onnxDataDefault then
        throw s!"TensorProto.data_location: unsupported data_location {v.toNat} (only inline DEFAULT=0 is supported)"
      t := { t with dataLocation := v.toNat }
      cur := cur2
    | _ =>
      cur ← skipField cur1 wt
  pure t

private def decodeOpsetImport (buf : ByteArray) : Except String OnnxOpsetImport := do
  let mut cur : ProtoCursor := { buf := buf, pos := 0 }
  let mut op : OnnxOpsetImport := {}
  for _ in [:buf.size] do
    if cur.done then break
    let (fn, wt, cur1) ← nextTag cur
    match fn with
    | 1 => -- domain
      if wt != wireBytes then throw s!"OperatorSetIdProto.domain: unexpected wire type {wt.toNat}"
      let (s, cur2) ← readProtoString cur1
      op := { op with domain := s }
      cur := cur2
    | 2 => -- version
      if wt != wireVarint then throw s!"OperatorSetIdProto.version: unexpected wire type {wt.toNat}"
      let (v, cur2) ← readVarint cur1
      op := { op with version := u64ToInt64 v }
      cur := cur2
    | _ =>
      cur ← skipField cur1 wt
  pure op

/-! Fuel-bounded decoders for `AttributeProto`, `NodeProto`, and `GraphProto`.
    Explicitly rejects subgraph attributes (`AttributeProto.g`, `AttributeProto.graphs`,
    `AttributeProto.type = GRAPH/GRAPHS`), sparse initializers/attributes, and repeated tensor
    attributes instead of silently discarding them. -/
private def decodeAttributeProto (buf : ByteArray) (remDepth : Nat) : Except String OnnxAttribute := do
  let d ← checkDepth remDepth
  let mut cur : ProtoCursor := { buf := buf, pos := 0 }
  let mut a : OnnxAttribute := {}
  for _ in [:buf.size] do
    if cur.done then break
    let (fn, wt, cur1) ← nextTag cur
    match fn with
    | 1 => -- name
      if wt != wireBytes then throw s!"AttributeProto.name: unexpected wire type {wt.toNat}"
      let (s, cur2) ← readProtoString cur1
      a := { a with name := s }
      cur := cur2
    | 2 => -- f (float)
      if wt != wireFixed32 then throw s!"AttributeProto.f: unexpected wire type {wt.toNat}"
      let (f, u, cur2) ← readFloat32 cur1
      a := { a with f := f, fBits := u }
      cur := cur2
    | 3 => -- i (int64)
      if wt != wireVarint then throw s!"AttributeProto.i: unexpected wire type {wt.toNat}"
      let (v, cur2) ← readVarint cur1
      a := { a with i := u64ToInt64 v }
      cur := cur2
    | 4 => -- s (bytes)
      if wt != wireBytes then throw s!"AttributeProto.s: unexpected wire type {wt.toNat}"
      let (bs, cur2) ← readProtoBytes cur1
      a := { a with s := bs }
      cur := cur2
    | 5 => -- t (TensorProto)
      if wt != wireBytes then throw s!"AttributeProto.t: unexpected wire type {wt.toNat}"
      let (sub, cur2) ← readProtoBytes cur1
      let _ ← checkDepth d
      let t ← decodeTensorProto sub
      a := { a with t := some t }
      cur := cur2
    | 6 => -- g (GraphProto): reject instead of silently dropping
      throw "AttributeProto.g: subgraph attributes are unsupported"
    | 7 => -- floats (packed or unpacked)
      if wt == wireFixed32 then
        let (f, u, cur2) ← readFloat32 cur1
        a := { a with floats := a.floats.push f, floatsBits := a.floatsBits.push u }
        cur := cur2
      else if wt == wireBytes then
        let (sub, cur2) ← readProtoBytes cur1
        let (fs, us) ← readPackedFloat32 sub
        a := { a with floats := a.floats ++ fs, floatsBits := a.floatsBits ++ us }
        cur := cur2
      else
        throw s!"AttributeProto.floats: unexpected wire type {wt.toNat}"
    | 8 => -- ints (packed or unpacked)
      if wt == wireVarint then
        let (v, cur2) ← readVarint cur1
        a := { a with ints := a.ints.push (u64ToInt64 v) }
        cur := cur2
      else if wt == wireBytes then
        let (sub, cur2) ← readProtoBytes cur1
        let vs ← readPackedInt64 sub
        a := { a with ints := a.ints ++ vs }
        cur := cur2
      else
        throw s!"AttributeProto.ints: unexpected wire type {wt.toNat}"
    | 9 => -- strings
      if wt != wireBytes then throw s!"AttributeProto.strings: unexpected wire type {wt.toNat}"
      let (bs, cur2) ← readProtoBytes cur1
      a := { a with strings := a.strings.push bs }
      cur := cur2
    | 10 => -- tensors (repeated TensorProto): reject instead of silently dropping
      throw "AttributeProto.tensors: repeated tensor attributes are unsupported"
    | 11 => -- graphs (repeated GraphProto): reject instead of silently dropping
      throw "AttributeProto.graphs: subgraph attributes are unsupported"
    | 20 => -- type
      if wt != wireVarint then throw s!"AttributeProto.type: unexpected wire type {wt.toNat}"
      let (v, cur2) ← readVarint cur1
      let aty := v.toNat
      if aty == onnxAttrTypeGraph || aty == onnxAttrTypeGraphs then
        throw s!"AttributeProto.type: subgraph attribute type {aty} is unsupported"
      a := { a with attrType := aty }
      cur := cur2
    | 22 | 23 => -- sparse_tensor / sparse_tensors
      throw "AttributeProto.sparse_tensor: sparse tensor attributes are unsupported"
    | _ =>
      cur ← skipField cur1 wt
  pure a

private def decodeNodeProto (buf : ByteArray) (remDepth : Nat) : Except String OnnxNode := do
  let d ← checkDepth remDepth
  let mut cur : ProtoCursor := { buf := buf, pos := 0 }
  let mut nd : OnnxNode := {}
  for _ in [:buf.size] do
    if cur.done then break
    let (fn, wt, cur1) ← nextTag cur
    match fn with
    | 1 => -- input
      if wt != wireBytes then throw s!"NodeProto.input: unexpected wire type {wt.toNat}"
      let (s, cur2) ← readProtoString cur1
      nd := { nd with inputs := nd.inputs.push s }
      cur := cur2
    | 2 => -- output
      if wt != wireBytes then throw s!"NodeProto.output: unexpected wire type {wt.toNat}"
      let (s, cur2) ← readProtoString cur1
      nd := { nd with outputs := nd.outputs.push s }
      cur := cur2
    | 3 => -- name
      if wt != wireBytes then throw s!"NodeProto.name: unexpected wire type {wt.toNat}"
      let (s, cur2) ← readProtoString cur1
      nd := { nd with name := s }
      cur := cur2
    | 4 => -- op_type
      if wt != wireBytes then throw s!"NodeProto.op_type: unexpected wire type {wt.toNat}"
      let (s, cur2) ← readProtoString cur1
      nd := { nd with opType := s }
      cur := cur2
    | 5 => -- attribute
      if wt != wireBytes then throw s!"NodeProto.attribute: unexpected wire type {wt.toNat}"
      let (sub, cur2) ← readProtoBytes cur1
      let attr ← decodeAttributeProto sub d
      nd := { nd with attributes := nd.attributes.push attr }
      cur := cur2
    | 7 => -- domain
      if wt != wireBytes then throw s!"NodeProto.domain: unexpected wire type {wt.toNat}"
      let (s, cur2) ← readProtoString cur1
      nd := { nd with domain := s }
      cur := cur2
    | _ =>
      cur ← skipField cur1 wt
  pure nd

private def decodeGraphProto (buf : ByteArray) (remDepth : Nat) : Except String OnnxGraph := do
  let d ← checkDepth remDepth
  let mut cur : ProtoCursor := { buf := buf, pos := 0 }
  let mut g : OnnxGraph := {}
  for _ in [:buf.size] do
    if cur.done then break
    let (fn, wt, cur1) ← nextTag cur
    match fn with
    | 1 => -- node (repeated NodeProto)
      if wt != wireBytes then throw s!"GraphProto.node: unexpected wire type {wt.toNat}"
      let (sub, cur2) ← readProtoBytes cur1
      let nd ← decodeNodeProto sub d
      g := { g with nodes := g.nodes.push nd }
      cur := cur2
    | 2 => -- name
      if wt != wireBytes then throw s!"GraphProto.name: unexpected wire type {wt.toNat}"
      let (s, cur2) ← readProtoString cur1
      g := { g with name := s }
      cur := cur2
    | 5 => -- initializer (repeated TensorProto)
      if wt != wireBytes then throw s!"GraphProto.initializer: unexpected wire type {wt.toNat}"
      let (sub, cur2) ← readProtoBytes cur1
      let _ ← checkDepth d
      let t ← decodeTensorProto sub
      g := { g with initializers := g.initializers.push t }
      cur := cur2
    | 11 => -- input (repeated ValueInfoProto)
      if wt != wireBytes then throw s!"GraphProto.input: unexpected wire type {wt.toNat}"
      let (sub, cur2) ← readProtoBytes cur1
      let dNext ← checkDepth d
      let vi ← decodeValueInfoProto sub dNext
      g := { g with inputs := g.inputs.push vi }
      cur := cur2
    | 12 => -- output (repeated ValueInfoProto)
      if wt != wireBytes then throw s!"GraphProto.output: unexpected wire type {wt.toNat}"
      let (sub, cur2) ← readProtoBytes cur1
      let dNext ← checkDepth d
      let vi ← decodeValueInfoProto sub dNext
      g := { g with outputs := g.outputs.push vi }
      cur := cur2
    | 15 => -- sparse_initializer (repeated SparseTensorProto)
      throw "GraphProto.sparse_initializer: sparse initializers are unsupported"
    | _ =>
      cur ← skipField cur1 wt
  pure g

/-- Decode a binary ONNX `ModelProto` buffer. -/
def parseOnnx (data : ByteArray) : Except String OnnxModel := do
  if data.isEmpty then
    throw "onnx buffer is empty"
  let mut cur : ProtoCursor := { buf := data, pos := 0 }
  let mut m : OnnxModel := {}
  for _ in [:data.size] do
    if cur.done then break
    let (fn, wt, cur1) ← nextTag cur
    match fn with
    | 1 => -- ir_version (int64)
      if wt != wireVarint then throw s!"ModelProto.ir_version: unexpected wire type {wt.toNat}"
      let (v, cur2) ← readVarint cur1
      m := { m with irVersion := u64ToInt64 v }
      cur := cur2
    | 2 => -- producer_name (string)
      if wt != wireBytes then throw s!"ModelProto.producer_name: unexpected wire type {wt.toNat}"
      let (s, cur2) ← readProtoString cur1
      m := { m with producerName := s }
      cur := cur2
    | 7 => -- graph (GraphProto)
      if wt != wireBytes then throw s!"ModelProto.graph: unexpected wire type {wt.toNat}"
      let (sub, cur2) ← readProtoBytes cur1
      let g ← decodeGraphProto sub maxProtoDepth
      m := { m with graph := g, hasGraph := true }
      cur := cur2
    | 8 => -- opset_import (repeated OperatorSetIdProto)
      if wt != wireBytes then throw s!"ModelProto.opset_import: unexpected wire type {wt.toNat}"
      let (sub, cur2) ← readProtoBytes cur1
      let op ← decodeOpsetImport sub
      m := { m with opsetImports := m.opsetImports.push op }
      cur := cur2
    | 20 => -- functions (repeated FunctionProto): fail closed
      throw "ModelProto.functions: model-local ONNX functions are unsupported"
    | _ =>
      cur ← skipField cur1 wt
  if !m.hasGraph then
    throw "ModelProto: missing graph field"
  pure m

end Vane.Frontend.Onnx
