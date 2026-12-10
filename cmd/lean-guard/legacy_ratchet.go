package main

import (
	"fmt"
	"io"
	"io/fs"
	"os"
	"path/filepath"
	"regexp"
	"sort"
	"strings"
	"unicode"
	"unicode/utf8"
)

const (
	legacyLowerPath           = "Vane/Frontend/Lower.lean"
	legacyOnnxPath            = "Vane/Frontend/Onnx.lean"
	legacyVerifiedOpPath      = "Vane/Frontend/VerifiedOp.lean"
	legacyVerifiedOpWave2Path = "Vane/Frontend/VerifiedOpWave2.lean"
	legacyVerifiedOpWave3Path = "Vane/Frontend/VerifiedOpWave3.lean"
	legacyVerifiedOpWave4Path = "Vane/Frontend/VerifiedOpWave4.lean"
	legacyVerifiedOpWave5Path = "Vane/Frontend/VerifiedOpWave5.lean"
	legacyVerifiedOpWave6Path = "Vane/Frontend/VerifiedOpWave6.lean"
	legacyAllowlistPath       = "Vane/Frontend/legacy-onnx-ops.txt"
	legacyProofsPath          = "Vane/Proofs/VerifiedOp.lean"
	legacyProofsWave2Path     = "Vane/Proofs/VerifiedOpWave2.lean"
	legacyProofsWave3Path     = "Vane/Proofs/VerifiedOpWave3.lean"
	legacyProofsWave4Path     = "Vane/Proofs/VerifiedOpWave4.lean"
	legacyProofsWave5Path     = "Vane/Proofs/VerifiedOpWave5.lean"
	legacyProofsWave6Path     = "Vane/Proofs/VerifiedOpWave6.lean"

	canonicalNodeNameOrOut          = `private def nodeNameOrOut (nd : OnnxNode) (idx : Nat) : String := if !nd.name.isEmpty then nd.name else if !nd.outputs.isEmpty && !nd.outputs[0]!.isEmpty then nd.outputs[0]! else s!"{nd.opType.toLower}_{idx}"`
	canonicalEmitTypedCoreSteps     = `private def emitTypedCoreSteps (lbl : String) (xVid baseId : ValueId) (steps : Array TypedCoreStep) (nodes : Array (IRNode HighOp)) (tyOf : Array (ValueId × TensorType)) : Array (IRNode HighOp) × Array (ValueId × TensorType) × ValueId × ValueId := let (nodes', tyOf') := (List.range steps.size).foldl (fun (accN, accT) k => let step := steps[k]! let stepVid := baseId + k let stepInps := step.inputRefs.map fun r => if r == 0 then xVid else baseId + (r - 1) (accN.push { name := step.nodeName lbl, op := .core step.op, inputs := stepInps, outputs := #[(stepVid, step.outTy)] }, accT.push (stepVid, step.outTy)) ) (nodes, tyOf) (nodes', tyOf', baseId + steps.size, baseId + steps.size - 1)`
	canonicalEmitTypedCoreStepsCall = `let (nodes', tyOf', nextId', outVid) := emitTypedCoreSteps lbl xVid nextId steps nodes tyOf`
	canonicalEmitWave6NodeSteps     = `private def emitWave6NodeSteps (lbl : String) (steps : Array Wave6NodeStep) (nodes : Array (IRNode HighOp)) (tyOf : Array (ValueId × TensorType)) : Array (IRNode HighOp) × Array (ValueId × TensorType) := steps.foldl (fun (accN, accT) step => (accN.push { name := step.nodeName lbl, op := step.op, inputs := step.inputs, outputs := step.outputs }, step.outputs.foldl (fun t p => t.push p) accT) ) (nodes, tyOf)`
	canonicalEmitWave6NodeStepsCall = `let (nodes', tyOf') := emitWave6NodeSteps lbl steps nodes tyOf`

	canonicalGetTy                 = `let getTy := fun (tyM : Array (ValueId × TensorType)) (v : ValueId) (ctx : String) => do match tyM.find? fun p => p.1 == v with | some (_, ty) => pure ty | none => throw s!"{ctx}: internal error: missing type for SSA value %{v}"`
	canonicalMaterializeFloatConst = `let materializeFloatConst := fun (name : String) (consts' : Array (String × RawConst)) (valM : Array (String × ValueId)) (tyM : Array (ValueId × TensorType)) (nds : Array (IRNode HighOp)) (nid : ValueId) (sfCnt : Nat) (sfSeen : Array String) (ctx : String) => do match lookupAssoc valM name with | some existingVid => pure (existingVid, valM, tyM, nds, nid, sfCnt, sfSeen) | none => let some cs := lookupAssoc consts' name | throw s!"{ctx}: unknown constant '{name}'" let vals ← cs.float64s let vid := nid let ty : TensorType := { shape := cs.dims, dtype := .f32 } let nd : IRNode HighOp := { name := name op := .core (.const (.f32 vals)) inputs := #[] outputs := #[(vid, ty)] } let (sfCnt', sfSeen') := if cs.isFromSafeTensors && !sfSeen.contains name then (sfCnt + 1, sfSeen.push name) else (sfCnt, sfSeen) pure (vid, setAssoc valM name vid, tyM.push (vid, ty), nds.push nd, nid + 1, sfCnt', sfSeen')`
	canonicalLookupRuntime         = `let lookupRuntime := fun (valM : Array (String × ValueId)) (tyM : Array (ValueId × TensorType)) (name ctx : String) => do let some vid := lookupAssoc valM name | throw s!"{ctx}: unknown runtime tensor '{name}' (missing producer or constant)" let ty ← getTy tyM vid ctx pure (vid, ty)`

	canonicalOnnxWireVarint           = `def wireVarint : UInt8 := 0`
	canonicalOnnxWireFixed64          = `def wireFixed64 : UInt8 := 1`
	canonicalOnnxWireBytes            = `def wireBytes : UInt8 := 2`
	canonicalOnnxWireFixed32          = `def wireFixed32 : UInt8 := 5`
	canonicalOnnxMaxProtoDepth        = `def maxProtoDepth : Nat := 32`
	canonicalOnnxProtoCursor          = `structure ProtoCursor where buf : ByteArray pos : Nat := 0 deriving BEq, Inhabited`
	canonicalOnnxProtoCursorDone      = `def ProtoCursor.done (c : ProtoCursor) : Bool := c.pos >= c.buf.size`
	canonicalOnnxProtoCursorRemaining = `def ProtoCursor.remaining (c : ProtoCursor) : Nat := c.buf.size - c.pos`
	canonicalOnnxReadVarint           = `def readVarint (c : ProtoCursor) : Except String (UInt64 × ProtoCursor) := do let mut pos := c.pos let mut val : UInt64 := 0 for i in [:10] do if pos >= c.buf.size then throw s!"protobuf truncated varint at offset {pos}" let b := c.buf.get! pos pos := pos + 1 let shift : UInt64 := (7 * i).toUInt64 if i == 9 && b > 0x01 then throw s!"protobuf varint overflow at offset {pos - 1}" val := val ||| ((b &&& 0x7f).toUInt64 <<< shift) if (b &&& 0x80) == 0 then return (val, { c with pos := pos }) throw s!"protobuf varint exceeds 10 bytes at offset {pos}"`
	canonicalOnnxNextTag              = `def nextTag (c : ProtoCursor) : Except String (Nat × UInt8 × ProtoCursor) := do let (tag, c') ← readVarint c let wt : UInt8 := (tag &&& 0x07).toUInt8 let fn : Nat := (tag >>> 3).toNat if fn == 0 || fn > ((1 : Nat) <<< 29) - 1 then throw s!"protobuf invalid field number {fn}" if wt != wireVarint && wt != wireFixed64 && wt != wireBytes && wt != wireFixed32 then throw s!"protobuf unsupported wire type {wt.toNat} for field {fn}" pure (fn, wt, c')`
	canonicalOnnxReadProtoBytes       = `def readProtoBytes (c : ProtoCursor) : Except String (ByteArray × ProtoCursor) := do let (n64, c1) ← readVarint c let n := n64.toNat if n > c1.remaining then throw s!"protobuf length-delimited field size {n} exceeds remaining {c1.remaining} bytes" let out := c1.buf.extract c1.pos (c1.pos + n) pure (out, { c1 with pos := c1.pos + n })`
	canonicalOnnxReadProtoString      = `def readProtoString (c : ProtoCursor) : Except String (String × ProtoCursor) := do let (bs, c1) ← readProtoBytes c match String.fromUTF8? bs with | some s => pure (s, c1) | none => throw s!"protobuf string at offset {c.pos} is not valid UTF-8"`
	canonicalOnnxSkipField            = `def skipField (c : ProtoCursor) (wt : UInt8) : Except String ProtoCursor := if wt == wireVarint then do let (_, c') ← readVarint c pure c' else if wt == wireFixed64 then do let (_, c') ← readFixed64 c pure c' else if wt == wireBytes then do let (_, c') ← readProtoBytes c pure c' else if wt == wireFixed32 then do let (_, c') ← readFixed32 c pure c' else throw s!"protobuf cannot skip unsupported wire type {wt.toNat}"`
	canonicalOnnxDecodeGraphProto     = `private def decodeGraphProto (buf : ByteArray) : Nat → Except String OnnxGraph | 0 => throw s!"protobuf recursion depth limit {maxProtoDepth} exceeded" | d + 1 => do let mut cur : ProtoCursor := { buf := buf, pos := 0 } let mut g : OnnxGraph := {} for _ in [:buf.size] do if cur.done then break let (fn, wt, cur1) ← nextTag cur match fn with | 1 => if wt != wireBytes then throw s!"GraphProto.node: unexpected wire type {wt.toNat}" let (sub, cur2) ← readProtoBytes cur1 let nd ← decodeNodeProto sub d g := { g with nodes := g.nodes.push nd } cur := cur2 | 2 => if wt != wireBytes then throw s!"GraphProto.name: unexpected wire type {wt.toNat}" let (s, cur2) ← readProtoString cur1 g := { g with name := s } cur := cur2 | 5 => if wt != wireBytes then throw s!"GraphProto.initializer: unexpected wire type {wt.toNat}" let (sub, cur2) ← readProtoBytes cur1 let _ ← checkDepth d let t ← decodeTensorProto sub g := { g with initializers := g.initializers.push t } cur := cur2 | 11 => if wt != wireBytes then throw s!"GraphProto.input: unexpected wire type {wt.toNat}" let (sub, cur2) ← readProtoBytes cur1 let dNext ← checkDepth d let vi ← decodeValueInfoProto sub dNext g := { g with inputs := g.inputs.push vi } cur := cur2 | 12 => if wt != wireBytes then throw s!"GraphProto.output: unexpected wire type {wt.toNat}" let (sub, cur2) ← readProtoBytes cur1 let dNext ← checkDepth d let vi ← decodeValueInfoProto sub dNext g := { g with outputs := g.outputs.push vi } cur := cur2 | _ => cur ← skipField cur1 wt pure g`
	canonicalOnnxDecodeNodeProto      = `private def decodeNodeProto (buf : ByteArray) : Nat → Except String OnnxNode | 0 => throw s!"protobuf recursion depth limit {maxProtoDepth} exceeded" | d + 1 => do let mut cur : ProtoCursor := { buf := buf, pos := 0 } let mut nd : OnnxNode := {} for _ in [:buf.size] do if cur.done then break let (fn, wt, cur1) ← nextTag cur match fn with | 1 => if wt != wireBytes then throw s!"NodeProto.input: unexpected wire type {wt.toNat}" let (s, cur2) ← readProtoString cur1 nd := { nd with inputs := nd.inputs.push s } cur := cur2 | 2 => if wt != wireBytes then throw s!"NodeProto.output: unexpected wire type {wt.toNat}" let (s, cur2) ← readProtoString cur1 nd := { nd with outputs := nd.outputs.push s } cur := cur2 | 3 => if wt != wireBytes then throw s!"NodeProto.name: unexpected wire type {wt.toNat}" let (s, cur2) ← readProtoString cur1 nd := { nd with name := s } cur := cur2 | 4 => if wt != wireBytes then throw s!"NodeProto.op_type: unexpected wire type {wt.toNat}" let (s, cur2) ← readProtoString cur1 nd := { nd with opType := s } cur := cur2 | 5 => if wt != wireBytes then throw s!"NodeProto.attribute: unexpected wire type {wt.toNat}" let (sub, cur2) ← readProtoBytes cur1 let attr ← decodeAttributeProto sub d nd := { nd with attributes := nd.attributes.push attr } cur := cur2 | 7 => if wt != wireBytes then throw s!"NodeProto.domain: unexpected wire type {wt.toNat}" let (s, cur2) ← readProtoString cur1 nd := { nd with domain := s } cur := cur2 | _ => cur ← skipField cur1 wt pure nd`
	canonicalOnnxParseOnnx            = `def parseOnnx (data : ByteArray) : Except String OnnxModel := do if data.isEmpty then throw "onnx buffer is empty" let mut cur : ProtoCursor := { buf := data, pos := 0 } let mut m : OnnxModel := {} for _ in [:data.size] do if cur.done then break let (fn, wt, cur1) ← nextTag cur match fn with | 1 => if wt != wireVarint then throw s!"ModelProto.ir_version: unexpected wire type {wt.toNat}" let (v, cur2) ← readVarint cur1 m := { m with irVersion := u64ToInt64 v } cur := cur2 | 2 => if wt != wireBytes then throw s!"ModelProto.producer_name: unexpected wire type {wt.toNat}" let (s, cur2) ← readProtoString cur1 m := { m with producerName := s } cur := cur2 | 7 => if wt != wireBytes then throw s!"ModelProto.graph: unexpected wire type {wt.toNat}" let (sub, cur2) ← readProtoBytes cur1 let g ← decodeGraphProto sub maxProtoDepth m := { m with graph := g, hasGraph := true } cur := cur2 | 8 => if wt != wireBytes then throw s!"ModelProto.opset_import: unexpected wire type {wt.toNat}" let (sub, cur2) ← readProtoBytes cur1 let op ← decodeOpsetImport sub m := { m with opsetImports := m.opsetImports.push op } cur := cur2 | _ => cur ← skipField cur1 wt if !m.hasGraph then throw "ModelProto: missing graph field" pure m`
	canonicalOnnxLoadOnnx             = `def loadOnnx (path : System.FilePath) : IO (Except String OnnxModel) := do let data ← try IO.FS.readBinFile path catch e => return .error s!"read onnx '{path}': {e}" return parseOnnx data`
	canonicalOnnxNodeNamespace        = `namespace OnnxNode def attr? (nd : OnnxNode) (name : String) : Option OnnxAttribute := nd.attributes.find? fun a => a.name == name def attrInt (nd : OnnxNode) (name : String) (defaultVal : Int) : Int := match nd.attr? name with | some a => a.i | none => defaultVal def attrFloat (nd : OnnxNode) (name : String) (defaultVal : Float) : Float := match nd.attr? name with | some a => a.f | none => defaultVal def attrInts? (nd : OnnxNode) (name : String) : Option (Array Int) := (nd.attr? name).map fun a => a.ints def attrFloats? (nd : OnnxNode) (name : String) : Option (Array Float) := (nd.attr? name).map fun a => a.floats def attrStringChecked (nd : OnnxNode) (name : String) (defaultVal : String) : Except String String := match nd.attr? name with | some a => match String.fromUTF8? a.s with | some s => pure s | none => throw s!"attribute '{name}' contains invalid UTF-8 bytes" | none => pure defaultVal def attrTensor? (nd : OnnxNode) (name : String) : Option OnnxTensor := match nd.attr? name with | some a => a.t | none => none end OnnxNode`
)

var (
	onnxOpIdentRe                 = regexp.MustCompile(`^[A-Za-z][A-Za-z0-9_]*$`)
	strictQuotedOpRe              = regexp.MustCompile(`^"([A-Za-z][A-Za-z0-9_]*)"$`)
	plainIdentPatRe               = regexp.MustCompile(`^[A-Za-z_][A-Za-z0-9_']*$`)
	quotedStrRe                   = regexp.MustCompile(`"([^"\\]*)"`)
	opTypeCmpFwdMaskRe            = regexp.MustCompile(`\bnd\.opType\s*==\s*"([^"]*)"`)
	opTypeCmpRevMaskRe            = regexp.MustCompile(`"([^"]*)"\s*==\s*nd\.opType\b`)
	outsideOpTypeCmpFwdRe         = regexp.MustCompile(`\b(?:nd\.)?opType\s*==\s*"([^"]*)"`)
	outsideOpTypeCmpRevRe         = regexp.MustCompile(`"([^"]*)"\s*==\s*(?:nd\.)?opType\b`)
	opTypeNeqRe                   = regexp.MustCompile(`(?:\b(?:[A-Za-z_][A-Za-z0-9_']*\.)?opType\s*!=|!=\s*(?:[A-Za-z_][A-Za-z0-9_']*\.)?opType\b)`)
	preMatchOpBranchRe            = regexp.MustCompile(`^\s*(?:else\s+)?if\s+nd\.opType\s*==\s*"([A-Za-z][A-Za-z0-9_]*)"\s+then(?:\s+\(\))?\s*$`)
	verifiedDefRe                 = regexp.MustCompile(`(?m)^(?:public\s+|private\s+|protected\s+)?def\s+verifiedOnnxOps\b`)
	verifiedWave2DefRe            = regexp.MustCompile(`(?m)^(?:public\s+|private\s+|protected\s+)?def\s+verifiedOnnxOpsWave2\b`)
	verifiedWave3DefRe            = regexp.MustCompile(`(?m)^(?:public\s+|private\s+|protected\s+)?def\s+verifiedOnnxOpsWave3\b`)
	verifiedWave4DefRe            = regexp.MustCompile(`(?m)^(?:public\s+|private\s+|protected\s+)?def\s+verifiedOnnxOpsWave4\b`)
	verifiedWave5DefRe            = regexp.MustCompile(`(?m)^(?:public\s+|private\s+|protected\s+)?def\s+verifiedOnnxOpsWave5\b`)
	verifiedWave6DefRe            = regexp.MustCompile(`(?m)^(?:public\s+|private\s+|protected\s+)?def\s+verifiedOnnxOpsWave6\b`)
	decodeFnDefRe                 = regexp.MustCompile(`(?m)^(?:public\s+|private\s+|protected\s+)?def\s+decodeOnnxToHighGraph\b`)
	decodeFnHeaderFullRe          = regexp.MustCompile(`^(?:(?:public|private|protected)\s+)?def\s+decodeOnnxToHighGraph\s+\(model\s*:\s*OnnxModel\)\s+\(opts\s*:\s*LowerOptions\s*:=\s*\{\}\)\s*:(?:\s+Except\s+String\s+\(SSAGraph\s+HighOp\s*×\s*Nat\s*×\s*Nat\)\s*:=\s*do)?$`)
	decodeFnHeaderUnitRe          = regexp.MustCompile(`^(?:(?:public|private|protected)\s+)?def\s+decodeOnnxToHighGraph\s*:\s*Unit\s*:=$`)
	lowerOnnxHeaderFullRe         = regexp.MustCompile(`^(?:(?:public|private|protected)\s+)?def\s+lowerOnnx\s+\(model\s*:\s*OnnxModel\)\s+\(opts\s*:\s*LowerOptions\s*:=\s*\{\}\)\s*:\s*Except\s+String\s+LowerResult\s*:=\s*do$`)
	lowerOnnxHeaderUnitRe         = regexp.MustCompile(`^(?:(?:public|private|protected)\s+)?def\s+lowerOnnx\s*:\s*Unit\s*:=\s*\(\)$`)
	compileOnnxHeaderFullRe       = regexp.MustCompile(`^(?:(?:public|private|protected)\s+)?def\s+compileOnnx\s+\(model\s*:\s*OnnxModel\)\s+\(opts\s*:\s*LowerOptions\s*:=\s*\{\}\)\s*:\s*Except\s+String\s+CompiledOnnx\s*:=\s*do$`)
	topLevelDeclRe                = regexp.MustCompile(`^(?:@\[[^\]]+\]\s*)*(?:(?:private|protected|public|noncomputable|partial|unsafe|scoped|local|meta)\s+)*(?:(?:def|theorem|lemma|opaque|structure|inductive|abbrev|class|instance|namespace|mutual)\s+[A-Za-z_«]|end(?:\s|$))`)
	topLevelDeclNameRe            = regexp.MustCompile(`^(?:@\[[^\]]+\]\s*)*(?:(?:private|protected|public|noncomputable|partial|unsafe|scoped|local|meta)\s+)*(?:def|theorem|lemma|opaque|structure|inductive|abbrev|class|instance)\s+([A-Za-z_][A-Za-z0-9_'.]*)`)
	topLevelTheoremRe             = regexp.MustCompile(`^(?:@\[[^\]]+\]\s*)*(?:(?:public|private|protected|noncomputable|meta|local|scoped)\s+)*theorem\s+([A-Za-z_][A-Za-z0-9_']*)\b`)
	matchOpTypeStartRe            = regexp.MustCompile(`\bmatch\s+nd\.opType\s+with\b`)
	outsideMatchOpTypeRe          = regexp.MustCompile(`\bmatch\s+(?:nd\.)?opType\s+with\b`)
	rawOpenEndedMatchWithRe       = regexp.MustCompile(`\bmatch\b.*\bwith\s*$`)
	openEndedMatchWithRe          = regexp.MustCompile(`^\s*(?:let\s+[^=←\n]+(?::=|←)\s*|return\s+|pure\s+|else\s+)?(?:\(\s*)?match\b.*\bwith\s*$`)
	anyMatchWithRe                = regexp.MustCompile(`\bmatch\b.*\bwith\b`)
	ifThenMatchWithRe             = regexp.MustCompile(`\bif\b.*\bthen\b.*\bmatch\b.*\bwith\b`)
	elseWordRe                    = regexp.MustCompile(`\belse\b`)
	nestedStringPatRe             = regexp.MustCompile(`^\|\s*"`)
	allowedNestedStrMatchRe       = regexp.MustCompile(`^(?:let\s+padMode\s*:\s*PoolPad\s*←\s*match\s+autoPad\s+with|.*\bmatch\s+nd\.opType\s+with)$`)
	catchAllUnsupportedRe         = regexp.MustCompile(`^throw\s+s!"[^"]*unsupported ONNX operator[^"]*"$`)
	allowedNdOpTypeRe             = regexp.MustCompile(`\b(?:lowerVerifiedUnaryOpWithAttrs\?\s+nd\.opType\s+nd\.attributes|lowerVerifiedParamUnaryCoreOp\?\s+nd\.opType\s+nd\.attributes|lowerVerifiedCompositeUnaryCoreOp\?\s+nd\.opType\s+nd\.attributes|lowerVerifiedHighUnaryOp\?\s+nd\.opType\s+nd\.attributes|evalCompositeUnaryConstF64\?\s+nd\.opType\s+nd\.attributes|checkVerifiedPassthroughMode\s+nd\.opType|lowerVerifiedCastRuntime\?\s+nd\.opType\s+nd\.attributes|lowerVerifiedReduceOp\?\s+nd\.opType\s+nd\.attributes|lowerVerifiedSoftmaxOp\?\s+nd\.opType\s+nd\.attributes|lowerVerifiedLogSoftmaxOp\?\s+nd\.opType\s+nd\.attributes|validateArgExtremumAttrs\?\s+nd\.opType\s+nd\.attributes|lowerVerifiedArgExtremumOp\?\s+nd\.opType\s+nd\.attributes|extractVerifiedConstant\?\s+nd\.opType\s+nd\.attributes\s+nd\.outputs\s+nd\.name|(?:lowerVerifiedUnaryOp\?|lowerVerifiedBinaryOp\?|isVerifiedPassthroughOp|parsePassthroughOp\?|parseParamUnaryCoreOp\?|parseHighUnaryOp\?|parseCompareOp\?|lowerVerifiedCompareOp\?|parseLogicOp\?|lowerVerifiedLogicOp\?|isVerifiedWhereOp|lowerVerifiedWhereOp\?|isVerifiedPReluOp|lowerVerifiedPReluOp\?|isVerifiedCastOp|parseReduceOp\?|isVerifiedSoftmaxOp|isVerifiedLogSoftmaxOp|parseArgExtremumOp\?|isVerifiedConstantOp|parseViewCoreOp\?|parsePartitionOp\?|parseRepPadOp\?|parseSpatialLayoutOp\?|parseConvOp\?|parsePoolOp\?|parseLinearOp\?|parseNormOp\?|isVerifiedGatherOp|isVerifiedDequantizeLinearOp)\s+nd\.opType)\b`)
	allowedThrowFormatRe          = regexp.MustCompile(`^\s*(?:\|\s*(?:[^;]+=>\s*)?)?(?:if\s+.+\s+then\s+)?(throw\s+s!")`)
	rawOpTypeWordRe               = regexp.MustCompile(`\bopType\b`)
	onnxAstWordRe                 = regexp.MustCompile(`\b(?:OnnxNode|OnnxGraph|OnnxModel)\b`)
	onnxModelOrGraphWordRe        = regexp.MustCompile(`\b(?:OnnxGraph|OnnxModel)\b`)
	otherVaneForbiddenWordRe      = regexp.MustCompile(`\b(?:OnnxNode|OnnxGraph|OnnxModel|opType)\b`)
	onnxBinderRe                  = regexp.MustCompile(`[\(\{\[]\s*((?:[A-Za-z_][A-Za-z0-9_']*\s+)*[A-Za-z_][A-Za-z0-9_']*)\s*:\s*(?:Vane\.Frontend\.Onnx\.)?(?:OnnxNode|OnnxGraph|OnnxModel)\b[^)\}\]]*[\)\}\]]`)
	anyPosProjGe2Re               = regexp.MustCompile(`\b[A-Za-z_][A-Za-z0-9_']*\.(?:[2-9]|\d{2,})\b`)
	structOpTypeDestructRe        = regexp.MustCompile(`\{[^}]*\bopType\s*:=`)
	ndPositionalProjRe            = regexp.MustCompile(`\bnd\.\d+\b`)
	ndAnonDestructRe              = regexp.MustCompile(`⟨[^⟩]*⟩\s*:=\s*nd\b`)
	onnxEliminatorRe              = regexp.MustCompile(`\b(?:OnnxNode|OnnxGraph|OnnxModel)\.(?:mk|casesOn|rec|recOn|brecOn|noConfusion|noConfusionType|below|ibelow)\b`)
	ndMatchDestructRe             = regexp.MustCompile(`\bmatch\s+nd\s+with\b`)
	ndWordRe                      = regexp.MustCompile(`\bnd\b`)
	ndDirectFieldRe               = regexp.MustCompile(`\bnd\.(?:(?:opType|inputs|outputs|attributes|name|attrFloat|attrInt|attrStringChecked)|(?:attr|attrInts|attrFloats|attrTensor)\?)($|[^A-Za-z0-9_'!?])`)
	constBranchHeaderRe           = regexp.MustCompile(`^(?:else\s+)?if\s+nd\.opType\s*==\s*"Constant"\s+then$`)
	tryOrCatchWordRe              = regexp.MustCompile(`\b(?:try|catch)\b`)
	dotNodesRe                    = regexp.MustCompile(`\.nodes\b`)
	dotGraphRe                    = regexp.MustCompile(`\.graph\b`)
	stPrimeNodesRe                = regexp.MustCompile(`\bst'\.nodes\b`)
	ctxWordRe                     = regexp.MustCompile(`\bctx\b`)
	ctxParamDeclRe                = regexp.MustCompile(`\((?:[A-Za-z_][A-Za-z0-9_']*\s+)*ctx\s*:\s*String\)`)
	ctxHelperSigStartRe           = regexp.MustCompile(`^\s*let\s+(getTy|materializeFloatConst|lookupRuntime)\s*:=\s*fun\b`)
	ctxTrailingHelperRe           = regexp.MustCompile(`^\s*(?:let\s+(?:[A-Za-z_][A-Za-z0-9_']*|\(\s*[A-Za-z_][A-Za-z0-9_']*(?:\s*,\s*[A-Za-z_][A-Za-z0-9_']*)*\s*\))\s*←\s*)?(?:lookupRuntime|materializeFloatConst|getTy)\s+((?:[A-Za-z_][A-Za-z0-9_']*(?:\[\d+\]!?)?\s+)+)ctx\s*$`)
	ctxVerifiedMapErrorRe         = regexp.MustCompile(`(?:\(\s*←\s*\(\s*(?:lowerVerifiedUnaryOpWithAttrs\?|lowerVerifiedCompositeUnaryCoreOp\?)\s+nd\.opType\s+nd\.attributes\s*\)\.mapError\s+fun\s+e\s*=>\s*s!"\{ctx\}[^"]*"\s*\)|\(\s*(?:lowerVerifiedParamUnaryCoreOp\?\s+nd\.opType\s+nd\.attributes\s+optMin\?\s+optMax\?|lowerVerifiedHighUnaryOp\?\s+nd\.opType\s+nd\.attributes\s+optExp\?|checkVerifiedPassthroughMode\s+nd\.opType\s+\(some\s+tmBs\[0\]!\)|classifyCastTarget\?\s+nd\.attributes|lowerVerifiedCastRuntime\?\s+nd\.opType\s+nd\.attributes|lowerVerifiedReduceOp\?\s+nd\.opType\s+nd\.attributes\s+optAxesInput\?\s+xTy\.shape|lowerVerifiedSoftmaxOp\?\s+nd\.opType\s+nd\.attributes\s+legacySoftmax\s+xTy\.shape|lowerVerifiedLogSoftmaxOp\?\s+nd\.opType\s+nd\.attributes\s+legacySoftmax\s+opts\.allowViewOps\s+xTy\.shape|validateArgExtremumAttrs\?\s+nd\.opType\s+nd\.attributes|lowerVerifiedArgExtremumOp\?\s+nd\.opType\s+nd\.attributes\s+opts\.allowViewOps\s+xTy\.shape)\s*\)\.mapError\s+fun\s+e\s*=>\s*s!"\{ctx\}[^"]*")`)
	lblWordRe                     = regexp.MustCompile(`\blbl\b`)
	lblNameFieldRe                = regexp.MustCompile(`^\s*name\s*:=\s*(?:lbl|(?:step|stp)\.nodeName\s+(?:lbl|s!"\{lbl\}\s*")|s!"\{lbl\}\s*")(?:\s*,\s*op\s*:=\s*\.core\s+[A-Za-z_][A-Za-z0-9_']*\s*,\s*inputs\s*:=\s*#\[[^\]\n]*\]\s*,\s*outputs\s*:=\s*#\[[^\]\n]*\])?\s*$`)
	opTypeParamDeclRe             = regexp.MustCompile(`\(\s*opType\s*:\s*String\s*\)`)
	emitCompareOpTypeRe           = regexp.MustCompile(`\bemitCompareIR\s+opType\b`)
	modelWordRe                   = regexp.MustCompile(`\bmodel\b`)
	modelAllowedFieldRe           = regexp.MustCompile(`\bmodel\.(?:hasGraph|defaultOpsetVersion)\b`)
	modelGraphOutputsRe           = regexp.MustCompile(`\bmodel\.graph\.outputs\b`)
	aneProgGraphInputsRe          = regexp.MustCompile(`\baneProg\.graph\.inputs\b`)
	gNodesRe                      = regexp.MustCompile(`\bg\.nodes\b`)
	gWordRe                       = regexp.MustCompile(`\bg\b`)
	gAllowedFieldRe               = regexp.MustCompile(`\bg\.(?:outputs|name|initializers|inputs)\b`)
	modelGraphNodesRe             = regexp.MustCompile(`\b(?:model\.graph\.nodes|OnnxGraph\.nodes|OnnxModel\.graph|OnnxGraph\.mk|OnnxModel\.mk)\b`)
	modelOrGPosProjRe             = regexp.MustCompile(`\b(?:model|g)\.\d+\b`)
	modelOrGDestructRe            = regexp.MustCompile(`(?:⟨[^⟩]*⟩\s*:=\s*(?:model|g)\b|\bmatch\s+(?:model|g)\s+with\b)`)
	namespaceDeclRe               = regexp.MustCompile(`\bnamespace\s+([A-Za-z_][A-Za-z0-9_'.]*)`)
	proofsForbiddenDeclRe         = regexp.MustCompile(`\b(?:def|abbrev|theorem|lemma|structure|inductive|opaque|axiom|class)\s+[A-Za-z0-9_'.]*(?:S_verifiedOnnxOps_|VerifiedOpProof|Vane\.Spec\.)`)
	proofsWave2ForbiddenDeclRe    = regexp.MustCompile(`\b(?:def|abbrev|theorem|lemma|structure|inductive|opaque|axiom|class)\s+[A-Za-z0-9_'.]*(?:S_wave2_|S_verifiedOnnxOpsWave2_|VerifiedOpWave2Proof|Vane\.Spec\.)`)
	proofsWave3ForbiddenDeclRe    = regexp.MustCompile(`\b(?:def|abbrev|theorem|lemma|structure|inductive|opaque|axiom|class)\s+[A-Za-z0-9_'.]*(?:S_wave3_|S_verifiedOnnxOpsWave3_|VerifiedOpWave3Proof|Vane\.Spec\.)`)
	proofsWave4ForbiddenDeclRe    = regexp.MustCompile(`\b(?:def|abbrev|theorem|lemma|structure|inductive|opaque|axiom|class)\s+[A-Za-z0-9_'.]*(?:S_wave4_|S_verifiedOnnxOpsWave4_|VerifiedOpWave4Proof|Vane\.Spec\.)`)
	proofsWave5ForbiddenDeclRe    = regexp.MustCompile(`\b(?:def|abbrev|theorem|lemma|structure|inductive|opaque|axiom|class)\s+[A-Za-z0-9_'.]*(?:S_wave5_|S_verifiedOnnxOpsWave5_|VerifiedOpWave5Proof|Vane\.Spec\.)`)
	proofsWave6ForbiddenDeclRe    = regexp.MustCompile(`\b(?:def|abbrev|theorem|lemma|structure|inductive|opaque|axiom|class)\s+[A-Za-z0-9_'.]*(?:S_wave6_|S_verifiedOnnxOpsWave6_|VerifiedOpWave6Proof|Vane\.Spec\.)`)
	anyDeclHeadRe                 = regexp.MustCompile(`\b(?:def|abbrev|opaque|theorem|lemma|structure|inductive|class|instance)\s+([A-Za-z_][A-Za-z0-9_'.!?]*)`)
	letKeywordRe                  = regexp.MustCompile(`\blet\b`)
	haveKeywordRe                 = regexp.MustCompile(`\bhave\b`)
	funKeywordRe                  = regexp.MustCompile(`\bfun\b`)
	forKeywordRe                  = regexp.MustCompile(`\bfor\b`)
	inKeywordRe                   = regexp.MustCompile(`\bin\b`)
	forBinderRe                   = regexp.MustCompile(`\bfor\s+([A-Za-z_][A-Za-z0-9_'.!?]*)\s+in\b`)
	typedBinderRe                 = regexp.MustCompile(`[\(\{\[]\s*((?:[A-Za-z_][A-Za-z0-9_'.!?]*\s+)*[A-Za-z_][A-Za-z0-9_'.!?]*)\s*:`)
	renamingWordRe                = regexp.MustCompile(`\brenaming\b`)
	exportWordRe                  = regexp.MustCompile(`\bexport\b`)
	importWordRe                  = regexp.MustCompile(`\bimport\b`)
	openWordRe                    = regexp.MustCompile(`\bopen\b`)
	hidingWordRe                  = regexp.MustCompile(`\bhiding\b`)
	stdlibShadowPrefixRe          = regexp.MustCompile(`(?:^|\.)(?:String|ByteArray|Array|Except|Option|List|Nat|UInt8|UInt16|UInt32|UInt64|Int|Char|IO|System)\.`)
	lowerForbiddenDeclPrefixRe    = regexp.MustCompile(`(?:^|\.)(?:_root_|Vane\.Frontend\.Onnx|OnnxNode|OnnxGraph|OnnxModel)\.`)
	forbiddenInstanceOrSyntaxRe   = regexp.MustCompile(`\b(?:instance|attribute|macro|macro_rules|syntax|elab|elab_rules|notation|infix|infixl|infixr|prefix|postfix)\b`)
	instanceKeywordRe             = regexp.MustCompile(`\binstance\b`)
	attrInstanceRe                = regexp.MustCompile(`(?:attribute\s*\[|@\[)[^\]]*\binstance\b`)
	forbiddenTypeclassInstRe      = regexp.MustCompile(`\b(?:(?:BEq|DecidableEq|ToString)\s+\(?\s*String\s*\)?|MonadExcept)\b`)
	topLevelCmdStartRe            = regexp.MustCompile(`^(?:(?:import|open|public|private|protected|namespace|section|end|def|theorem|lemma|structure|inductive|abbrev|mutual|set_option|variable|universe|noncomputable|partial|unsafe|class|instance|export|attribute)\b|@\[|#)`)
	canonicalLowerExportRe        = regexp.MustCompile(`\bexport\s+Vane\.IR\s*\(\s*PowKind\s+powKindToF64Bits\s+classifyPowBits\s+classifyPowExponent\s+GeluApprox\s+classifyGeluApprox\s+isValidLayerNormParamShape\s*\)`)
	whereWordRe                   = regexp.MustCompile(`\bwhere\b`)
	allowedTypeWhereLineRe        = regexp.MustCompile(`^(?:@\[[^\]]+\]\s*)*(?:(?:private|protected|public)\s+)*(?:structure|inductive|class)\s+[A-Za-z_][A-Za-z0-9_'.]*\s+where\s*$`)
	throwFollowedByStrRe          = regexp.MustCompile(`^\s*(?:s!)?"`)
	anyIdentPosProjRe             = regexp.MustCompile(`\b[A-Za-z_][A-Za-z0-9_']*\.\d+\b`)
	onnxStructPatArmRe            = regexp.MustCompile(`\|[^=\n]*\{[^}\n]*:=[^}\n]*\}[^=\n]*=>`)
	sigAllSoundFrozenRe           = regexp.MustCompile(`^: Vane\.Spec\.S_verifiedOnnxOps_all_sound$`)
	sigCompleteUnaryFrozen        = regexp.MustCompile(`^: Vane\.Spec\.S_verifiedOnnxOps_complete_unary$`)
	sigCompleteBinFrozen          = regexp.MustCompile(`^: Vane\.Spec\.S_verifiedOnnxOps_complete_binary$`)
	sigNodupFrozenRe              = regexp.MustCompile(`^: Vane\.Spec\.S_verifiedOnnxOps_nodup$`)
	sigDisjointFrozenRe           = regexp.MustCompile(`^: Vane\.Spec\.S_verifiedOnnxOps_unary_binary_disjoint$`)
	sigWave2ParamSoundRe          = regexp.MustCompile(`^: Vane\.Spec\.S_wave2_paramUnaryCore_sound$`)
	sigWave2CompositeSoundRe      = regexp.MustCompile(`^: Vane\.Spec\.S_wave2_compositeUnaryCore_sound$`)
	sigWave2HighSoundRe           = regexp.MustCompile(`^: Vane\.Spec\.S_wave2_highUnary_sound$`)
	sigWave2PassthroughRe         = regexp.MustCompile(`^: Vane\.Spec\.S_wave2_passthrough_sound$`)
	sigWave2NodupRe               = regexp.MustCompile(`^: Vane\.Spec\.S_verifiedOnnxOpsWave2_nodup$`)
	sigWave2DisjointRe            = regexp.MustCompile(`^: Vane\.Spec\.S_verifiedOnnxOpsWave2_disjoint_wave1$`)
	sigWave2CompleteRe            = regexp.MustCompile(`^: Vane\.Spec\.S_verifiedOnnxOpsWave2_complete$`)
	sigWave2NonvacuousRe          = regexp.MustCompile(`^: Vane\.Spec\.S_wave2_nonvacuous$`)
	sigWave3CompareSoundRe        = regexp.MustCompile(`^: Vane\.Spec\.S_wave3_compare_sound$`)
	sigWave3LogicSoundRe          = regexp.MustCompile(`^: Vane\.Spec\.S_wave3_logic_sound$`)
	sigWave3WhereSoundRe          = regexp.MustCompile(`^: Vane\.Spec\.S_wave3_where_sound$`)
	sigWave3PReluSoundRe          = regexp.MustCompile(`^: Vane\.Spec\.S_wave3_prelu_sound$`)
	sigWave3CastSoundRe           = regexp.MustCompile(`^: Vane\.Spec\.S_wave3_cast_sound$`)
	sigWave3NodupRe               = regexp.MustCompile(`^: Vane\.Spec\.S_verifiedOnnxOpsWave3_nodup$`)
	sigWave3DisjointRe            = regexp.MustCompile(`^: Vane\.Spec\.S_verifiedOnnxOpsWave3_disjoint$`)
	sigWave3CompleteRe            = regexp.MustCompile(`^: Vane\.Spec\.S_verifiedOnnxOpsWave3_complete$`)
	sigWave3NonvacuousRe          = regexp.MustCompile(`^: Vane\.Spec\.S_wave3_nonvacuous$`)
	sigWave3CompareMathRe         = regexp.MustCompile(`^: Vane\.Spec\.S_wave3_compare_math$`)
	sigWave3LogicCastMathRe       = regexp.MustCompile(`^: Vane\.Spec\.S_wave3_logic_cast_math$`)
	sigWave3WhereMathRe           = regexp.MustCompile(`^: Vane\.Spec\.S_wave3_where_math$`)
	sigWave3PReluMathRe           = regexp.MustCompile(`^: Vane\.Spec\.S_wave3_prelu_math$`)
	sigWave4ReduceSoundRe         = regexp.MustCompile(`^: Vane\.Spec\.S_wave4_reduce_sound$`)
	sigWave4SoftmaxSoundRe        = regexp.MustCompile(`^: Vane\.Spec\.S_wave4_softmax_sound$`)
	sigWave4LogSoftmaxSoundRe     = regexp.MustCompile(`^: Vane\.Spec\.S_wave4_logSoftmax_sound$`)
	sigWave4ArgMaxMinSoundRe      = regexp.MustCompile(`^: Vane\.Spec\.S_wave4_argMaxMin_sound$`)
	sigWave4NodupRe               = regexp.MustCompile(`^: Vane\.Spec\.S_verifiedOnnxOpsWave4_nodup$`)
	sigWave4DisjointRe            = regexp.MustCompile(`^: Vane\.Spec\.S_verifiedOnnxOpsWave4_disjoint$`)
	sigWave4CompleteRe            = regexp.MustCompile(`^: Vane\.Spec\.S_verifiedOnnxOpsWave4_complete$`)
	sigWave4NonvacuousRe          = regexp.MustCompile(`^: Vane\.Spec\.S_wave4_nonvacuous$`)
	sigWave4NatToF16ExactMathRe   = regexp.MustCompile(`^: Vane\.Spec\.S_wave4_natToF16Exact_math$`)
	sigWave4ArgMaxMinMathRe       = regexp.MustCompile(`^: Vane\.Spec\.S_wave4_argMaxMin_math$`)
	sigWave4Size1ZeroMathRe       = regexp.MustCompile(`^: Vane\.Spec\.S_wave4_size1_zero_math$`)
	sigWave4SoftmaxDecomposeEqRe  = regexp.MustCompile(`^: Vane\.Spec\.S_wave4_softmax_decompose_eq$`)
	sigWave4ReduceAxesShapeMathRe = regexp.MustCompile(`^: Vane\.Spec\.S_wave4_reduce_axes_shape_math$`)
	sigWave4ArgMaxMinBridgeRe     = regexp.MustCompile(`^: Vane\.Spec\.S_wave4_argMaxMin_tensor_bridge$`)
	sigWave4SoftmaxMathRe         = regexp.MustCompile(`^: Vane\.Spec\.S_wave4_softmax_math$`)
	sigWave4LogSoftmaxMathRe      = regexp.MustCompile(`^: Vane\.Spec\.S_wave4_logSoftmax_math$`)
	sigWave5ConstantSoundRe       = regexp.MustCompile(`^: Vane\.Spec\.S_wave5_constant_sound$`)
	sigWave5ViewReshapeSoundRe    = regexp.MustCompile(`^: Vane\.Spec\.S_wave5_view_reshape_family_sound$`)
	sigWave5TransposeSoundRe      = regexp.MustCompile(`^: Vane\.Spec\.S_wave5_transpose_sound$`)
	sigWave5ConcatSoundRe         = regexp.MustCompile(`^: Vane\.Spec\.S_wave5_concat_sound$`)
	sigWave5SliceSoundRe          = regexp.MustCompile(`^: Vane\.Spec\.S_wave5_slice_sound$`)
	sigWave5SplitSoundRe          = regexp.MustCompile(`^: Vane\.Spec\.S_wave5_split_sound$`)
	sigWave5ExpandSoundRe         = regexp.MustCompile(`^: Vane\.Spec\.S_wave5_expand_sound$`)
	sigWave5TileSoundRe           = regexp.MustCompile(`^: Vane\.Spec\.S_wave5_tile_sound$`)
	sigWave5PadSoundRe            = regexp.MustCompile(`^: Vane\.Spec\.S_wave5_pad_sound$`)
	sigWave5DepthSpaceSoundRe     = regexp.MustCompile(`^: Vane\.Spec\.S_wave5_depth_space_sound$`)
	sigWave5ResizeUpsampleSoundRe = regexp.MustCompile(`^: Vane\.Spec\.S_wave5_resize_upsample_sound$`)
	sigWave5NodupRe               = regexp.MustCompile(`^: Vane\.Spec\.S_verifiedOnnxOpsWave5_nodup$`)
	sigWave5DisjointRe            = regexp.MustCompile(`^: Vane\.Spec\.S_verifiedOnnxOpsWave5_disjoint$`)
	sigWave5CompleteRe            = regexp.MustCompile(`^: Vane\.Spec\.S_verifiedOnnxOpsWave5_complete$`)
	sigWave5NonvacuousRe          = regexp.MustCompile(`^: Vane\.Spec\.S_wave5_nonvacuous$`)
	sigWave6ConvSoundRe           = regexp.MustCompile(`^: Vane\.Spec\.S_wave6_conv_sound$`)
	sigWave6PoolSoundRe           = regexp.MustCompile(`^: Vane\.Spec\.S_wave6_pool_sound$`)
	sigWave6LinearSoundRe         = regexp.MustCompile(`^: Vane\.Spec\.S_wave6_linear_sound$`)
	sigWave6BatchNormSoundRe      = regexp.MustCompile(`^: Vane\.Spec\.S_wave6_batchNorm_sound$`)
	sigWave6LayerRmsNormSoundRe   = regexp.MustCompile(`^: Vane\.Spec\.S_wave6_layerRmsNorm_sound$`)
	sigWave6InstGroupNormSoundRe  = regexp.MustCompile(`^: Vane\.Spec\.S_wave6_instanceGroupNorm_sound$`)
	sigWave6GatherSoundRe         = regexp.MustCompile(`^: Vane\.Spec\.S_wave6_gather_sound$`)
	sigWave6DequantizeLinearRe    = regexp.MustCompile(`^: Vane\.Spec\.S_wave6_dequantizeLinear_sound$`)
	sigWave6NodupRe               = regexp.MustCompile(`^: Vane\.Spec\.S_verifiedOnnxOpsWave6_nodup$`)
	sigWave6DisjointRe            = regexp.MustCompile(`^: Vane\.Spec\.S_verifiedOnnxOpsWave6_disjoint$`)
	sigWave6CompleteRe            = regexp.MustCompile(`^: Vane\.Spec\.S_verifiedOnnxOpsWave6_complete$`)
	sigWave6NonvacuousRe          = regexp.MustCompile(`^: Vane\.Spec\.S_wave6_nonvacuous$`)
)

// leanLexed holds three equal-length, column-aligned views of comment-stripped Lean source plus
// exact per-line interpolation-aware lexer metadata:
//   - rawLines:        comments blanked to spaces (newlines preserved), string/char literals intact
//   - maskLines:       comments AND plain string/char interiors blanked to spaces (same rune width,
//     newlines, quote delimiters, and `{...}` interpolation code preserved)
//   - codeLines:       ONLY true Lean code (outside comments, outside string/char literals including
//     their quote delimiters; `{...}` interpolation code preserved with balanced `{`/`}` delimiters)
//   - startInStr[i]:   true iff line i begins inside an open multi-line string literal
//   - closeStrRune[i]: rune column on line i where the open multi-line string from line start
//     closes (or -1 if line i does not begin in a string or does not close that string)
//   - startDelimDepth / endDelimDepth / minDelimDepth / hasTopPipe: exact per-line delimiter
//     depth and depth-0 standalone `|` flags computed directly by the single-pass lexer
//   - hasMultiLineStr[i]: true iff line i is part of any multi-line string literal
//   - hasNestedInterp[i]: true iff line i enters a nested string interpolation (`strDepth > 1` or
//     an interpolated `s!"..."` inside an interpolation).
type leanLexed struct {
	rawLines        []string
	maskLines       []string
	codeLines       []string
	startInStr      []bool
	closeStrRune    []int
	startDelimDepth []int
	endDelimDepth   []int
	minDelimDepth   []int
	hasTopPipe      []bool
	hasMultiLineStr []bool
	hasNestedInterp []bool
}

// lexLeanDual performs a single-pass interpolation-aware lex producing equal-width
// string-preserving, character-level string-masked, and code-only buffers alongside exact
// per-line delimiter depth and nesting flags. Raw strings and unterminated or unbalanced
// comments, strings, or interpolations fail closed.
func lexLeanDual(src, filename string) (*leanLexed, error) {
	runes := []rune(src)
	n := len(runes)
	keep := make([]rune, 0, n)
	mask := make([]rune, 0, n)
	code := make([]rune, 0, n)
	startInStr := []bool{false}
	closeStrRune := []int{-1}
	startDelimDepth := []int{0}
	endDelimDepth := []int{0}
	minDelimDepth := []int{0}
	hasTopPipe := []bool{false}
	hasMultiLineStr := []bool{false}
	hasNestedInterp := []bool{false}
	curLine := 0
	lineStartOutIdx := 0
	curDelimDepth := 0

	nextLine := func(inStr bool) {
		endDelimDepth[curLine] = curDelimDepth
		curLine++
		lineStartOutIdx = len(mask)
		startInStr = append(startInStr, inStr)
		closeStrRune = append(closeStrRune, -1)
		startDelimDepth = append(startDelimDepth, curDelimDepth)
		endDelimDepth = append(endDelimDepth, curDelimDepth)
		minDelimDepth = append(minDelimDepth, curDelimDepth)
		hasTopPipe = append(hasTopPipe, false)
		hasMultiLineStr = append(hasMultiLineStr, false)
		hasNestedInterp = append(hasNestedInterp, false)
	}

	var scanCodeDual func(i int, stopOnRbrace bool, strDepth, interpDepth int) (int, error)
	var scanStrDual func(i int, interpolated bool, strDepth, interpDepth int) (int, error)

	scanStrDual = func(i int, interpolated bool, strDepth, interpDepth int) (int, error) {
		start := i
		openLine := curLine
		if strDepth > 1 || (interpolated && interpDepth >= 1) {
			hasNestedInterp[curLine] = true
		}
		nextInterpDepth := interpDepth
		if interpolated {
			nextInterpDepth++
		}
		keep = append(keep, '"')
		mask = append(mask, '"')
		code = append(code, ' ')
		i++ // consume opening '"'
		for i < n {
			c := runes[i]
			if c == '"' {
				closeCol := len(mask) - lineStartOutIdx
				keep = append(keep, '"')
				mask = append(mask, '"')
				code = append(code, ' ')
				if curLine > openLine {
					for ln := openLine; ln <= curLine; ln++ {
						hasMultiLineStr[ln] = true
					}
				}
				if strDepth == 0 && curLine > openLine && startInStr[curLine] && closeStrRune[curLine] < 0 {
					closeStrRune[curLine] = closeCol
				}
				return i + 1, nil
			}
			if c == '\\' {
				if i+1 >= n {
					return 0, fmt.Errorf("%s:%d: unterminated string literal", filename, lineOf(runes, start))
				}
				nxt := runes[i+1]
				keep = append(keep, c, nxt)
				if nxt == '\n' {
					mask = append(mask, ' ', '\n')
					code = append(code, ' ', '\n')
					nextLine(true)
				} else {
					mask = append(mask, ' ', ' ')
					code = append(code, ' ', ' ')
				}
				i += 2
			} else if interpolated && c == '{' {
				keep = append(keep, '{')
				mask = append(mask, '{')
				code = append(code, '{')
				curDelimDepth++
				var err error
				i, err = scanCodeDual(i+1, true, strDepth+1, nextInterpDepth)
				if err != nil {
					return 0, err
				}
				keep = append(keep, '}')
				mask = append(mask, '}')
				code = append(code, '}')
				if curDelimDepth > 0 {
					curDelimDepth--
					if curDelimDepth < minDelimDepth[curLine] {
						minDelimDepth[curLine] = curDelimDepth
					}
				}
			} else {
				keep = append(keep, c)
				if c == '\n' {
					mask = append(mask, '\n')
					code = append(code, '\n')
					nextLine(true)
				} else {
					mask = append(mask, ' ')
					code = append(code, ' ')
				}
				i++
			}
		}
		return 0, fmt.Errorf("%s:%d: unterminated string literal", filename, lineOf(runes, start))
	}

	scanCodeDual = func(i int, stopOnRbrace bool, strDepth, interpDepth int) (int, error) {
		braceDepth := 0
		parenDepth := 0
		bracketDepth := 0
		pendingInterp := false
		for i < n {
			c := runes[i]
			if stopOnRbrace {
				if c == '{' {
					braceDepth++
					pendingInterp = false
					keep = append(keep, c)
					mask = append(mask, c)
					code = append(code, c)
					curDelimDepth++
					i++
					continue
				}
				if c == '}' {
					if braceDepth == 0 {
						if parenDepth != 0 || bracketDepth != 0 {
							return 0, fmt.Errorf("%s:%d: unbalanced delimiter inside string interpolation", filename, lineOf(runes, i))
						}
						return i + 1, nil
					}
					braceDepth--
					pendingInterp = false
					keep = append(keep, c)
					mask = append(mask, c)
					code = append(code, c)
					if curDelimDepth > 0 {
						curDelimDepth--
						if curDelimDepth < minDelimDepth[curLine] {
							minDelimDepth[curLine] = curDelimDepth
						}
					}
					i++
					continue
				}
			}

			if hasPrefixAt(runes, i, '/', '-') {
				start := i
				depth := 1
				keep = append(keep, ' ', ' ')
				mask = append(mask, ' ', ' ')
				code = append(code, ' ', ' ')
				i += 2
				for i < n && depth > 0 {
					if hasPrefixAt(runes, i, '/', '-') {
						depth++
						keep = append(keep, ' ', ' ')
						mask = append(mask, ' ', ' ')
						code = append(code, ' ', ' ')
						i += 2
					} else if hasPrefixAt(runes, i, '-', '/') {
						depth--
						keep = append(keep, ' ', ' ')
						mask = append(mask, ' ', ' ')
						code = append(code, ' ', ' ')
						i += 2
					} else {
						if runes[i] == '\n' {
							keep = append(keep, '\n')
							mask = append(mask, '\n')
							code = append(code, '\n')
							nextLine(false)
						} else {
							keep = append(keep, ' ')
							mask = append(mask, ' ')
							code = append(code, ' ')
						}
						i++
					}
				}
				if depth > 0 {
					return 0, fmt.Errorf("%s:%d: unterminated block comment", filename, lineOf(runes, start))
				}
			} else if hasPrefixAt(runes, i, '-', '-') {
				for i < n && runes[i] != '\n' {
					keep = append(keep, ' ')
					mask = append(mask, ' ')
					code = append(code, ' ')
					i++
				}
			} else if c == '\n' {
				keep = append(keep, '\n')
				mask = append(mask, '\n')
				code = append(code, '\n')
				nextLine(false)
				i++
			} else if unicode.IsSpace(c) {
				keep = append(keep, c)
				mask = append(mask, c)
				code = append(code, c)
				i++
			} else if isRawStringOpener(runes, i) {
				return 0, fmt.Errorf("%s:%d: raw string literal is forbidden by lean-guard", filename, lineOf(runes, i))
			} else if isInterpPrefix(runes, i) {
				keep = append(keep, runes[i], runes[i+1])
				mask = append(mask, runes[i], runes[i+1])
				code = append(code, runes[i], runes[i+1])
				i += 2
				pendingInterp = true
			} else if c == '"' {
				var err error
				i, err = scanStrDual(i, pendingInterp, strDepth, interpDepth)
				if err != nil {
					return 0, err
				}
				pendingInterp = false
			} else if c == '\'' && (len(keep) == 0 || !isIdentChar(keep[len(keep)-1])) {
				pendingInterp = false
				if nextIdx, ok := matchCharLit(runes, i); ok {
					keep = append(keep, runes[i:nextIdx]...)
					mask = append(mask, '\'')
					code = append(code, ' ')
					for k := i + 1; k < nextIdx-1; k++ {
						mask = append(mask, ' ')
						code = append(code, ' ')
					}
					mask = append(mask, '\'')
					code = append(code, ' ')
					i = nextIdx
				} else {
					keep = append(keep, c)
					mask = append(mask, c)
					code = append(code, c)
					i++
				}
			} else {
				pendingInterp = false
				switch c {
				case '(':
					parenDepth++
					curDelimDepth++
				case ')':
					if stopOnRbrace && parenDepth == 0 {
						return 0, fmt.Errorf("%s:%d: unbalanced ')' inside string interpolation", filename, lineOf(runes, i))
					}
					if parenDepth > 0 {
						parenDepth--
					}
					if curDelimDepth > 0 {
						curDelimDepth--
						if curDelimDepth < minDelimDepth[curLine] {
							minDelimDepth[curLine] = curDelimDepth
						}
					}
				case '[':
					bracketDepth++
					curDelimDepth++
				case ']':
					if stopOnRbrace && bracketDepth == 0 {
						return 0, fmt.Errorf("%s:%d: unbalanced ']' inside string interpolation", filename, lineOf(runes, i))
					}
					if bracketDepth > 0 {
						bracketDepth--
					}
					if curDelimDepth > 0 {
						curDelimDepth--
						if curDelimDepth < minDelimDepth[curLine] {
							minDelimDepth[curLine] = curDelimDepth
						}
					}
				case '{':
					curDelimDepth++
				case '}':
					if curDelimDepth > 0 {
						curDelimDepth--
						if curDelimDepth < minDelimDepth[curLine] {
							minDelimDepth[curLine] = curDelimDepth
						}
					}
				case '|':
					if curDelimDepth == 0 {
						prevPipe := i > 0 && runes[i-1] == '|'
						nextPipeOrGt := i+1 < n && (runes[i+1] == '|' || runes[i+1] == '>')
						if !prevPipe && !nextPipeOrGt {
							hasTopPipe[curLine] = true
						}
					}
				}
				keep = append(keep, c)
				mask = append(mask, c)
				code = append(code, c)
				i++
			}
		}
		if stopOnRbrace {
			return 0, fmt.Errorf("%s:%d: unterminated string interpolation", filename, lineOf(runes, n))
		}
		return i, nil
	}

	if _, err := scanCodeDual(0, false, 0, 0); err != nil {
		return nil, err
	}
	endDelimDepth[curLine] = curDelimDepth
	return &leanLexed{
		rawLines:        strings.Split(string(keep), "\n"),
		maskLines:       strings.Split(string(mask), "\n"),
		codeLines:       strings.Split(string(code), "\n"),
		startInStr:      startInStr,
		closeStrRune:    closeStrRune,
		startDelimDepth: startDelimDepth,
		endDelimDepth:   endDelimDepth,
		minDelimDepth:   minDelimDepth,
		hasTopPipe:      hasTopPipe,
		hasMultiLineStr: hasMultiLineStr,
		hasNestedInterp: hasNestedInterp,
	}, nil
}

func leadingSpaces(line string) int {
	n := 0
	for _, r := range line {
		if r == ' ' {
			n++
		} else if r == '\t' {
			n += 2
		} else {
			break
		}
	}
	return n
}

func extractQuotedOps(segment string) []string {
	matches := quotedStrRe.FindAllStringSubmatch(segment, -1)
	ops := make([]string, 0, len(matches))
	for _, m := range matches {
		if m[1] != "" {
			ops = append(ops, m[1])
		}
	}
	return ops
}

// sliceByRuneRange converts byte offsets in maskRef into rune counts and slices s identically.
func sliceByRuneRange(s string, startByte, endByte int, maskRef string) string {
	startRune := len([]rune(maskRef[:startByte]))
	endRune := len([]rune(maskRef[:endByte]))
	sr := []rune(s)
	if startRune < 0 || endRune > len(sr) || startRune > endRune {
		return ""
	}
	return string(sr[startRune:endRune])
}

// trimSpaceAligned trims leading and trailing whitespace using `mask`'s rune boundaries and
// slices `raw`, `mask`, and `code` identically so all three remain strictly column-aligned.
func trimSpaceAligned(raw, mask, code string) (string, string, string) {
	rr := []rune(raw)
	mr := []rune(mask)
	cr := []rune(code)
	n := len(mr)
	if len(rr) != n || len(cr) != n {
		return strings.TrimSpace(raw), strings.TrimSpace(mask), strings.TrimSpace(code)
	}
	lo := 0
	for lo < n && unicode.IsSpace(mr[lo]) {
		lo++
	}
	hi := n
	for hi > lo && unicode.IsSpace(mr[hi-1]) {
		hi--
	}
	return string(rr[lo:hi]), string(mr[lo:hi]), string(cr[lo:hi])
}

// splitTopLevelPipes splits column-aligned (raw, mask, code) strings on standalone `|` tokens
// at delimiter depth 0 using the lexer's code-only view `code` (zero ad-hoc quote toggling!).
func splitTopLevelPipes(raw, mask, code string) (rawParts, maskParts, codeParts []string) {
	rr := []rune(raw)
	mr := []rune(mask)
	cr := []rune(code)
	n := len(cr)
	start := 0
	delimDepth := 0
	for i := 0; i < n; {
		c := cr[i]
		switch c {
		case '(', '[', '{':
			delimDepth++
		case ')', ']', '}':
			if delimDepth > 0 {
				delimDepth--
			}
		case '|':
			if delimDepth == 0 {
				if i+1 < n && (cr[i+1] == '|' || cr[i+1] == '>') {
					i += 2
					continue
				}
				rawParts = append(rawParts, string(rr[start:i]))
				maskParts = append(maskParts, string(mr[start:i]))
				codeParts = append(codeParts, string(cr[start:i]))
				start = i + 1
			}
		}
		i++
	}
	rawParts = append(rawParts, string(rr[start:]))
	maskParts = append(maskParts, string(mr[start:]))
	codeParts = append(codeParts, string(cr[start:]))
	return rawParts, maskParts, codeParts
}

// containsStandalonePipe returns true iff code (the lexer's code-only view, already stripped of
// comments, string literals, and char literals) contains a standalone `|` (excluding `||`/`|>`).
func containsStandalonePipe(code string) bool {
	cr := []rune(code)
	n := len(cr)
	for i := 0; i < n; {
		if cr[i] == '|' {
			if i+1 < n && (cr[i+1] == '|' || cr[i+1] == '>') {
				i += 2
				continue
			}
			return true
		}
		i++
	}
	return false
}

// scanDelimAndTopPipe updates the running delimiter depth (`(`, `[`, `{` vs `)`, `]`, `}`)
// across a lexer-produced code-only line `code` (where all string/char literals and comments
// are already blanked to spaces, eliminating any quote-toggle desync), returning the end-of-line
// depth, minimum depth reached on the line, and whether any standalone `|` occurs at depth 0.
func scanDelimAndTopPipe(code string, depth int) (endDepth, minDepth int, hasTopPipe bool) {
	cr := []rune(code)
	n := len(cr)
	minDepth = depth
	for i := 0; i < n; {
		switch cr[i] {
		case '(', '[', '{':
			depth++
		case ')', ']', '}':
			if depth > 0 {
				depth--
				if depth < minDepth {
					minDepth = depth
				}
			}
		case '|':
			if i+1 < n && (cr[i+1] == '|' || cr[i+1] == '>') {
				i += 2
				continue
			}
			if depth == 0 {
				hasTopPipe = true
			}
		}
		i++
	}
	return depth, minDepth, hasTopPipe
}

// hasWordAtDepth returns true iff code (lexer code-only view) contains a match for wordRe at
// delimiter depth targetDepth, starting from startDepth.
func hasWordAtDepth(code string, startDepth, targetDepth int, wordRe *regexp.Regexp) bool {
	cr := []rune(code)
	n := len(cr)
	out := make([]rune, 0, n)
	depth := startDepth
	for i := 0; i < n; i++ {
		c := cr[i]
		switch c {
		case '(', '[', '{':
			depth++
			out = append(out, ' ')
		case ')', ']', '}':
			if depth > 0 {
				depth--
			}
			out = append(out, ' ')
		default:
			if depth == targetDepth {
				out = append(out, c)
			} else {
				out = append(out, ' ')
			}
		}
	}
	return wordRe.MatchString(string(out))
}

type matchBlock struct {
	lineIdx    int
	matchCol   int
	armCol     int
	hasCatch   bool
	catchStart int
	catchBody  []string
}

// rejectForbiddenInstancesAndSyntax rejects any `instance`, `attribute`, or custom syntax/macro
// declaration in audited frontend files (`Lower.lean`, `Onnx.lean`, `VerifiedOp.lean`), scanning
// the lexer's code-only view `codeLines` (`deriving` clauses on structures are unaffected).
func rejectForbiddenInstancesAndSyntax(codeLines, rawLines []string, rel string) error {
	for i, cline := range codeLines {
		if m := forbiddenInstanceOrSyntaxRe.FindString(cline); m != "" {
			return fmt.Errorf("%s:%d: forbidden `%s` declaration/attribute in audited frontend file: %q",
				rel, i+1, m, strings.TrimSpace(rawLines[i]))
		}
	}
	return nil
}

// rejectGuillemets rejects any French-quote identifier delimiter `«` in comment-/string-masked
// Lean code so guillemet spoofing (`«Vane».«Spec»`, `«throw»`, etc.) fails closed.
func rejectGuillemets(maskLines []string, rel string) error {
	for i, mline := range maskLines {
		if strings.Contains(mline, "«") {
			return fmt.Errorf("%s:%d: forbidden guillemet identifier `«...»` in audited Lean source", rel, i+1)
		}
	}
	return nil
}

// extractStrictPatternOps splits an `opType` match pattern `(patRaw, patMask, patCode)` on
// top-level `|` and enforces that either:
//   - it is a single standalone identifier/wildcard catch-all (when allowCatchAll is true), OR
//   - EVERY segment is a strict unescaped quoted ONNX identifier `"([A-Za-z][A-Za-z0-9_]*)"`
//     (rejecting escape sequences like `"\x53neakyOp"`, interpolations, or mixed wildcards).
func extractStrictPatternOps(patRaw, patMask, patCode string, allowCatchAll bool, rel string, lineNum int) (ops []string, isCatchAll bool, err error) {
	rawSegs, maskSegs, _ := splitTopLevelPipes(patRaw, patMask, patCode)
	var nonEmptyRaw []string
	for k := range maskSegs {
		if strings.TrimSpace(maskSegs[k]) == "" {
			continue
		}
		nonEmptyRaw = append(nonEmptyRaw, strings.TrimSpace(rawSegs[k]))
	}
	if len(nonEmptyRaw) == 0 {
		return nil, false, fmt.Errorf("%s:%d: empty `opType` match pattern", rel, lineNum)
	}
	if len(nonEmptyRaw) == 1 && allowCatchAll && plainIdentPatRe.MatchString(nonEmptyRaw[0]) {
		return nil, true, nil
	}
	for _, seg := range nonEmptyRaw {
		m := strictQuotedOpRe.FindStringSubmatch(seg)
		if m == nil {
			return nil, false, fmt.Errorf("%s:%d: invalid `opType` match pattern %q (only unescaped identifier string literals or a standalone catch-all wildcard are permitted)", rel, lineNum, seg)
		}
		ops = append(ops, m[1])
	}
	return ops, false, nil
}

// parseInlineMatchArms parses one or more inline `| pat1 | pat2 => body` arms from aligned
// (raw, mask) segments (already split at top-level `|`). Properly accumulates OR-patterns
// spanning multiple `|` segments without `=>`, validates every pattern segment strictly (P0-2),
// and returns whether an unclosed pattern remains pending for the next line.
func parseInlineMatchArms(rawParts, maskParts, codeParts []string, startIdx, lineIdx int, opSet map[string]bool, blk *matchBlock, rel string) (openPat bool, openPatOps int, err error) {
	var pendingOps []string
	sawPat := false
	for k := startIdx; k < len(maskParts); k++ {
		segRaw, segMask, segCode := trimSpaceAligned(rawParts[k], maskParts[k], codeParts[k])
		if segMask == "" {
			continue
		}
		arrow := strings.Index(segCode, "=>")
		if arrow < 0 {
			// OR-pattern segment without `=>` (e.g. `"SneakyOp"` in `| "SneakyOp" | "Conv" => ()`).
			m := strictQuotedOpRe.FindStringSubmatch(segRaw)
			if m == nil {
				return false, 0, fmt.Errorf("%s:%d: invalid `opType` OR-pattern segment %q (only unescaped identifier string literals are permitted)", rel, lineIdx+1, segRaw)
			}
			sawPat = true
			pendingOps = append(pendingOps, m[1])
			continue
		}
		patRaw := strings.TrimSpace(sliceByRuneRange(segRaw, 0, arrow, segCode))
		bodyRaw := strings.TrimSpace(sliceByRuneRange(segRaw, arrow+2, len(segCode), segCode))
		if len(pendingOps) == 0 && plainIdentPatRe.MatchString(patRaw) {
			blk.hasCatch = true
			blk.catchStart = lineIdx
			blk.catchBody = []string{bodyRaw}
		} else {
			m := strictQuotedOpRe.FindStringSubmatch(patRaw)
			if m == nil {
				return false, 0, fmt.Errorf("%s:%d: invalid `opType` match pattern %q (only unescaped identifier string literals or a standalone catch-all wildcard are permitted)", rel, lineIdx+1, patRaw)
			}
			allOps := append(pendingOps, m[1])
			for _, op := range allOps {
				opSet[op] = true
			}
		}
		pendingOps = nil
		sawPat = false
	}
	if sawPat {
		for _, op := range pendingOps {
			opSet[op] = true
		}
		return true, len(pendingOps), nil
	}
	return false, 0, nil
}

// validateCatchAllBody ensures the catch-all arm (`| other =>` / `| _ =>`) of the primary
// `match nd.opType with` in decodeOnnxToHighGraph only throws an unsupported-operator error.
func validateCatchAllBody(bodyLines []string, rel string) error {
	var nonEmpty []string
	for _, l := range bodyLines {
		t := strings.TrimSpace(l)
		if t != "" {
			nonEmpty = append(nonEmpty, t)
		}
	}
	joined := strings.Join(nonEmpty, " ")
	if !catchAllUnsupportedRe.MatchString(joined) {
		return fmt.Errorf("%s: primary `match nd.opType with` catch-all arm must directly throw an unsupported ONNX operator error (got %q)", rel, joined)
	}
	return nil
}

// findClosingMaskInterpQuote starts at the opening `"` byte offset of an interpolated
// string literal in a masked code line (where plain string/char interiors and escapes are
// already blanked to spaces, while `{...}` interpolation code and quote delimiters remain)
// and returns the byte offset immediately AFTER its matching closing `"`.
func findClosingMaskInterpQuote(maskLine string, openQuoteByte int) (int, bool) {
	if openQuoteByte < 0 || openQuoteByte >= len(maskLine) || maskLine[openQuoteByte] != '"' {
		return 0, false
	}
	mr := []rune(maskLine[openQuoteByte:])
	n := len(mr)
	var scanStr func(i int) (int, bool)
	var scanCode func(i int) (int, bool)

	scanStr = func(i int) (int, bool) {
		if i >= n || mr[i] != '"' {
			return 0, false
		}
		i++ // consume opening '"'
		for i < n {
			switch mr[i] {
			case '"':
				return i + 1, true
			case '{':
				var ok bool
				i, ok = scanCode(i + 1)
				if !ok {
					return 0, false
				}
			default:
				i++
			}
		}
		return 0, false
	}

	scanCode = func(i int) (int, bool) {
		braceDepth := 0
		for i < n {
			switch mr[i] {
			case '{':
				braceDepth++
				i++
			case '}':
				if braceDepth == 0 {
					return i + 1, true
				}
				braceDepth--
				i++
			case '"':
				var ok bool
				i, ok = scanStr(i)
				if !ok {
					return 0, false
				}
			default:
				i++
			}
		}
		return 0, false
	}

	endRune, ok := scanStr(0)
	if !ok {
		return 0, false
	}
	return openQuoteByte + len(string(mr[:endRune])), true
}

// stripAllowedThrowInterp replaces `needle` (e.g. "{nd.opType}" or "{ctx}") with "{}"
// strictly inside the anchored `throw s!"..."` literal of a `throw s!"..."` /
// `| ... => throw s!"..."` / `| throw s!"..."` / `if ... then throw s!"..."` statement
// whose closing `"` is followed ONLY by trailing whitespace and contains no `;`.
func stripAllowedThrowInterp(maskLine, needle string) string {
	loc := allowedThrowFormatRe.FindStringSubmatchIndex(maskLine)
	if loc == nil || len(loc) < 4 {
		return maskLine
	}
	throwStart := loc[2]
	openQuote := loc[3] - 1
	endAfterQuote, ok := findClosingMaskInterpQuote(maskLine, openQuote)
	if !ok {
		return maskLine
	}
	if strings.TrimSpace(maskLine[endAfterQuote:]) != "" {
		return maskLine
	}
	tail := maskLine[throwStart:endAfterQuote]
	if strings.Contains(tail, ";") {
		return maskLine
	}
	return maskLine[:throwStart] + strings.ReplaceAll(tail, needle, "{}") + maskLine[endAfterQuote:]
}

// stripAllowedOpTypeFormat replaces `{nd.opType}` with `{}` ONLY when it appears in:
//   - the exact diagnostic context binding `let ctx := s!"node '{lbl}' ({nd.opType})"`, or
//   - strictly inside the anchored `throw s!"..."` literal.
func stripAllowedOpTypeFormat(rawLine, maskLine string) string {
	if strings.TrimSpace(rawLine) == `let ctx := s!"node '{lbl}' ({nd.opType})"` {
		return strings.ReplaceAll(maskLine, "{nd.opType}", "{}")
	}
	return stripAllowedThrowInterp(maskLine, "{nd.opType}")
}

// auditOpTypeUses enforces that:
//  1. Every occurrence of `\bopType\b` inside decodeOnnxToHighGraph (including after closing `"`
//     of a multi-line string) is accounted for by audited patterns only (with `{nd.opType}`
//     strictly restricted to `throw s!"..."` and `let ctx := s!"node '{lbl}' ({nd.opType})"`).
//  2. No field-name-free `OnnxNode` projections or destructuring of `nd` occur (`nd.4`,
//     `let ⟨...⟩ := nd`, `OnnxNode.mk ... := nd`, `match nd with`).
func auditOpTypeUses(rawLines, maskLines, codeLines []string, primaryStart, primaryCatchAll int, validMatchLines map[int]bool, rel string) error {
	// P2-1 + v13 P0-1: Reject multi-line or single-line anonymous/constructor/eliminator/match destructuring of `nd`.
	joinedCode := strings.Join(codeLines, "\n")
	if ndPositionalProjRe.MatchString(joinedCode) {
		return fmt.Errorf("%s: forbidden positional projection `nd.<digit>` inside decodeOnnxToHighGraph", rel)
	}
	if ndAnonDestructRe.MatchString(joinedCode) {
		return fmt.Errorf("%s: forbidden anonymous constructor destructuring `⟨...⟩ := nd` inside decodeOnnxToHighGraph", rel)
	}
	if onnxEliminatorRe.MatchString(joinedCode) {
		return fmt.Errorf("%s: forbidden `OnnxNode`/`OnnxGraph`/`OnnxModel` constructor/eliminator destructuring inside decodeOnnxToHighGraph", rel)
	}
	if ndMatchDestructRe.MatchString(joinedCode) {
		return fmt.Errorf("%s: forbidden `match nd with` destructuring inside decodeOnnxToHighGraph", rel)
	}

	allowedPreMatchOps := map[string]bool{
		"Constant": true,
		"Identity": true,
		"Dropout":  true,
	}
	preMatchOpsSeen := make(map[string]int)

	for i, maskLine := range maskLines {
		if !strings.Contains(maskLine, "opType") {
			continue
		}
		if opTypeNeqRe.MatchString(maskLine) {
			return fmt.Errorf("%s: forbidden `!=` comparison on `opType` in decodeOnnxToHighGraph (line +%d): %q",
				rel, i+1, strings.TrimSpace(rawLines[i]))
		}
		s := maskLine
		// 1. P1-3: Strip `{nd.opType}` ONLY inside `throw s!"..."` tails and the exact `let ctx` diagnostic line.
		s = stripAllowedOpTypeFormat(rawLines[i], s)
		// 2. P0-7 + v13 P0-2: Before `primaryStart`, allow `nd.opType == "<Op>"` ONLY on exact positive
		// single-op branch headers for the 3 canonical pre-match ops (`Constant`, `Identity`, `Dropout`),
		// each appearing at most once!
		stripPlainCmp := func(re *regexp.Regexp, line string) string {
			return re.ReplaceAllStringFunc(line, func(m string) string {
				if strings.Contains(m, "{") {
					return m
				}
				return " _cmp_ "
			})
		}
		if primaryStart >= 0 && i < primaryStart {
			if m := preMatchOpBranchRe.FindStringSubmatch(rawLines[i]); m != nil {
				op := m[1]
				if !allowedPreMatchOps[op] {
					return fmt.Errorf("%s: forbidden pre-match `nd.opType == %q` branch in decodeOnnxToHighGraph (line +%d): only \"Constant\", \"Identity\", and \"Dropout\" are permitted before primary `match nd.opType with`",
						rel, op, i+1)
				}
				preMatchOpsSeen[op]++
				if preMatchOpsSeen[op] > 1 {
					return fmt.Errorf("%s: duplicate pre-match `nd.opType == %q` branch in decodeOnnxToHighGraph (line +%d)",
						rel, op, i+1)
				}
				s = stripPlainCmp(opTypeCmpFwdMaskRe, s)
			}
		} else if primaryStart >= 0 && i > primaryStart && (primaryCatchAll < 0 || i < primaryCatchAll) {
			s = stripPlainCmp(opTypeCmpFwdMaskRe, s)
			s = stripPlainCmp(opTypeCmpRevMaskRe, s)
		}
		// 3. Strip `match nd.opType with` only on audited match lines.
		if validMatchLines[i] {
			s = matchOpTypeStartRe.ReplaceAllString(s, " _match_ ")
		}
		// 4. Strip verified lowering calls and (strictly inside explicit primary match arms) legacy helpers.
		s = allowedNdOpTypeRe.ReplaceAllStringFunc(s, func(m string) string {
			if strings.HasPrefix(m, "lowerVerifiedUnaryOp?") || strings.HasPrefix(m, "lowerVerifiedUnaryOpWithAttrs?") ||
				strings.HasPrefix(m, "lowerVerifiedBinaryOp?") || strings.HasPrefix(m, "lowerVerifiedParamUnaryCoreOp?") ||
				strings.HasPrefix(m, "lowerVerifiedCompositeUnaryCoreOp?") || strings.HasPrefix(m, "lowerVerifiedHighUnaryOp?") ||
				strings.HasPrefix(m, "evalCompositeUnaryConstF64?") || strings.HasPrefix(m, "checkVerifiedPassthroughMode") ||
				strings.HasPrefix(m, "isVerifiedPassthroughOp") || strings.HasPrefix(m, "parsePassthroughOp?") ||
				strings.HasPrefix(m, "parseParamUnaryCoreOp?") || strings.HasPrefix(m, "parseHighUnaryOp?") ||
				strings.HasPrefix(m, "parseCompareOp?") || strings.HasPrefix(m, "lowerVerifiedCompareOp?") ||
				strings.HasPrefix(m, "parseLogicOp?") || strings.HasPrefix(m, "lowerVerifiedLogicOp?") ||
				strings.HasPrefix(m, "isVerifiedWhereOp") || strings.HasPrefix(m, "lowerVerifiedWhereOp?") ||
				strings.HasPrefix(m, "isVerifiedPReluOp") || strings.HasPrefix(m, "lowerVerifiedPReluOp?") ||
				strings.HasPrefix(m, "isVerifiedCastOp") || strings.HasPrefix(m, "lowerVerifiedCastRuntime?") ||
				strings.HasPrefix(m, "parseReduceOp?") || strings.HasPrefix(m, "lowerVerifiedReduceOp?") ||
				strings.HasPrefix(m, "isVerifiedSoftmaxOp") || strings.HasPrefix(m, "lowerVerifiedSoftmaxOp?") ||
				strings.HasPrefix(m, "isVerifiedLogSoftmaxOp") || strings.HasPrefix(m, "lowerVerifiedLogSoftmaxOp?") ||
				strings.HasPrefix(m, "parseArgExtremumOp?") || strings.HasPrefix(m, "validateArgExtremumAttrs?") ||
				strings.HasPrefix(m, "lowerVerifiedArgExtremumOp?") ||
				strings.HasPrefix(m, "isVerifiedConstantOp") || strings.HasPrefix(m, "extractVerifiedConstant?") ||
				strings.HasPrefix(m, "parseViewCoreOp?") || strings.HasPrefix(m, "parsePartitionOp?") ||
				strings.HasPrefix(m, "parseRepPadOp?") || strings.HasPrefix(m, "parseSpatialLayoutOp?") ||
				strings.HasPrefix(m, "parseConvOp?") || strings.HasPrefix(m, "parsePoolOp?") ||
				strings.HasPrefix(m, "parseLinearOp?") || strings.HasPrefix(m, "parseNormOp?") ||
				strings.HasPrefix(m, "isVerifiedGatherOp") || strings.HasPrefix(m, "isVerifiedDequantizeLinearOp") {
				return " _verified_ "
			}
			if primaryStart >= 0 && i > primaryStart && (primaryCatchAll < 0 || i < primaryCatchAll) {
				return " _legacy_helper_ "
			}
			return m
		})
		if rawOpTypeWordRe.MatchString(s) {
			return fmt.Errorf("%s: unaudited use of `opType` in decodeOnnxToHighGraph (line +%d): %q — dispatch must use verified lowering or audited `match nd.opType with`",
				rel, i+1, strings.TrimSpace(rawLines[i]))
		}
	}
	return nil
}

// isSimpleIdentChar reports whether r is a single-component Lean identifier character
// (excluding `.`, so qualified tokens like `Foo.throw` or `Vane.Frontend.VerifiedOp.lowerVerifiedUnaryOpWithAttrs?`
// still match standalone component names).
func isSimpleIdentChar(r rune) bool {
	return (r >= 'a' && r <= 'z') ||
		(r >= 'A' && r <= 'Z') ||
		(r >= '0' && r <= '9') ||
		r == '_' || r == '\'' || r == '!' || r == '?'
}

// countProtectedToken counts standalone occurrences of `name` in `seg` (checking non-identifier
// neighbors without treating `.` as part of the token, supporting trailing `?` / `!` on names
// like `lowerVerifiedUnaryOpWithAttrs?`).
func countProtectedToken(seg, name string) int {
	if name == "" {
		return 0
	}
	count := 0
	offset := 0
	for {
		idx := strings.Index(seg[offset:], name)
		if idx < 0 {
			return count
		}
		start := offset + idx
		end := start + len(name)
		leftOK := true
		if start > 0 {
			r, _ := utf8.DecodeLastRuneInString(seg[:start])
			leftOK = !isSimpleIdentChar(r)
		}
		rightOK := true
		if end < len(seg) {
			r, _ := utf8.DecodeRuneInString(seg[end:])
			rightOK = !isSimpleIdentChar(r)
		}
		if leftOK && rightOK {
			count++
		}
		offset = start + 1
	}
}

// containsProtectedToken returns true iff `seg` contains `name` as a standalone Lean identifier.
func containsProtectedToken(seg, name string) bool {
	return countProtectedToken(seg, name) > 0
}

// collapseMaskWhitespace collapses all whitespace/newlines in comment-/string-masked lines into
// single ASCII spaces. When stripQuotes is true, double-quote delimiters are also replaced with
// spaces so cross-line binder scanning cannot be disrupted by string boundaries.
func collapseMaskWhitespace(maskLines []string, stripQuotes bool) string {
	joined := strings.Join(maskLines, "\n")
	if stripQuotes {
		joined = strings.ReplaceAll(joined, `"`, " ")
	}
	return strings.Join(strings.Fields(joined), " ")
}

// matchArmPatternStopWordRe matches Lean keywords/tokens that cannot appear inside a match-arm
// pattern between `|` and `=>` (used to bound backward pattern scanning from `=>`).
var matchArmPatternStopWordRe = regexp.MustCompile(`\b(?:with|fun|let|do|then|else|return|pure|for|if)\b`)

// checkCrossLineMatchArmShadowing scans a whitespace-collapsed masked token stream (with quotes
// preserved so `s!"` is recognizable) and rejects any `| <pattern> =>` arm whose pattern binds
// a protected identifier (e.g. `| throw =>`, `| some throw =>`, `| (a, throw) =>`).
func checkCrossLineMatchArmShadowing(crossWithQuotes string, protected []string, rel string) error {
	offset := 0
	for {
		idx := strings.Index(crossWithQuotes[offset:], "=>")
		if idx < 0 {
			return nil
		}
		arrowPos := offset + idx
		// Walk backward from arrowPos to find the closest statement/clause boundary.
		// Start with a bounded lookback window and tighten using exact delimiters/keywords.
		stop := 0
		if arrowPos > 512 {
			stop = arrowPos - 512
		}
		prefix := crossWithQuotes[stop:arrowPos]
		cut := 0
		for _, delim := range []string{"=>", ":=", "←", ";", `s!"`} {
			if p := strings.LastIndex(prefix, delim); p >= 0 {
				if end := p + len(delim); end > cut {
					cut = end
				}
			}
		}
		for _, loc := range matchArmPatternStopWordRe.FindAllStringIndex(prefix, -1) {
			if loc[1] > cut {
				cut = loc[1]
			}
		}
		cand := prefix[cut:]
		// Locate the first standalone `|` (not `||`, not `|>`) in cand.
		firstPipe := -1
		for i := 0; i < len(cand); i++ {
			if cand[i] != '|' {
				continue
			}
			prevPipe := i > 0 && cand[i-1] == '|'
			nextPipeOrGt := i+1 < len(cand) && (cand[i+1] == '|' || cand[i+1] == '>')
			if !prevPipe && !nextPipeOrGt {
				firstPipe = i
				break
			}
		}
		if firstPipe >= 0 {
			pat := cand[firstPipe+1:]
			for _, name := range protected {
				if containsProtectedToken(pat, name) {
					return fmt.Errorf("%s: forbidden `match`-arm pattern shadowing `%s` in `| %s =>`", rel, name, strings.TrimSpace(pat))
				}
			}
		}
		offset = arrowPos + 2
	}
}

// checkThrowCallSites enforces across all of Lower.lean (outside comments/strings) that every
// standalone occurrence of `throw` is a direct string-literal error call (`throw s!"..."` or
// `throw "..."`), blocking any residual aliasing/binding/projection of `throw`.
func checkThrowCallSites(crossWithQuotes, rel string) error {
	offset := 0
	for {
		idx := strings.Index(crossWithQuotes[offset:], "throw")
		if idx < 0 {
			return nil
		}
		start := offset + idx
		end := start + len("throw")
		leftOK := true
		if start > 0 {
			r, _ := utf8.DecodeLastRuneInString(crossWithQuotes[:start])
			leftOK = !isSimpleIdentChar(r)
		}
		rightOK := true
		if end < len(crossWithQuotes) {
			r, _ := utf8.DecodeRuneInString(crossWithQuotes[end:])
			rightOK = !isSimpleIdentChar(r)
		}
		if leftOK && rightOK {
			after := crossWithQuotes[end:]
			if !throwFollowedByStrRe.MatchString(after) {
				snippet := strings.TrimSpace(after)
				if len(snippet) > 40 {
					snippet = snippet[:40]
				}
				return fmt.Errorf("%s: forbidden non-call or shadowed use of `throw` (must be `throw s!\"...\"` or `throw \"...\"`, near `throw %s`)", rel, snippet)
			}
		}
		offset = start + 1
	}
}

// auditImportsAndOpens pins the exact permitted `import` and `open` statements of an audited
// Lean file, rejecting any unauthorized `import`, unauthorized `open`, `hiding`, duplicate, or
// split-line continuation (`open ... in`, `open ... (`, etc.), and verifying all required
// imports and opens are present.
func auditImportsAndOpens(allRaw, allMask, allCode []string, allStartInStr []bool, allowedImports, allowedOpens map[string]bool, requiredImports, requiredOpens []string, rel string) error {
	crossCode := collapseMaskWhitespace(allCode, false)
	if hidingWordRe.MatchString(crossCode) {
		return fmt.Errorf("%s: forbidden `hiding` directive", rel)
	}
	seenImports := make(map[string]bool)
	seenOpens := make(map[string]bool)

	checkNextCmdLine := func(afterIdx int, kind string) error {
		for j := afterIdx + 1; j < len(allCode); j++ {
			if strings.TrimSpace(allCode[j]) == "" {
				continue
			}
			// v13 P1-1: Require the next non-empty code line after `import`/`open` to begin at
			// column 0 (no leading whitespace) with a recognized Lean top-level command keyword,
			// rejecting indented or bare-identifier continuations.
			if allStartInStr[j] || len(allCode[j]) == 0 || unicode.IsSpace(rune(allCode[j][0])) || !topLevelCmdStartRe.MatchString(allCode[j]) {
				return fmt.Errorf("%s:%d: forbidden multi-line `%s` continuation: %q", rel, j+1, kind, strings.TrimSpace(allRaw[j]))
			}
			break
		}
		return nil
	}

	for i, cline := range allCode {
		if strings.TrimSpace(cline) == "" {
			continue
		}
		isTopCol0 := !allStartInStr[i] && len(allMask[i]) > 0 && !unicode.IsSpace(rune(allMask[i][0]))
		norm := strings.Join(strings.Fields(allMask[i]), " ")

		if locs := importWordRe.FindAllStringIndex(cline, -1); len(locs) > 0 {
			if len(locs) > 1 || !isTopCol0 || !allowedImports[norm] {
				return fmt.Errorf("%s:%d: unauthorized `import` statement: %q", rel, i+1, strings.TrimSpace(allRaw[i]))
			}
			if seenImports[norm] {
				return fmt.Errorf("%s:%d: duplicate `import` statement: %q", rel, i+1, norm)
			}
			seenImports[norm] = true
			if err := checkNextCmdLine(i, "import"); err != nil {
				return err
			}
		}

		if locs := openWordRe.FindAllStringIndex(cline, -1); len(locs) > 0 {
			if len(locs) > 1 || !isTopCol0 || !allowedOpens[norm] {
				return fmt.Errorf("%s:%d: unauthorized `open` statement: %q", rel, i+1, strings.TrimSpace(allRaw[i]))
			}
			if seenOpens[norm] {
				return fmt.Errorf("%s:%d: duplicate `open` statement: %q", rel, i+1, norm)
			}
			seenOpens[norm] = true
			if err := checkNextCmdLine(i, "open"); err != nil {
				return err
			}
		}
	}

	for _, req := range requiredImports {
		if !seenImports[req] {
			return fmt.Errorf("%s: missing required import `%s`", rel, req)
		}
	}
	for _, req := range requiredOpens {
		if !seenOpens[req] {
			return fmt.Errorf("%s: missing required open `%s`", rel, req)
		}
	}
	return nil
}

// auditLowerShadowing enforces P0-1 + P0-3 + P0-6 across all of Vane/Frontend/Lower.lean:
//   - Forbids any `namespace` other than `namespace Vane.Frontend.Lower`.
//   - Forbids `renaming`, any `export` other than the single pinned `export Vane.IR (...)`,
//     and any `where` clause outside `structure`/`inductive`/`class ... where`.
//   - Slices `allStartInStr[i]` lines from `allCloseStrRune[i]+1` onward (and audits any
//     pre-quote `{...}` interpolation code) so post-quote code on multi-line string closing
//     lines is NEVER skipped.
//   - Runs declaration, `let`, `have`, `fun`, typed-binder, `for`, and `match`-arm `| ... =>`
//     shadowing checks BOTH per-line and on a cross-line whitespace-collapsed masked buffer.
//   - Restricts `decodeOnnxToHighGraph`, `lowerOnnx`, `compileOnnx`, `nodeNameOrOut`, and
//     `extractConstantNode` strictly to their single canonical top-level `def`.
//   - Restricts `lookupRuntime`, `materializeFloatConst`, and `getTy` to their single canonical
//     pre-loop `let` binding inside `decodeOnnxToHighGraph` (plus `PhaseDDecodeState.lookupRuntime`
//     for `lookupRuntime`).
func auditLowerShadowing(allRaw, allMask, allCode []string, allStartInStr []bool, allCloseStrRune []int, decodeStart, decodeEnd, forLoopAbsLine int, rel string) error {
	joinedCode := strings.Join(allCode, "\n")
	for _, m := range namespaceDeclRe.FindAllStringSubmatch(joinedCode, -1) {
		if m[1] != "Vane.Frontend.Lower" {
			return fmt.Errorf("%s: forbidden `namespace %s` declaration in Lower.lean (only `namespace Vane.Frontend.Lower` is permitted)", rel, m[1])
		}
	}

	crossCode := collapseMaskWhitespace(allCode, false)
	crossWithQuotes := collapseMaskWhitespace(allMask, false)

	if renamingWordRe.MatchString(crossCode) {
		return fmt.Errorf("%s: forbidden `renaming` directive in Lower.lean", rel)
	}
	exportCheck := crossCode
	if loc := canonicalLowerExportRe.FindStringIndex(exportCheck); loc != nil {
		exportCheck = exportCheck[:loc[0]] + " " + exportCheck[loc[1]:]
	}
	if exportWordRe.MatchString(exportCheck) {
		return fmt.Errorf("%s: forbidden `export` directive in Lower.lean (only the single pinned `export Vane.IR (...)` block is permitted)", rel)
	}

	neverBind := []string{
		"throw",
		"lowerVerifiedUnaryOpWithAttrs?",
		"lowerVerifiedUnaryOp?",
		"lowerVerifiedBinaryOp?",
		"lowerVerifiedParamUnaryCoreOp?",
		"lowerVerifiedCompositeUnaryCoreOp?",
		"lowerVerifiedHighUnaryOp?",
		"evalCompositeUnaryConstF64?",
		"isVerifiedPassthroughOp",
		"checkVerifiedPassthroughMode",
		"parsePassthroughOp?",
		"parseParamUnaryCoreOp?",
		"parseHighUnaryOp?",
		"parseCompareOp?",
		"lowerVerifiedCompareOp?",
		"parseLogicOp?",
		"lowerVerifiedLogicOp?",
		"isVerifiedWhereOp",
		"lowerVerifiedWhereOp?",
		"isVerifiedPReluOp",
		"lowerVerifiedPReluOp?",
		"isVerifiedCastOp",
		"classifyCastTarget?",
		"lowerVerifiedCastRuntime?",
		"isVerifiedConstantOp",
		"extractVerifiedConstant?",
		"parseViewCoreOp?",
		"parsePartitionOp?",
		"parseRepPadOp?",
		"parseSpatialLayoutOp?",
		"fromUTF8?",
		"readBinFile",
		"writeBinFile",
		"readFile",
	}
	singleTopDef := map[string]bool{
		"decodeOnnxToHighGraph": true,
		"lowerOnnx":             true,
		"compileOnnx":           true,
		"nodeNameOrOut":         true,
		"extractConstantNode":   true,
	}
	singlePreLoopLet := map[string]bool{
		"lookupRuntime":         true,
		"materializeFloatConst": true,
		"getTy":                 true,
	}
	allProtected := []string{
		"throw",
		"lowerVerifiedUnaryOpWithAttrs?",
		"lowerVerifiedUnaryOp?",
		"lowerVerifiedBinaryOp?",
		"lowerVerifiedParamUnaryCoreOp?",
		"lowerVerifiedCompositeUnaryCoreOp?",
		"lowerVerifiedHighUnaryOp?",
		"evalCompositeUnaryConstF64?",
		"isVerifiedPassthroughOp",
		"checkVerifiedPassthroughMode",
		"parsePassthroughOp?",
		"parseParamUnaryCoreOp?",
		"parseHighUnaryOp?",
		"parseCompareOp?",
		"lowerVerifiedCompareOp?",
		"parseLogicOp?",
		"lowerVerifiedLogicOp?",
		"isVerifiedWhereOp",
		"lowerVerifiedWhereOp?",
		"isVerifiedPReluOp",
		"lowerVerifiedPReluOp?",
		"isVerifiedCastOp",
		"classifyCastTarget?",
		"lowerVerifiedCastRuntime?",
		"isVerifiedConstantOp",
		"extractVerifiedConstant?",
		"parseViewCoreOp?",
		"parsePartitionOp?",
		"parseRepPadOp?",
		"parseSpatialLayoutOp?",
		"decodeOnnxToHighGraph",
		"lowerOnnx",
		"compileOnnx",
		"nodeNameOrOut",
		"extractConstantNode",
		"lookupRuntime",
		"materializeFloatConst",
		"getTy",
	}

	topDefCounts := make(map[string]int)
	preLoopLetCounts := make(map[string]int)

	for i, cline := range allCode {
		mline := allMask[i]
		var auditSegs []string
		isTopCol0 := false
		if allStartInStr[i] {
			cr := []rune(cline)
			if i < len(allCloseStrRune) && allCloseStrRune[i] >= 0 && allCloseStrRune[i] < len(cr) {
				if pre := string(cr[:allCloseStrRune[i]]); strings.TrimSpace(pre) != "" {
					auditSegs = append(auditSegs, pre)
				}
				if allCloseStrRune[i]+1 < len(cr) {
					if post := string(cr[allCloseStrRune[i]+1:]); strings.TrimSpace(post) != "" {
						auditSegs = append(auditSegs, post)
					}
				}
			} else if strings.TrimSpace(cline) != "" {
				auditSegs = append(auditSegs, cline)
			}
		} else if strings.TrimSpace(cline) != "" {
			isTopCol0 = len(mline) > 0 && !unicode.IsSpace(rune(mline[0]))
			auditSegs = append(auditSegs, cline)
		}
		if len(auditSegs) == 0 {
			continue
		}

		for _, seg := range auditSegs {
			// 0. Reject local `where` clauses (only top-level `structure`/`inductive`/`class ... where` is permitted).
			if whereWordRe.MatchString(seg) {
				if allStartInStr[i] || !isTopCol0 || !allowedTypeWhereLineRe.MatchString(mline) {
					return fmt.Errorf("%s:%d: forbidden `where` clause in Lower.lean (local `where` bindings are forbidden): %q", rel, i+1, strings.TrimSpace(allRaw[i]))
				}
			}

			// 1. Check all `def`/`abbrev`/`opaque`/`theorem`/`lemma`/etc. heads.
			for _, m := range anyDeclHeadRe.FindAllStringSubmatch(seg, -1) {
				fullName := m[1]
				if strings.Contains(fullName, "_root_.") || strings.HasPrefix(fullName, "_root_") {
					return fmt.Errorf("%s:%d: forbidden `_root_` declaration `%s`: %q", rel, i+1, fullName, strings.TrimSpace(allRaw[i]))
				}
				if lowerForbiddenDeclPrefixRe.MatchString(fullName) {
					return fmt.Errorf("%s:%d: forbidden Onnx-AST/root declaration `%s` in Lower.lean: %q", rel, i+1, fullName, strings.TrimSpace(allRaw[i]))
				}
				if stdlibShadowPrefixRe.MatchString(fullName) {
					return fmt.Errorf("%s:%d: forbidden core/stdlib shadowing declaration `%s`: %q", rel, i+1, fullName, strings.TrimSpace(allRaw[i]))
				}
				baseName := fullName
				if dot := strings.LastIndex(fullName, "."); dot >= 0 {
					baseName = fullName[dot+1:]
				}
				for _, bad := range neverBind {
					if baseName == bad || fullName == bad {
						return fmt.Errorf("%s:%d: forbidden declaration shadowing `%s`: %q", rel, i+1, bad, strings.TrimSpace(allRaw[i]))
					}
				}
				if singleTopDef[baseName] {
					if allStartInStr[i] || !isTopCol0 || fullName != baseName || !strings.Contains(mline, "def ") {
						return fmt.Errorf("%s:%d: forbidden non-canonical declaration shadowing `%s`: %q", rel, i+1, baseName, strings.TrimSpace(allRaw[i]))
					}
					topDefCounts[baseName]++
					if topDefCounts[baseName] > 1 {
						return fmt.Errorf("%s:%d: duplicate declaration of `%s`: %q", rel, i+1, baseName, strings.TrimSpace(allRaw[i]))
					}
				}
				if singlePreLoopLet[baseName] {
					if !(!allStartInStr[i] && isTopCol0 && fullName == "PhaseDDecodeState.lookupRuntime") {
						return fmt.Errorf("%s:%d: forbidden declaration shadowing `%s`: %q", rel, i+1, baseName, strings.TrimSpace(allRaw[i]))
					}
				}
			}

			// 2. Check all `let ... :=` / `let ... ←` LHS segments (including nested `(let ... := ...)`).
			for _, loc := range letKeywordRe.FindAllStringIndex(seg, -1) {
				rest := seg[loc[1]:]
				endIdx := len(rest)
				for _, sep := range []string{":=", "←", ";", "|"} {
					if idx := strings.Index(rest, sep); idx >= 0 && idx < endIdx {
						endIdx = idx
					}
				}
				lhs := rest[:endIdx]
				for _, name := range allProtected {
					if !containsProtectedToken(lhs, name) {
						continue
					}
					if singlePreLoopLet[name] {
						trimmed := strings.TrimSpace(mline)
						isCanonicalPreLoop := !allStartInStr[i] && i > decodeStart && i < decodeEnd && (forLoopAbsLine < 0 || i < forLoopAbsLine) &&
							strings.HasPrefix(trimmed, "let "+name+" := fun ")
						if !isCanonicalPreLoop {
							return fmt.Errorf("%s:%d: forbidden `let` shadowing of `%s`: %q", rel, i+1, name, strings.TrimSpace(allRaw[i]))
						}
						preLoopLetCounts[name]++
						if preLoopLetCounts[name] > 1 {
							return fmt.Errorf("%s:%d: duplicate `let %s` binding inside decodeOnnxToHighGraph", rel, i+1, name)
						}
						continue
					}
					return fmt.Errorf("%s:%d: forbidden `let` binding shadowing `%s`: %q", rel, i+1, name, strings.TrimSpace(allRaw[i]))
				}
			}

			// 2b. Check all `have ... :=` / `have ... ←` LHS segments.
			for _, loc := range haveKeywordRe.FindAllStringIndex(seg, -1) {
				rest := seg[loc[1]:]
				endIdx := len(rest)
				for _, sep := range []string{":=", "←", ";", "|"} {
					if idx := strings.Index(rest, sep); idx >= 0 && idx < endIdx {
						endIdx = idx
					}
				}
				lhs := rest[:endIdx]
				for _, name := range allProtected {
					if containsProtectedToken(lhs, name) {
						return fmt.Errorf("%s:%d: forbidden `have` binding shadowing `%s`: %q", rel, i+1, name, strings.TrimSpace(allRaw[i]))
					}
				}
			}

			// 3. Check all `fun ... =>` parameter lists.
			for _, loc := range funKeywordRe.FindAllStringIndex(seg, -1) {
				rest := seg[loc[1]:]
				endIdx := len(rest)
				if idx := strings.Index(rest, "=>"); idx >= 0 {
					endIdx = idx
				}
				params := rest[:endIdx]
				for _, name := range allProtected {
					if containsProtectedToken(params, name) {
						return fmt.Errorf("%s:%d: forbidden `fun` parameter shadowing `%s`: %q", rel, i+1, name, strings.TrimSpace(allRaw[i]))
					}
				}
			}

			// 4. Check all typed binders `(x : T)` / `{x : T}` / `[x : T]`.
			for _, m := range typedBinderRe.FindAllStringSubmatch(seg, -1) {
				for _, tok := range strings.Fields(m[1]) {
					for _, name := range allProtected {
						if tok == name {
							return fmt.Errorf("%s:%d: forbidden parameter binder shadowing `%s`: %q", rel, i+1, name, strings.TrimSpace(allRaw[i]))
						}
					}
				}
			}

			// 5. Check all `for <x> in` loop binders.
			for _, m := range forBinderRe.FindAllStringSubmatch(seg, -1) {
				for _, name := range allProtected {
					if m[1] == name {
						return fmt.Errorf("%s:%d: forbidden `for` loop binder shadowing `%s`: %q", rel, i+1, name, strings.TrimSpace(allRaw[i]))
					}
				}
			}
		}
	}

	// Cross-line binder checks on whitespace-collapsed masked buffer (`crossCode`) so newline
	// splits between keywords and identifiers (`let\n throw :=`, `def\n throw`, `fun\n throw =>`,
	// `have\n throw :=`, `(\n throw : ...)`, `for\n (a, throw) in`, `|\n throw =>`) fail closed.
	crossTopDefCounts := make(map[string]int)
	for _, m := range anyDeclHeadRe.FindAllStringSubmatch(crossCode, -1) {
		fullName := m[1]
		if strings.Contains(fullName, "_root_.") || strings.HasPrefix(fullName, "_root_") {
			return fmt.Errorf("%s: forbidden cross-line `_root_` declaration `%s`", rel, fullName)
		}
		if lowerForbiddenDeclPrefixRe.MatchString(fullName) {
			return fmt.Errorf("%s: forbidden cross-line Onnx-AST/root declaration `%s` in Lower.lean", rel, fullName)
		}
		if stdlibShadowPrefixRe.MatchString(fullName) {
			return fmt.Errorf("%s: forbidden cross-line core/stdlib shadowing declaration `%s`", rel, fullName)
		}
		baseName := fullName
		if dot := strings.LastIndex(fullName, "."); dot >= 0 {
			baseName = fullName[dot+1:]
		}
		for _, bad := range neverBind {
			if baseName == bad || fullName == bad {
				return fmt.Errorf("%s: forbidden cross-line declaration shadowing `%s`", rel, bad)
			}
		}
		if singleTopDef[baseName] {
			if fullName != baseName {
				return fmt.Errorf("%s: forbidden qualified declaration shadowing `%s` (%q)", rel, baseName, fullName)
			}
			crossTopDefCounts[baseName]++
		}
		if singlePreLoopLet[baseName] && fullName != "PhaseDDecodeState.lookupRuntime" {
			return fmt.Errorf("%s: forbidden cross-line declaration shadowing `%s` (%q)", rel, baseName, fullName)
		}
	}
	for name, cnt := range crossTopDefCounts {
		if cnt != topDefCounts[name] {
			return fmt.Errorf("%s: forbidden cross-line or non-canonical declaration of `%s`", rel, name)
		}
	}

	crossPreLoopLetCounts := make(map[string]int)
	for _, loc := range letKeywordRe.FindAllStringIndex(crossCode, -1) {
		rest := crossCode[loc[1]:]
		endIdx := len(rest)
		for _, sep := range []string{":=", "←", ";", "|"} {
			if idx := strings.Index(rest, sep); idx >= 0 && idx < endIdx {
				endIdx = idx
			}
		}
		lhs := rest[:endIdx]
		for _, name := range allProtected {
			if !containsProtectedToken(lhs, name) {
				continue
			}
			if singlePreLoopLet[name] {
				crossPreLoopLetCounts[name]++
				continue
			}
			return fmt.Errorf("%s: forbidden cross-line `let` binding shadowing `%s`", rel, name)
		}
	}
	for name, cnt := range crossPreLoopLetCounts {
		if cnt != preLoopLetCounts[name] {
			return fmt.Errorf("%s: forbidden cross-line `let` shadowing of `%s`", rel, name)
		}
	}

	for _, loc := range haveKeywordRe.FindAllStringIndex(crossCode, -1) {
		rest := crossCode[loc[1]:]
		endIdx := len(rest)
		for _, sep := range []string{":=", "←", ";", "|"} {
			if idx := strings.Index(rest, sep); idx >= 0 && idx < endIdx {
				endIdx = idx
			}
		}
		lhs := rest[:endIdx]
		for _, name := range allProtected {
			if containsProtectedToken(lhs, name) {
				return fmt.Errorf("%s: forbidden cross-line `have` binding shadowing `%s`", rel, name)
			}
		}
	}

	for _, loc := range funKeywordRe.FindAllStringIndex(crossCode, -1) {
		rest := crossCode[loc[1]:]
		endIdx := len(rest)
		if idx := strings.Index(rest, "=>"); idx >= 0 {
			endIdx = idx
		}
		params := rest[:endIdx]
		for _, name := range allProtected {
			if containsProtectedToken(params, name) {
				return fmt.Errorf("%s: forbidden cross-line `fun` parameter shadowing `%s`", rel, name)
			}
		}
	}

	for _, m := range typedBinderRe.FindAllStringSubmatch(crossCode, -1) {
		for _, tok := range strings.Fields(m[1]) {
			for _, name := range allProtected {
				if tok == name {
					return fmt.Errorf("%s: forbidden cross-line parameter binder shadowing `%s`", rel, name)
				}
			}
		}
	}

	for _, loc := range forKeywordRe.FindAllStringIndex(crossCode, -1) {
		rest := crossCode[loc[1]:]
		inLoc := inKeywordRe.FindStringIndex(rest)
		if inLoc == nil {
			continue
		}
		binderSeg := rest[:inLoc[0]]
		if strings.ContainsAny(binderSeg, ";") || strings.Contains(binderSeg, ":=") || strings.Contains(binderSeg, "←") {
			continue
		}
		for _, name := range allProtected {
			if containsProtectedToken(binderSeg, name) {
				return fmt.Errorf("%s: forbidden cross-line `for` loop binder shadowing `%s`", rel, name)
			}
		}
	}

	if err := checkCrossLineMatchArmShadowing(crossWithQuotes, allProtected, rel); err != nil {
		return err
	}
	if err := checkThrowCallSites(crossWithQuotes, rel); err != nil {
		return err
	}
	return nil
}

// auditProtectedSymbolOccurrences enforces a strict occurrence allowlist across ALL of
// Vane/Frontend/Lower.lean (outside comments/strings, including post-quote and interpolated
// segments on multi-line string lines) for:
//   - `lowerVerifiedUnaryOpWithAttrs?` (at most 1 canonical dispatch line in decodeOnnxToHighGraph)
//   - `lowerVerifiedBinaryOp?`         (at most 1 canonical dispatch line in decodeOnnxToHighGraph)
//   - `lowerVerifiedUnaryOp?`          (0 occurrences allowed)
//   - `nodeNameOrOut`                  (pinned top-level def header + canonical call site in decodeOnnxToHighGraph)
//   - `decodeOnnxToHighGraph`          (pinned top-level def header + canonical call site in lowerOnnx)
//   - `lowerOnnx`                      (pinned top-level def header + canonical call site in compileOnnx)
//   - `compileOnnx`                    (pinned top-level def header only)
func auditProtectedSymbolOccurrences(allRaw, allMask []string, allStartInStr []bool, decodeStart, primaryStartAbs int, rel string) error {
	isUnitDecode := decodeFnHeaderUnitRe.MatchString(strings.Join(strings.Fields(allMask[decodeStart]), " "))

	// Locate top-level ranges of `lowerOnnx` and `compileOnnx` (if present).
	lowerStart, lowerEnd := -1, -1
	compileStart, compileEnd := -1, -1
	for i := 0; i < len(allMask); i++ {
		if allStartInStr[i] || len(allMask[i]) == 0 || unicode.IsSpace(rune(allMask[i][0])) || !topLevelDeclRe.MatchString(allMask[i]) {
			continue
		}
		nm := topLevelDeclNameRe.FindStringSubmatch(allMask[i])
		if nm == nil {
			continue
		}
		declEnd := len(allMask)
		for j := i + 1; j < len(allMask); j++ {
			if !allStartInStr[j] && len(allMask[j]) > 0 && !unicode.IsSpace(rune(allMask[j][0])) && topLevelDeclRe.MatchString(allMask[j]) {
				declEnd = j
				break
			}
		}
		switch nm[1] {
		case "lowerOnnx":
			lowerStart, lowerEnd = i, declEnd
		case "compileOnnx":
			compileStart, compileEnd = i, declEnd
		}
	}

	counts := make(map[string]int)
	const (
		canonUnaryDispatch  = `if let some cop := (← (lowerVerifiedUnaryOpWithAttrs? nd.opType nd.attributes).mapError fun e => s!"{ctx}: {e}") then`
		unitUnaryDispatch   = `else if let some _ := lowerVerifiedUnaryOpWithAttrs? nd.opType nd.attributes then ()`
		canonBinaryDispatch = `else if let some bop := lowerVerifiedBinaryOp? nd.opType then`
		unitBinaryDispatch  = `else if let some _ := lowerVerifiedBinaryOp? nd.opType then ()`
		canonNodeNameDefHdr = `private def nodeNameOrOut (nd : OnnxNode) (idx : Nat) : String :=`
		canonNodeNameCall   = `let lbl := nodeNameOrOut nd idx`
		canonDecodeCall     = `let (highGraph, decodeElided, sfUsed) ← decodeOnnxToHighGraph model opts`
		canonLowerOnnxCall  = `let lowered ← lowerOnnx model opts`
	)

	for i, mline := range allMask {
		rtrim := strings.TrimSpace(allRaw[i])
		mtrim := strings.TrimSpace(mline)
		mnorm := strings.Join(strings.Fields(mline), " ")
		isTopCol0 := !allStartInStr[i] && len(mline) > 0 && !unicode.IsSpace(rune(mline[0]))

		if c := countProtectedToken(mline, "lowerVerifiedUnaryOpWithAttrs?"); c > 0 {
			counts["lowerVerifiedUnaryOpWithAttrs?"] += c
			okLine := !allStartInStr[i] && c == 1 && i > decodeStart && i < primaryStartAbs &&
				(rtrim == canonUnaryDispatch || (isUnitDecode && rtrim == unitUnaryDispatch))
			if !okLine || counts["lowerVerifiedUnaryOpWithAttrs?"] > 1 {
				return fmt.Errorf("%s:%d: unauthorized occurrence of `lowerVerifiedUnaryOpWithAttrs?` (only the single canonical dispatch site in decodeOnnxToHighGraph is permitted): %q", rel, i+1, rtrim)
			}
		}

		if c := countProtectedToken(mline, "lowerVerifiedBinaryOp?"); c > 0 {
			counts["lowerVerifiedBinaryOp?"] += c
			okLine := !allStartInStr[i] && c == 1 && i > decodeStart && i < primaryStartAbs &&
				(rtrim == canonBinaryDispatch || (isUnitDecode && rtrim == unitBinaryDispatch))
			if !okLine || counts["lowerVerifiedBinaryOp?"] > 1 {
				return fmt.Errorf("%s:%d: unauthorized occurrence of `lowerVerifiedBinaryOp?` (only the single canonical dispatch site in decodeOnnxToHighGraph is permitted): %q", rel, i+1, rtrim)
			}
		}

		if c := countProtectedToken(mline, "lowerVerifiedUnaryOp?"); c > 0 {
			return fmt.Errorf("%s:%d: unauthorized occurrence of `lowerVerifiedUnaryOp?` in Lower.lean (0 occurrences permitted; use `lowerVerifiedUnaryOpWithAttrs?`): %q", rel, i+1, rtrim)
		}

		if c := countProtectedToken(mline, "nodeNameOrOut"); c > 0 {
			isDef := isTopCol0 && c == 1 && mnorm == canonNodeNameDefHdr
			isCall := !allStartInStr[i] && c == 1 && i > decodeStart && i < primaryStartAbs && mtrim == canonNodeNameCall
			if isDef {
				counts["nodeNameOrOut.def"]++
				if counts["nodeNameOrOut.def"] > 1 {
					return fmt.Errorf("%s:%d: duplicate `nodeNameOrOut` definition", rel, i+1)
				}
			} else if isCall {
				counts["nodeNameOrOut.call"]++
				if counts["nodeNameOrOut.call"] > 1 {
					return fmt.Errorf("%s:%d: duplicate `nodeNameOrOut` call site in decodeOnnxToHighGraph", rel, i+1)
				}
			} else {
				return fmt.Errorf("%s:%d: unauthorized occurrence of `nodeNameOrOut` in Lower.lean: %q", rel, i+1, rtrim)
			}
		}

		if c := countProtectedToken(mline, "decodeOnnxToHighGraph"); c > 0 {
			isDef := isTopCol0 && c == 1 && i == decodeStart
			isCall := !allStartInStr[i] && c == 1 && lowerStart >= 0 && i > lowerStart && i < lowerEnd && mtrim == canonDecodeCall
			if isDef {
				counts["decodeOnnxToHighGraph.def"]++
			} else if isCall {
				counts["decodeOnnxToHighGraph.call"]++
				if counts["decodeOnnxToHighGraph.call"] > 1 {
					return fmt.Errorf("%s:%d: duplicate `decodeOnnxToHighGraph` call site in `lowerOnnx`", rel, i+1)
				}
			} else {
				return fmt.Errorf("%s:%d: unauthorized occurrence of `decodeOnnxToHighGraph` in Lower.lean: %q", rel, i+1, rtrim)
			}
		}

		if c := countProtectedToken(mline, "lowerOnnx"); c > 0 {
			isDef := isTopCol0 && c == 1 && i == lowerStart && (lowerOnnxHeaderFullRe.MatchString(mnorm) || lowerOnnxHeaderUnitRe.MatchString(mnorm))
			isCall := !allStartInStr[i] && c == 1 && compileStart >= 0 && i > compileStart && i < compileEnd && mtrim == canonLowerOnnxCall
			if isDef {
				counts["lowerOnnx.def"]++
			} else if isCall {
				counts["lowerOnnx.call"]++
				if counts["lowerOnnx.call"] > 1 {
					return fmt.Errorf("%s:%d: duplicate `lowerOnnx` call site in `compileOnnx`", rel, i+1)
				}
			} else {
				return fmt.Errorf("%s:%d: unauthorized occurrence of `lowerOnnx` in Lower.lean: %q", rel, i+1, rtrim)
			}
		}

		if c := countProtectedToken(mline, "compileOnnx"); c > 0 {
			isDef := isTopCol0 && c == 1 && i == compileStart && compileOnnxHeaderFullRe.MatchString(mnorm)
			if isDef {
				counts["compileOnnx.def"]++
			} else {
				return fmt.Errorf("%s:%d: unauthorized occurrence of `compileOnnx` in Lower.lean: %q", rel, i+1, rtrim)
			}
		}
	}
	return nil
}

// auditPreMatchNodeUses implements Layer A defense inside decodeOnnxToHighGraph:
//  1. Validates the exact line-0 signature of `decodeOnnxToHighGraph` (blocking default-parameter
//     aliasing like `(m : OnnxModel := model)`).
//  2. Forbids `try` and `catch` anywhere inside `decodeOnnxToHighGraph` (blocking `try match ...
//     catch e => ...` error-string side-channel dispatch).
//  3. Across all of `decodeOnnxToHighGraph`, bans `.graph` outside `let g := model.graph`, bans
//     `.nodes` outside the 3 exact `g.nodes` lines (and `st'.nodes` strictly inside legacy primary
//     match arms), and restricts `model` and `g` to audited read-only header/loop/Dropout uses.
//  4. Strictly BEFORE the primary `match nd.opType with` AND on ALL lines `i >= primaryCatchAll`:
//     - restricts `nd` ONLY to `let nd := g.nodes[idx]!`, `let lbl := nodeNameOrOut nd idx`,
//     `let cs ← extractConstantNode nd` (strictly inside `if nd.opType == "Constant" then`),
//     and direct field/method accesses on `nd`;
//     - restricts `ctx` ONLY to `let ctx := s!"node '{lbl}' ({nd.opType})"`, `{ctx}` inside
//     anchored `throw s!"..."` or `.mapError fun e => s!"{ctx}: {e}"`, pre-loop helper parameter
//     declarations `(ctx : String)`, and trailing `ctx` arg to `lookupRuntime` /
//     `materializeFloatConst` / `getTy`;
//     - restricts `lbl` ONLY to `let lbl := nodeNameOrOut nd idx`,
//     `let ctx := s!"node '{lbl}' ({nd.opType})"`, and `name := lbl`.
func auditPreMatchNodeUses(fnRaw, fnMask, fnCode []string, fnStartInStr []bool, primaryStart, primaryCatchAll int, rel string) (int, error) {
	if len(fnMask) == 0 {
		return -1, fmt.Errorf("%s: empty decodeOnnxToHighGraph body", rel)
	}
	// P0-3: Validate exact decodeOnnxToHighGraph signature line 0 (reject parameter aliasing).
	hdr0 := strings.Join(strings.Fields(fnMask[0]), " ")
	isUnitDecode := decodeFnHeaderUnitRe.MatchString(hdr0)
	if !decodeFnHeaderFullRe.MatchString(hdr0) && !isUnitDecode {
		return -1, fmt.Errorf("%s: unexpected decodeOnnxToHighGraph header signature %q (extra parameters or aliases are forbidden)", rel, strings.TrimSpace(fnRaw[0]))
	}

	joinedMask := strings.Join(fnMask, "\n")
	// P0-2: Forbid try/catch anywhere inside decodeOnnxToHighGraph.
	if tryOrCatchWordRe.MatchString(joinedMask) {
		for i, mline := range fnMask {
			if tryOrCatchWordRe.MatchString(mline) {
				return -1, fmt.Errorf("%s: forbidden `try`/`catch` inside decodeOnnxToHighGraph (line +%d): %q",
					rel, i+1, strings.TrimSpace(fnRaw[i]))
			}
		}
	}
	if modelGraphNodesRe.MatchString(joinedMask) {
		return -1, fmt.Errorf("%s: forbidden direct graph/node constructor or projection (`model.graph.nodes` / `OnnxGraph.nodes` / `OnnxModel.graph` / `.mk`) inside decodeOnnxToHighGraph", rel)
	}
	if modelOrGPosProjRe.MatchString(joinedMask) {
		return -1, fmt.Errorf("%s: forbidden positional projection on `model`/`g` inside decodeOnnxToHighGraph", rel)
	}
	if modelOrGDestructRe.MatchString(joinedMask) {
		return -1, fmt.Errorf("%s: forbidden destructuring of `model`/`g` inside decodeOnnxToHighGraph", rel)
	}

	letGCount := 0
	forLoopLine := -1
	ndBindLine := -1

	for i, maskLine := range fnMask {
		trimmed := strings.TrimSpace(maskLine)
		if i > 0 && modelWordRe.MatchString(maskLine) {
			if trimmed == "let g := model.graph" {
				letGCount++
				if letGCount > 1 {
					return -1, fmt.Errorf("%s: duplicate `let g := model.graph` inside decodeOnnxToHighGraph (line +%d)", rel, i+1)
				}
			} else {
				s := modelAllowedFieldRe.ReplaceAllString(maskLine, " _model_field_ ")
				if modelWordRe.MatchString(s) {
					return -1, fmt.Errorf("%s: unaudited use of `model` inside decodeOnnxToHighGraph (line +%d): %q",
						rel, i+1, strings.TrimSpace(fnRaw[i]))
				}
			}
		}

		// P0-3: Ban any `.graph` projection outside `let g := model.graph`.
		if dotGraphRe.MatchString(maskLine) && trimmed != "let g := model.graph" {
			return -1, fmt.Errorf("%s: forbidden `.graph` projection inside decodeOnnxToHighGraph (line +%d): %q",
				rel, i+1, strings.TrimSpace(fnRaw[i]))
		}

		isAllowedGNodesLine := false
		if gNodesRe.MatchString(maskLine) {
			switch trimmed {
			case "for idx in [:g.nodes.size] do":
				if i >= primaryStart {
					return -1, fmt.Errorf("%s: `for idx in [:g.nodes.size] do` must precede primary `match nd.opType with` (line +%d)", rel, i+1)
				}
				if forLoopLine >= 0 {
					return -1, fmt.Errorf("%s: duplicate `for idx in [:g.nodes.size] do` inside decodeOnnxToHighGraph (line +%d)", rel, i+1)
				}
				forLoopLine = i
				isAllowedGNodesLine = true
			case "let nd := g.nodes[idx]!":
				if i >= primaryStart {
					return -1, fmt.Errorf("%s: `let nd := g.nodes[idx]!` must precede primary `match nd.opType with` (line +%d)", rel, i+1)
				}
				if ndBindLine >= 0 {
					return -1, fmt.Errorf("%s: duplicate `let nd := g.nodes[idx]!` inside decodeOnnxToHighGraph (line +%d)", rel, i+1)
				}
				ndBindLine = i
				isAllowedGNodesLine = true
			case "let consumedByNode := g.nodes.any fun dnd => dnd.inputs.contains maskName":
				if i >= primaryStart {
					return -1, fmt.Errorf("%s: `g.nodes.any` mask check must precede primary `match nd.opType with` (line +%d)", rel, i+1)
				}
				isAllowedGNodesLine = true
			default:
				return -1, fmt.Errorf("%s: unaudited use of `g.nodes` inside decodeOnnxToHighGraph (line +%d): %q",
					rel, i+1, strings.TrimSpace(fnRaw[i]))
			}
		}

		// P0-3: Ban any other `.nodes` projection outside the 3 exact `g.nodes` lines (and
		// `st'.nodes` strictly inside explicit legacy arms of the primary match).
		if dotNodesRe.MatchString(maskLine) && !isAllowedGNodesLine {
			s := maskLine
			if primaryStart >= 0 && i > primaryStart && (primaryCatchAll < 0 || i < primaryCatchAll) {
				s = stPrimeNodesRe.ReplaceAllString(s, " _st_nodes_ ")
			}
			if dotNodesRe.MatchString(s) {
				return -1, fmt.Errorf("%s: forbidden `.nodes` projection inside decodeOnnxToHighGraph (line +%d): %q",
					rel, i+1, strings.TrimSpace(fnRaw[i]))
			}
		}

		if gWordRe.MatchString(maskLine) && !isAllowedGNodesLine && trimmed != "let g := model.graph" {
			s := gAllowedFieldRe.ReplaceAllString(maskLine, " _g_field_ ")
			if gWordRe.MatchString(s) {
				return -1, fmt.Errorf("%s: unaudited use of `g` inside decodeOnnxToHighGraph (line +%d): %q",
					rel, i+1, strings.TrimSpace(fnRaw[i]))
			}
		}
	}

	loopStart := 0
	if forLoopLine >= 0 {
		loopStart = forLoopLine
	}

	ctxHelperForbiddenArgWords := map[string]bool{
		"fun": true, "do": true, "if": true, "then": true, "else": true,
		"match": true, "with": true, "let": true, "in": true, "by": true,
		"where": true, "try": true, "catch": true, "return": true, "pure": true,
		"have": true, "for": true, "ctx": true,
	}
	isAllowedCtxTrailingHelper := func(s string) bool {
		m := ctxTrailingHelperRe.FindStringSubmatch(s)
		if m == nil {
			return false
		}
		for _, tok := range strings.Fields(m[1]) {
			base := tok
			if idx := strings.IndexByte(base, '['); idx >= 0 {
				base = base[:idx]
			}
			if ctxHelperForbiddenArgWords[base] {
				return false
			}
		}
		return true
	}

	// Audit `ctx` and `lbl` across BOTH `[0, primaryStart)` and `[primaryCatchAll, len(fnMask))`,
	// and audit `nd` across BOTH `[loopStart, primaryStart)` and `[primaryCatchAll, len(fnMask))`.
	auditSideChannelsLine := func(i int, allowCtxParam bool) error {
		trimmed := strings.TrimSpace(fnMask[i])
		rawTrim := strings.TrimSpace(fnRaw[i])

		// P0-1 + P0-4 + v10 P0-2: Strict `ctx` audit with atomic-operand `ctxTrailingHelperRe`
		// and `ctxParamDeclRe` strictly restricted to the 3 canonical helper signature lines before `=>`.
		if ctxWordRe.MatchString(fnMask[i]) {
			if rawTrim != `let ctx := s!"node '{lbl}' ({nd.opType})"` {
				s := stripAllowedThrowInterp(fnMask[i], "{ctx}")
				s = ctxVerifiedMapErrorRe.ReplaceAllString(s, " _verified_map_err_ ")
				if allowCtxParam {
					if arrowIdx := strings.Index(fnCode[i], "=>"); arrowIdx >= 0 && s == fnMask[i] {
						s = ctxParamDeclRe.ReplaceAllString(s[:arrowIdx], " _ctx_param_ ") + s[arrowIdx:]
					} else if arrowIdx := strings.Index(s, "=>"); arrowIdx >= 0 && !strings.Contains(s[:arrowIdx], `"`) {
						s = ctxParamDeclRe.ReplaceAllString(s[:arrowIdx], " _ctx_param_ ") + s[arrowIdx:]
					} else {
						s = ctxParamDeclRe.ReplaceAllString(s, " _ctx_param_ ")
					}
				}
				if isAllowedCtxTrailingHelper(s) {
					idx := strings.LastIndex(s, "ctx")
					if idx >= 0 {
						s = s[:idx] + " _ctx_arg_ " + s[idx+3:]
					}
				}
				if ctxWordRe.MatchString(s) {
					return fmt.Errorf("%s: unaudited use of `ctx` outside legacy match arms in decodeOnnxToHighGraph (line +%d): %q — `ctx` may only be bound as diagnostic context, formatted in `throw s!\"...\"`/verified `.mapError`, or passed as trailing arg to `lookupRuntime`/`materializeFloatConst`/`getTy`",
						rel, i+1, rawTrim)
				}
			}
		}

		// P0-4 + P0-5 + v10 P2-1: Strict `lbl` audit with anchored struct-field `lblNameFieldRe`
		// immediately preceded (ignoring blank lines) by `nodes := nodes.push {`.
		if lblWordRe.MatchString(fnMask[i]) {
			prevNonEmpty := ""
			for p := i - 1; p >= 0; p-- {
				if t := strings.TrimSpace(fnMask[p]); t != "" {
					prevNonEmpty = t
					break
				}
			}
			isPushedNodeName := lblNameFieldRe.MatchString(fnMask[i]) && prevNonEmpty == "nodes := nodes.push {"
			isEmitTypedCoreStepsCall := trimmed == canonicalEmitTypedCoreStepsCall
			isEmitWave6NodeStepsCall := trimmed == canonicalEmitWave6NodeStepsCall
			if trimmed != "let lbl := nodeNameOrOut nd idx" &&
				rawTrim != `let ctx := s!"node '{lbl}' ({nd.opType})"` &&
				!isPushedNodeName &&
				!isEmitTypedCoreStepsCall &&
				!isEmitWave6NodeStepsCall {
				return fmt.Errorf("%s: unaudited use of `lbl` outside legacy match arms in decodeOnnxToHighGraph (line +%d): %q — `lbl` may only be bound via `nodeNameOrOut nd idx`, formatted into `ctx`, assigned as a `name := lbl` field inside `nodes := nodes.push {`, or passed to pinned `emitTypedCoreSteps`/`emitWave6NodeSteps`",
					rel, i+1, rawTrim)
			}
		}
		return nil
	}

	inHelperSig := false
	helperSigSeen := make(map[string]bool)
	helperStartLines := make(map[string]int)
	for i := 0; i < loopStart; i++ {
		if !fnStartInStr[i] {
			if m := ctxHelperSigStartRe.FindStringSubmatch(fnMask[i]); m != nil {
				hName := m[1]
				if helperSigSeen[hName] {
					return -1, fmt.Errorf("%s: duplicate pre-loop helper `let %s` inside decodeOnnxToHighGraph (line +%d)", rel, hName, i+1)
				}
				helperSigSeen[hName] = true
				helperStartLines[hName] = i
				inHelperSig = true
			}
		}
		allowCtxParam := inHelperSig
		if err := auditSideChannelsLine(i, allowCtxParam); err != nil {
			return -1, err
		}
		if inHelperSig && strings.Contains(fnCode[i], "=>") {
			inHelperSig = false
		}
	}

	// v11 P0-1: Pin the exact canonical normalized bodies of the 3 pre-loop helper definitions
	// (`getTy`, `materializeFloatConst`, `lookupRuntime`) in `[0, loopStart)`, blocking
	// parameter-rename (`(ctx : String)` -> `(c : String)`) or branch-injection bypasses.
	canonicalPreLoopHelpers := []struct {
		name string
		body string
	}{
		{"getTy", canonicalGetTy},
		{"materializeFloatConst", canonicalMaterializeFloatConst},
		{"lookupRuntime", canonicalLookupRuntime},
	}
	for _, h := range canonicalPreLoopHelpers {
		hStart, ok := helperStartLines[h.name]
		if !ok {
			if !isUnitDecode {
				return -1, fmt.Errorf("%s: missing canonical pre-loop helper `let %s` in decodeOnnxToHighGraph", rel, h.name)
			}
			continue
		}
		hCol := leadingSpaces(fnMask[hStart])
		hEnd := loopStart
		for j := hStart + 1; j < loopStart; j++ {
			if fnStartInStr[j] || strings.TrimSpace(fnMask[j]) == "" {
				continue
			}
			if leadingSpaces(fnMask[j]) <= hCol {
				hEnd = j
				break
			}
		}
		norm := strings.Join(strings.Fields(strings.Join(fnRaw[hStart:hEnd], "\n")), " ")
		if norm != h.body {
			return -1, fmt.Errorf("%s: pre-loop helper `%s` (line +%d) does not match pinned canonical definition (got %q)", rel, h.name, hStart+1, norm)
		}
	}

	inConstantBranch := false
	constIfCol := -1
	for i := loopStart; i < primaryStart; i++ {
		trimmed := strings.TrimSpace(fnMask[i])
		rawTrim := strings.TrimSpace(fnRaw[i])
		if trimmed != "" {
			col := leadingSpaces(fnMask[i])
			if inConstantBranch && col <= constIfCol {
				inConstantBranch = false
			}
			if constBranchHeaderRe.MatchString(rawTrim) {
				inConstantBranch = true
				constIfCol = col
			}
		}
		if err := auditSideChannelsLine(i, false); err != nil {
			return -1, err
		}
		if !ndWordRe.MatchString(fnMask[i]) {
			continue
		}
		if trimmed == "let nd := g.nodes[idx]!" || trimmed == "let lbl := nodeNameOrOut nd idx" {
			continue
		}
		if trimmed == "let cs ← extractConstantNode nd" {
			if !inConstantBranch {
				return -1, fmt.Errorf("%s: `extractConstantNode nd` is only permitted inside `if nd.opType == \"Constant\" then` (line +%d)",
					rel, i+1)
			}
			continue
		}
		s := ndDirectFieldRe.ReplaceAllString(fnMask[i], " _nd_field_ $1")
		if ndWordRe.MatchString(s) {
			return -1, fmt.Errorf("%s: unaudited use of `nd` before primary `match nd.opType with` in decodeOnnxToHighGraph (line +%d): %q — passing `nd` to helpers or aliasing `nd` is forbidden",
				rel, i+1, rawTrim)
		}
	}

	// P0-2: Also audit ALL lines `i >= primaryCatchAll` (catch-all arm and post-match lines).
	if primaryCatchAll >= 0 {
		for i := primaryCatchAll; i < len(fnMask); i++ {
			if err := auditSideChannelsLine(i, false); err != nil {
				return -1, err
			}
			if ndWordRe.MatchString(fnMask[i]) {
				s := ndDirectFieldRe.ReplaceAllString(fnMask[i], " _nd_field_ $1")
				if ndWordRe.MatchString(s) {
					return -1, fmt.Errorf("%s: unaudited use of `nd` at/after primary catch-all arm in decodeOnnxToHighGraph (line +%d): %q",
						rel, i+1, strings.TrimSpace(fnRaw[i]))
				}
			}
		}
	}
	return forLoopLine, nil
}

// auditLowerOutsideDecode implements Layer B defense across all of Vane/Frontend/Lower.lean
// outside decodeOnnxToHighGraph:
//  1. Rejects constructor/struct destructuring (`OnnxNode.mk`, `OnnxGraph.mk`, `OnnxModel.mk`,
//     `{ opType := ... }`, `⟨...⟩` in any decl mentioning `OnnxNode`/`OnnxGraph`/`OnnxModel`)
//     and positional field projections across ALL binder forms (`(...)`, `{...}`, `[...]`,
//     equation/lambda `.2`/`.4`/etc.).
//  2. Enforces a strict allowlist on EVERY `\bopType\b` occurrence outside decodeOnnxToHighGraph
//     (blocking aliasing `let tag := n.opType`, multi-line `n.opType\n == ...`, parenthesized
//     `match (n.opType) with`, and any `opType` reference in `extractConstantNode`), while
//     extracting every matched literal into `outsideOps` to check against `legacy-onnx-ops.txt`.
//  3. Audits `lowerOnnx` / `compileOnnx` (and bans any other `OnnxModel`/`OnnxGraph` helper in
//     `Lower.lean`) so `model` cannot be preprocessed before `decodeOnnxToHighGraph model opts`.
func auditLowerOutsideDecode(allRaw, allMask, allCode []string, allStartInStr []bool, startLine, endLine int, rel string) ([]string, error) {
	joinedCode := strings.Join(allCode, "\n")
	if onnxEliminatorRe.MatchString(joinedCode) {
		return nil, fmt.Errorf("%s: forbidden `OnnxNode`/`OnnxGraph`/`OnnxModel` constructor/eliminator destructuring in Lower.lean", rel)
	}
	if structOpTypeDestructRe.MatchString(joinedCode) {
		return nil, fmt.Errorf("%s: forbidden `{ opType := ... }` destructuring in Lower.lean", rel)
	}
	if ndPositionalProjRe.MatchString(joinedCode) {
		return nil, fmt.Errorf("%s: forbidden positional projection `nd.<digit>` in Lower.lean", rel)
	}
	if ndAnonDestructRe.MatchString(joinedCode) {
		return nil, fmt.Errorf("%s: forbidden anonymous constructor destructuring `⟨...⟩ := nd` in Lower.lean", rel)
	}
	if ndMatchDestructRe.MatchString(joinedCode) {
		return nil, fmt.Errorf("%s: forbidden `match nd with` destructuring in Lower.lean", rel)
	}

	// Track line range of `nodeNameOrOut` (the sole decl permitted to use `s!"{nd.opType.toLower}_{idx}"`).
	nodeNameOrOutStart, nodeNameOrOutEnd := -1, -1

	auditOnnxAstBlock := func(blockMask string, lineNum int) error {
		if !onnxAstWordRe.MatchString(blockMask) {
			return nil
		}
		if strings.Contains(blockMask, "⟨") {
			return fmt.Errorf("%s:%d: forbidden anonymous constructor `⟨...⟩` in declaration mentioning OnnxNode/OnnxGraph/OnnxModel", rel, lineNum)
		}
		if anyPosProjGe2Re.MatchString(blockMask) {
			return fmt.Errorf("%s:%d: forbidden positional field projection (`.2`+) in declaration mentioning OnnxNode/OnnxGraph/OnnxModel", rel, lineNum)
		}
		for _, m := range onnxBinderRe.FindAllStringSubmatch(blockMask, -1) {
			for _, param := range strings.Fields(m[1]) {
				q := regexp.QuoteMeta(param)
				if regexp.MustCompile(`\b` + q + `\.\d+\b`).MatchString(blockMask) {
					return fmt.Errorf("%s:%d: forbidden positional projection `%s.<digit>` on Onnx AST parameter", rel, lineNum, param)
				}
				if regexp.MustCompile(`\bmatch\s+` + q + `\s+with\b`).MatchString(blockMask) {
					return fmt.Errorf("%s:%d: forbidden `match %s with` destructuring on Onnx AST parameter", rel, lineNum, param)
				}
			}
		}
		return nil
	}

	// Audit every top-level declaration AND non-declaration preamble region outside decodeOnnxToHighGraph.
	for i := 0; i < len(allMask); {
		if i >= startLine && i < endLine {
			i = endLine
			continue
		}
		if allStartInStr[i] || len(allMask[i]) == 0 || unicode.IsSpace(rune(allMask[i][0])) || !topLevelDeclRe.MatchString(allMask[i]) {
			// P1-2: Audit non-decl / preamble lines outside decodeOnnxToHighGraph too.
			preStart := i
			for i < len(allMask) && !(i >= startLine && i < endLine) {
				if !allStartInStr[i] && len(allMask[i]) > 0 && !unicode.IsSpace(rune(allMask[i][0])) && topLevelDeclRe.MatchString(allMask[i]) {
					break
				}
				i++
			}
			preMask := strings.Join(allMask[preStart:i], "\n")
			if err := auditOnnxAstBlock(preMask, preStart+1); err != nil {
				return nil, err
			}
			if onnxModelOrGraphWordRe.MatchString(preMask) {
				return nil, fmt.Errorf("%s:%d: forbidden preamble reference to `OnnxModel`/`OnnxGraph` outside `decodeOnnxToHighGraph`/`lowerOnnx`/`compileOnnx`", rel, preStart+1)
			}
			continue
		}
		declEnd := len(allMask)
		for j := i + 1; j < len(allMask); j++ {
			if allStartInStr[j] {
				continue
			}
			if len(allMask[j]) > 0 && !unicode.IsSpace(rune(allMask[j][0])) && topLevelDeclRe.MatchString(allMask[j]) {
				declEnd = j
				break
			}
		}
		declName := ""
		if nm := topLevelDeclNameRe.FindStringSubmatch(allMask[i]); nm != nil {
			declName = nm[1]
		}
		declMaskLines := allMask[i:declEnd]
		declRawLines := allRaw[i:declEnd]
		declMask := strings.Join(declMaskLines, "\n")

		// P0-5: Pin exact normalized body of `nodeNameOrOut`.
		if declName == "nodeNameOrOut" {
			nodeNameOrOutStart, nodeNameOrOutEnd = i, declEnd
			norm := strings.Join(strings.Fields(strings.Join(declRawLines, "\n")), " ")
			if norm != canonicalNodeNameOrOut {
				return nil, fmt.Errorf("%s:%d: `nodeNameOrOut` does not match pinned canonical definition (got %q)", rel, i+1, norm)
			}
		}
		// Pin exact normalized body of `emitTypedCoreSteps` (Wave 4 shared step emitter).
		if declName == "emitTypedCoreSteps" {
			norm := strings.Join(strings.Fields(strings.Join(declRawLines, "\n")), " ")
			if norm != canonicalEmitTypedCoreSteps {
				return nil, fmt.Errorf("%s:%d: `emitTypedCoreSteps` does not match pinned canonical definition (got %q)", rel, i+1, norm)
			}
		}
		// Pin exact normalized body of `emitWave6NodeSteps` (Wave 6 shared step emitter).
		if declName == "emitWave6NodeSteps" {
			norm := strings.Join(strings.Fields(strings.Join(declRawLines, "\n")), " ")
			if norm != canonicalEmitWave6NodeSteps {
				return nil, fmt.Errorf("%s:%d: `emitWave6NodeSteps` does not match pinned canonical definition (got %q)", rel, i+1, norm)
			}
		}
		// P0-4: `extractConstantNode` must never touch `opType`.
		if declName == "extractConstantNode" && rawOpTypeWordRe.MatchString(declMask) {
			return nil, fmt.Errorf("%s:%d: `extractConstantNode` must not reference `opType`", rel, i+1)
		}

		// P0-5b + P1-2: Audit any declaration mentioning OnnxNode/OnnxGraph/OnnxModel.
		if err := auditOnnxAstBlock(declMask, i+1); err != nil {
			return nil, err
		}

		// P0-5d + P0-6: Only `lowerOnnx` and `compileOnnx` may accept/reference `OnnxModel`/`OnnxGraph`
		// outside `decodeOnnxToHighGraph`, neither may use `try`/`catch`, and each must invoke its
		// exact entry call on the very first non-empty line of its body.
		if onnxModelOrGraphWordRe.MatchString(declMask) || declName == "lowerOnnx" || declName == "compileOnnx" {
			switch declName {
			case "lowerOnnx":
				hdr := strings.Join(strings.Fields(declMaskLines[0]), " ")
				if !lowerOnnxHeaderUnitRe.MatchString(hdr) {
					if !lowerOnnxHeaderFullRe.MatchString(hdr) {
						return nil, fmt.Errorf("%s:%d: unexpected `lowerOnnx` signature %q", rel, i+1, strings.TrimSpace(declRawLines[0]))
					}
					if tryOrCatchWordRe.MatchString(declMask) {
						return nil, fmt.Errorf("%s:%d: forbidden `try`/`catch` inside `lowerOnnx`", rel, i+1)
					}
					firstBodyIdx := -1
					for k := 1; k < len(declMaskLines); k++ {
						if strings.TrimSpace(declMaskLines[k]) != "" {
							firstBodyIdx = k
							break
						}
					}
					if firstBodyIdx < 0 || strings.TrimSpace(declMaskLines[firstBodyIdx]) != "let (highGraph, decodeElided, sfUsed) ← decodeOnnxToHighGraph model opts" {
						return nil, fmt.Errorf("%s:%d: first statement of `lowerOnnx` must be `let (highGraph, decodeElided, sfUsed) ← decodeOnnxToHighGraph model opts`", rel, i+1)
					}
					for k := firstBodyIdx + 1; k < len(declMaskLines); k++ {
						lineTrim := strings.TrimSpace(declMaskLines[k])
						if lineTrim == "" {
							continue
						}
						if lineTrim == "onnxNodeCount := model.graph.nodes.size" || lineTrim == "nodeCount := aneProg.graph.nodes.size" {
							continue
						}
						s := modelGraphOutputsRe.ReplaceAllString(declMaskLines[k], " _model_outputs_ ")
						s = aneProgGraphInputsRe.ReplaceAllString(s, " _ane_inputs_ ")
						if modelWordRe.MatchString(s) {
							return nil, fmt.Errorf("%s:%d: unaudited use of `model` in `lowerOnnx`: %q",
								rel, i+k+1, strings.TrimSpace(declRawLines[k]))
						}
						if dotGraphRe.MatchString(s) || dotNodesRe.MatchString(s) {
							return nil, fmt.Errorf("%s:%d: forbidden `.graph`/`.nodes` projection in `lowerOnnx`: %q",
								rel, i+k+1, strings.TrimSpace(declRawLines[k]))
						}
					}
				}
			case "compileOnnx":
				hdr := strings.Join(strings.Fields(declMaskLines[0]), " ")
				if !compileOnnxHeaderFullRe.MatchString(hdr) {
					return nil, fmt.Errorf("%s:%d: unexpected `compileOnnx` signature %q", rel, i+1, strings.TrimSpace(declRawLines[0]))
				}
				if tryOrCatchWordRe.MatchString(declMask) {
					return nil, fmt.Errorf("%s:%d: forbidden `try`/`catch` inside `compileOnnx`", rel, i+1)
				}
				if dotGraphRe.MatchString(declMask) || dotNodesRe.MatchString(declMask) {
					return nil, fmt.Errorf("%s:%d: forbidden `.graph`/`.nodes` projection inside `compileOnnx`", rel, i+1)
				}
				firstBodyIdx := -1
				for k := 1; k < len(declMaskLines); k++ {
					if strings.TrimSpace(declMaskLines[k]) != "" {
						firstBodyIdx = k
						break
					}
				}
				if firstBodyIdx < 0 || strings.TrimSpace(declMaskLines[firstBodyIdx]) != "let lowered ← lowerOnnx model opts" {
					return nil, fmt.Errorf("%s:%d: first statement of `compileOnnx` must be `let lowered ← lowerOnnx model opts`", rel, i+1)
				}
				for k := firstBodyIdx + 1; k < len(declMaskLines); k++ {
					if modelWordRe.MatchString(declMaskLines[k]) {
						return nil, fmt.Errorf("%s:%d: unaudited use of `model` in `compileOnnx`: %q",
							rel, i+k+1, strings.TrimSpace(declRawLines[k]))
					}
				}
			default:
				return nil, fmt.Errorf("%s:%d: forbidden declaration `%s` referencing `OnnxModel`/`OnnxGraph` outside `decodeOnnxToHighGraph`/`lowerOnnx`/`compileOnnx`",
					rel, i+1, declName)
			}
		}

		i = declEnd
	}

	// P0-5a, P0-5c, P0-7: Extract all matched opTypes outside decodeOnnxToHighGraph AND enforce
	// a strict allowlist on EVERY `\bopType\b` occurrence outside decodeOnnxToHighGraph!
	outsideOpSet := make(map[string]bool)
	auditOutsideRegion := func(regStart, regEnd int) error {
		for i := regStart; i < regEnd; i++ {
			mline := allMask[i]
			rline := allRaw[i]
			if !strings.Contains(mline, "opType") {
				continue
			}
			if opTypeNeqRe.MatchString(mline) {
				return fmt.Errorf("%s:%d: forbidden `!=` comparison on `opType` outside decodeOnnxToHighGraph: %q",
					rel, i+1, strings.TrimSpace(rline))
			}

			s := mline
			// 1. Inside `nodeNameOrOut`, allow exact `else s!"{nd.opType.toLower}_{idx}"`.
			if i >= nodeNameOrOutStart && i < nodeNameOrOutEnd && strings.TrimSpace(rline) == `else s!"{nd.opType.toLower}_{idx}"` {
				s = strings.ReplaceAll(s, "{nd.opType.toLower}", "{}")
			}
			// 2. Allow `{nd.opType}` strictly inside anchored `throw s!"..."`.
			s = stripAllowedThrowInterp(s, "{nd.opType}")
			// 3. Allow helper parameter declaration `(opType : String)`.
			s = opTypeParamDeclRe.ReplaceAllString(s, " _optype_param_ ")
			// 4. Allow direct pass-through `emitCompareIR opType`.
			s = emitCompareOpTypeRe.ReplaceAllString(s, " _emit_cmp_ ")
			// 5. Allow single-line plain-literal `(?:nd.)?opType == "<lit>"` (reversed too) and record `<lit>`.
			stripOutsideCmp := func(re *regexp.Regexp, line string) string {
				for _, loc := range re.FindAllStringSubmatchIndex(line, -1) {
					if len(loc) < 4 || strings.Contains(line[loc[2]:loc[3]], "{") {
						continue
					}
					if lit := sliceByRuneRange(rline, loc[2], loc[3], mline); lit != "" {
						outsideOpSet[lit] = true
					}
				}
				return re.ReplaceAllStringFunc(line, func(m string) string {
					if strings.Contains(m, "{") {
						return m
					}
					return " _cmp_ "
				})
			}
			s = stripOutsideCmp(outsideOpTypeCmpFwdRe, s)
			s = stripOutsideCmp(outsideOpTypeCmpRevRe, s)
			// 6. Allow `match opType with` / `match nd.opType with` (no parens/aliases) and strictly validate all arms.
			if loc := outsideMatchOpTypeRe.FindStringIndex(mline); loc != nil {
				s = outsideMatchOpTypeRe.ReplaceAllString(s, " _match_ ")
				matchCol := leadingSpaces(mline)
				dummyBlk := matchBlock{lineIdx: i, matchCol: matchCol, armCol: -1, catchStart: -1}
				cline := allCode[i]
				restRaw, restMask, restCode := trimSpaceAligned(
					sliceByRuneRange(rline, loc[1], len(mline), mline),
					mline[loc[1]:],
					sliceByRuneRange(cline, loc[1], len(mline), mline),
				)
				inPat := false
				if restMask != "" {
					rawParts, maskParts, codeParts := splitTopLevelPipes(restRaw, restMask, restCode)
					var err error
					inPat, _, err = parseInlineMatchArms(rawParts, maskParts, codeParts, 0, i, outsideOpSet, &dummyBlk, rel)
					if err != nil {
						return err
					}
				}
				j := i + 1
				for j < regEnd && !allStartInStr[j] && strings.TrimSpace(allMask[j]) == "" {
					j++
				}
				if j < regEnd && !allStartInStr[j] && (strings.HasPrefix(strings.TrimSpace(allMask[j]), "|") || inPat) {
					armCol := leadingSpaces(allMask[j])
					if restMask == "" || inPat || armCol >= matchCol {
						for ; j < regEnd; j++ {
							if allStartInStr[j] {
								continue
							}
							rawTrim, maskTrim, codeTrim := trimSpaceAligned(allRaw[j], allMask[j], allCode[j])
							if maskTrim == "" {
								continue
							}
							col := leadingSpaces(allMask[j])
							if !inPat && col < armCol {
								break
							}
							startsPipe := strings.HasPrefix(codeTrim, "|") && !strings.HasPrefix(codeTrim, "|>") && !strings.HasPrefix(codeTrim, "||")
							if col == armCol && startsPipe {
								rawParts, maskParts, codeParts := splitTopLevelPipes(rawTrim, maskTrim, codeTrim)
								var err error
								inPat, _, err = parseInlineMatchArms(rawParts, maskParts, codeParts, 0, j, outsideOpSet, &dummyBlk, rel)
								if err != nil {
									return err
								}
							} else if inPat {
								arrow := strings.Index(codeTrim, "=>")
								if arrow >= 0 {
									patRaw := sliceByRuneRange(rawTrim, 0, arrow, codeTrim)
									patMask := sliceByRuneRange(maskTrim, 0, arrow, codeTrim)
									patCode := codeTrim[:arrow]
									qops, _, err := extractStrictPatternOps(patRaw, patMask, patCode, false, rel, j+1)
									if err != nil {
										return err
									}
									for _, op := range qops {
										outsideOpSet[op] = true
									}
									inPat = false
								} else {
									qops, _, err := extractStrictPatternOps(rawTrim, maskTrim, codeTrim, false, rel, j+1)
									if err != nil {
										return err
									}
									for _, op := range qops {
										outsideOpSet[op] = true
									}
								}
							}
						}
					}
				}
			}

			if rawOpTypeWordRe.MatchString(s) {
				return fmt.Errorf("%s:%d: unaudited use of `opType` outside decodeOnnxToHighGraph: %q",
					rel, i+1, strings.TrimSpace(rline))
			}
		}
		return nil
	}

	if err := auditOutsideRegion(0, startLine); err != nil {
		return nil, err
	}
	if err := auditOutsideRegion(endLine, len(allMask)); err != nil {
		return nil, err
	}

	ops := make([]string, 0, len(outsideOpSet))
	for op := range outsideOpSet {
		ops = append(ops, op)
	}
	sort.Strings(ops)
	return ops, nil
}

// auditOtherVaneFiles implements Layer B + v12 P0-1 + v13 P0-1/P0-3/P0-4 repo-wide defense:
//  1. Across ALL `.lean` files under `Vane/`:
//     - rejects any `OnnxNode`/`OnnxGraph`/`OnnxModel` constructor/eliminator (`mk`, `casesOn`,
//     `rec`, `recOn`, `brecOn`, `noConfusion`, `noConfusionType`, `below`, `ibelow`),
//     - rejects any declaration containing `_root_.`, targeting a core/stdlib namespace segment
//     (`String.`, `ByteArray.`, `Array.`, `Except.`, `Option.`, `List.`, `Nat.`, `UInt*`,
//     `Int.`, `Char.`, `IO.`, `System.`), or shadowing `fromUTF8?`/`readBinFile`/`writeBinFile`/`readFile`,
//     - rejects any `BEq String`, `DecidableEq String`, `MonadExcept`, or `ToString String`
//     typeclass instance (and any `attribute [... instance ...]` or `@[... instance ...]`).
//  2. Enforces strict cross-module namespace & declaration isolation for `Vane.Frontend.Onnx`,
//     `Vane.Frontend.Lower`, and `Vane.Frontend.VerifiedOp` (including short `Onnx`/`Lower`/`VerifiedOp`
//     and `Frontend.*` targets) outside their respective owning files.
//  3. Outside `Vane/Frontend/VerifiedOp.lean` and `Vane/Frontend/Lower.lean`: rejects any
//     declaration, `export`, or `renaming` of `lowerVerifiedUnaryOpWithAttrs?`, `lowerVerifiedUnaryOp?`,
//     or `lowerVerifiedBinaryOp?`; and outside `{VerifiedOp, Lower, FrozenVerifiedOp, Proofs/VerifiedOp}`
//     rejects ANY non-comment reference to those 3 symbols.
//  4. Outside the 6 explicitly allowed Onnx/VerifiedOp modules: rejects ANY non-comment reference
//     to `OnnxNode`, `OnnxGraph`, `OnnxModel`, or `opType`.
func auditOtherVaneFiles(root string) ([]string, error) {
	vaneDir := filepath.Join(root, "Vane")
	if _, err := os.Stat(vaneDir); err != nil {
		if os.IsNotExist(err) {
			return nil, nil
		}
		return nil, err
	}
	allowedVane := map[string]bool{
		"Vane/Frontend/Onnx.lean":                  true,
		"Vane/Frontend/OnnxSem.lean":               true,
		"Vane/Frontend/VerifiedOp.lean":            true,
		"Vane/Frontend/VerifiedOpWave2.lean":       true,
		"Vane/Frontend/VerifiedOpWave3.lean":       true,
		"Vane/Frontend/VerifiedOpWave4.lean":       true,
		"Vane/Frontend/VerifiedOpWave5.lean":       true,
		"Vane/Frontend/VerifiedOpWave6.lean":       true,
		"Vane/Frontend/Lower.lean":                 true,
		"Vane/Spec/FrozenVerifiedOp.lean":          true,
		"Vane/Spec/FrozenVerifiedOpWave2.lean":     true,
		"Vane/Spec/FrozenVerifiedOpWave3.lean":     true,
		"Vane/Spec/FrozenVerifiedOpWave4.lean":     true,
		"Vane/Spec/FrozenVerifiedOpWave4Math.lean": true,
		"Vane/Spec/FrozenVerifiedOpWave5.lean":     true,
		"Vane/Spec/FrozenVerifiedOpWave6.lean":     true,
		"Vane/Proofs/VerifiedOp.lean":              true,
		"Vane/Proofs/VerifiedOpWave2.lean":         true,
		"Vane/Proofs/VerifiedOpWave3.lean":         true,
		"Vane/Proofs/VerifiedOpWave4.lean":         true,
		"Vane/Proofs/VerifiedOpWave5.lean":         true,
		"Vane/Proofs/VerifiedOpWave6.lean":         true,
	}
	allowedVerifiedOpRef := map[string]bool{
		"Vane/Frontend/VerifiedOp.lean":   true,
		"Vane/Frontend/Lower.lean":        true,
		"Vane/Spec/FrozenVerifiedOp.lean": true,
		"Vane/Proofs/VerifiedOp.lean":     true,
	}
	allowedVerifiedOpWave2Ref := map[string]bool{
		"Vane/Frontend/VerifiedOpWave2.lean":   true,
		"Vane/Frontend/Lower.lean":             true,
		"Vane/Spec/FrozenVerifiedOpWave2.lean": true,
		"Vane/Proofs/VerifiedOpWave2.lean":     true,
	}
	allowedVerifiedOpWave3Ref := map[string]bool{
		"Vane/Frontend/VerifiedOpWave3.lean":   true,
		"Vane/Frontend/Lower.lean":             true,
		"Vane/Spec/FrozenVerifiedOpWave3.lean": true,
		"Vane/Proofs/VerifiedOpWave3.lean":     true,
	}
	allowedVerifiedOpWave4Ref := map[string]bool{
		"Vane/Frontend/VerifiedOpWave4.lean":       true,
		"Vane/Frontend/Lower.lean":                 true,
		"Vane/Spec/FrozenVerifiedOpWave4.lean":     true,
		"Vane/Spec/FrozenVerifiedOpWave4Math.lean": true,
		"Vane/Proofs/VerifiedOpWave4.lean":         true,
	}
	allowedVerifiedOpWave5Ref := map[string]bool{
		"Vane/Frontend/VerifiedOpWave5.lean":   true,
		"Vane/Frontend/Lower.lean":             true,
		"Vane/Spec/FrozenVerifiedOpWave5.lean": true,
		"Vane/Proofs/VerifiedOpWave5.lean":     true,
	}
	allowedVerifiedOpWave6Ref := map[string]bool{
		"Vane/Frontend/VerifiedOpWave6.lean":   true,
		"Vane/Frontend/Lower.lean":             true,
		"Vane/Spec/FrozenVerifiedOpWave6.lean": true,
		"Vane/Proofs/VerifiedOpWave6.lean":     true,
	}
	verifiedOpSyms := []string{
		"lowerVerifiedUnaryOpWithAttrs?",
		"lowerVerifiedUnaryOp?",
		"lowerVerifiedBinaryOp?",
	}
	verifiedOpWave2Syms := []string{
		"lowerVerifiedParamUnaryCoreOp?",
		"lowerVerifiedCompositeUnaryCoreOp?",
		"lowerVerifiedHighUnaryOp?",
		"isVerifiedPassthroughOp",
	}
	verifiedOpWave3Syms := []string{
		"lowerVerifiedCompareOp?",
		"lowerVerifiedLogicOp?",
		"lowerVerifiedWhereOp?",
		"lowerVerifiedPReluOp?",
		"lowerVerifiedCastRuntime?",
	}
	verifiedOpWave4Syms := []string{
		"lowerVerifiedReduceOp?",
		"lowerVerifiedSoftmaxOp?",
		"lowerVerifiedLogSoftmaxOp?",
		"lowerVerifiedArgExtremumOp?",
	}
	verifiedOpWave5Syms := []string{
		"isVerifiedConstantOp",
		"extractVerifiedConstant?",
		"parseViewCoreOp?",
		"parsePartitionOp?",
		"parseRepPadOp?",
		"parseSpatialLayoutOp?",
	}
	verifiedOpWave6Syms := []string{
		"parseConvOp?",
		"parsePoolOp?",
		"parseLinearOp?",
		"parseNormOp?",
		"isVerifiedGatherOp",
		"isVerifiedDequantizeLinearOp",
	}
	globalNeverShadowDecl := map[string]bool{
		"fromUTF8?":    true,
		"readBinFile":  true,
		"writeBinFile": true,
		"readFile":     true,
	}
	targetMatchesModule := func(nsOrName, mod string) bool {
		parts := strings.Split(nsOrName, ".")
		for _, p := range parts {
			if p == mod {
				return true
			}
		}
		return false
	}
	var errs []string
	err := filepath.WalkDir(vaneDir, func(path string, d fs.DirEntry, err error) error {
		if err != nil {
			return err
		}
		if d.IsDir() || !strings.HasSuffix(d.Name(), ".lean") {
			return nil
		}
		rel, err := filepath.Rel(root, path)
		if err != nil {
			return err
		}
		relPosix := filepath.ToSlash(rel)
		src, err := readUTF8File(path, relPosix)
		if err != nil {
			return err
		}
		lexed, err := lexLeanDual(src, relPosix)
		if err != nil {
			return err
		}
		crossCode := collapseMaskWhitespace(lexed.codeLines, false)

		// v13 P0-1: Ban Onnx AST eliminators/constructors everywhere under Vane/.
		if onnxEliminatorRe.MatchString(crossCode) {
			errs = append(errs, fmt.Sprintf("%s: forbidden `OnnxNode`/`OnnxGraph`/`OnnxModel` constructor/eliminator", relPosix))
		}

		// v13 P0-3: Ban `BEq String`, `DecidableEq String`, `MonadExcept`, `ToString String` instances
		// and `attribute [... instance ...]` / `@[... instance ...]` across ALL Vane/ files.
		if attrInstanceRe.MatchString(crossCode) {
			errs = append(errs, fmt.Sprintf("%s: forbidden `attribute`/`@[... instance ...]` typeclass attribute under Vane/", relPosix))
		}
		for _, loc := range instanceKeywordRe.FindAllStringIndex(crossCode, -1) {
			rest := crossCode[loc[1]:]
			endIdx := len(rest)
			for _, sep := range []string{":=", " where", ";"} {
				if idx := strings.Index(rest, sep); idx >= 0 && idx < endIdx {
					endIdx = idx
				}
			}
			sig := rest[:endIdx]
			if forbiddenTypeclassInstRe.MatchString(sig) {
				errs = append(errs, fmt.Sprintf("%s: forbidden typeclass instance overriding core String/MonadExcept behavior: `instance %s`", relPosix, strings.TrimSpace(sig)))
			}
		}

		// v13 P0-3: Cross-module namespace isolation for Onnx / Lower / VerifiedOp.
		for _, m := range namespaceDeclRe.FindAllStringSubmatch(crossCode, -1) {
			ns := m[1]
			if strings.Contains(ns, "_root_.") || strings.HasPrefix(ns, "_root_") {
				errs = append(errs, fmt.Sprintf("%s: forbidden `_root_` namespace `%s`", relPosix, ns))
			}
			if relPosix != legacyOnnxPath && (targetMatchesModule(ns, "Onnx") || targetMatchesModule(ns, "OnnxNode") || targetMatchesModule(ns, "OnnxGraph") || targetMatchesModule(ns, "OnnxModel")) {
				errs = append(errs, fmt.Sprintf("%s: forbidden `namespace %s` outside %s", relPosix, ns, legacyOnnxPath))
			}
			if relPosix != legacyLowerPath && targetMatchesModule(ns, "Lower") {
				errs = append(errs, fmt.Sprintf("%s: forbidden `namespace %s` outside %s", relPosix, ns, legacyLowerPath))
			}
			if relPosix != legacyVerifiedOpPath && targetMatchesModule(ns, "VerifiedOp") {
				errs = append(errs, fmt.Sprintf("%s: forbidden `namespace %s` outside %s", relPosix, ns, legacyVerifiedOpPath))
			}
			if relPosix != legacyVerifiedOpWave2Path && targetMatchesModule(ns, "VerifiedOpWave2") {
				errs = append(errs, fmt.Sprintf("%s: forbidden `namespace %s` outside %s", relPosix, ns, legacyVerifiedOpWave2Path))
			}
			if relPosix != legacyVerifiedOpWave3Path && targetMatchesModule(ns, "VerifiedOpWave3") {
				errs = append(errs, fmt.Sprintf("%s: forbidden `namespace %s` outside %s", relPosix, ns, legacyVerifiedOpWave3Path))
			}
			if relPosix != legacyVerifiedOpWave4Path && targetMatchesModule(ns, "VerifiedOpWave4") {
				errs = append(errs, fmt.Sprintf("%s: forbidden `namespace %s` outside %s", relPosix, ns, legacyVerifiedOpWave4Path))
			}
			if relPosix != legacyVerifiedOpWave5Path && targetMatchesModule(ns, "VerifiedOpWave5") {
				errs = append(errs, fmt.Sprintf("%s: forbidden `namespace %s` outside %s", relPosix, ns, legacyVerifiedOpWave5Path))
			}
			if relPosix != legacyVerifiedOpWave6Path && targetMatchesModule(ns, "VerifiedOpWave6") {
				errs = append(errs, fmt.Sprintf("%s: forbidden `namespace %s` outside %s", relPosix, ns, legacyVerifiedOpWave6Path))
			}
		}

		// v13 P0-3 + P0-4: Cross-module declaration isolation, `_root_.`, stdlib segment shadowing,
		// and `fromUTF8?`/`readBinFile` shadowing across ALL Vane/ files.
		for _, m := range anyDeclHeadRe.FindAllStringSubmatch(crossCode, -1) {
			fullName := m[1]
			if strings.Contains(fullName, "_root_.") || strings.HasPrefix(fullName, "_root_") {
				errs = append(errs, fmt.Sprintf("%s: forbidden `_root_` declaration `%s`", relPosix, fullName))
			}
			if stdlibShadowPrefixRe.MatchString(fullName) {
				errs = append(errs, fmt.Sprintf("%s: forbidden core/stdlib shadowing declaration `%s`", relPosix, fullName))
			}
			baseName := fullName
			if dot := strings.LastIndex(fullName, "."); dot >= 0 {
				baseName = fullName[dot+1:]
				prefix := fullName[:dot]
				if relPosix != legacyOnnxPath && (targetMatchesModule(prefix, "Onnx") || targetMatchesModule(prefix, "OnnxNode") || targetMatchesModule(prefix, "OnnxGraph") || targetMatchesModule(prefix, "OnnxModel")) {
					errs = append(errs, fmt.Sprintf("%s: forbidden declaration `%s` targeting Onnx namespace outside %s", relPosix, fullName, legacyOnnxPath))
				}
				if relPosix != legacyLowerPath && targetMatchesModule(prefix, "Lower") {
					errs = append(errs, fmt.Sprintf("%s: forbidden declaration `%s` targeting Lower namespace outside %s", relPosix, fullName, legacyLowerPath))
				}
				if relPosix != legacyVerifiedOpPath && targetMatchesModule(prefix, "VerifiedOp") {
					errs = append(errs, fmt.Sprintf("%s: forbidden declaration `%s` targeting VerifiedOp namespace outside %s", relPosix, fullName, legacyVerifiedOpPath))
				}
				if relPosix != legacyVerifiedOpWave2Path && targetMatchesModule(prefix, "VerifiedOpWave2") {
					errs = append(errs, fmt.Sprintf("%s: forbidden declaration `%s` targeting VerifiedOpWave2 namespace outside %s", relPosix, fullName, legacyVerifiedOpWave2Path))
				}
				if relPosix != legacyVerifiedOpWave3Path && targetMatchesModule(prefix, "VerifiedOpWave3") {
					errs = append(errs, fmt.Sprintf("%s: forbidden declaration `%s` targeting VerifiedOpWave3 namespace outside %s", relPosix, fullName, legacyVerifiedOpWave3Path))
				}
				if relPosix != legacyVerifiedOpWave4Path && targetMatchesModule(prefix, "VerifiedOpWave4") {
					errs = append(errs, fmt.Sprintf("%s: forbidden declaration `%s` targeting VerifiedOpWave4 namespace outside %s", relPosix, fullName, legacyVerifiedOpWave4Path))
				}
				if relPosix != legacyVerifiedOpWave5Path && targetMatchesModule(prefix, "VerifiedOpWave5") {
					errs = append(errs, fmt.Sprintf("%s: forbidden declaration `%s` targeting VerifiedOpWave5 namespace outside %s", relPosix, fullName, legacyVerifiedOpWave5Path))
				}
				if relPosix != legacyVerifiedOpWave6Path && targetMatchesModule(prefix, "VerifiedOpWave6") {
					errs = append(errs, fmt.Sprintf("%s: forbidden declaration `%s` targeting VerifiedOpWave6 namespace outside %s", relPosix, fullName, legacyVerifiedOpWave6Path))
				}
			}
			if globalNeverShadowDecl[baseName] || globalNeverShadowDecl[fullName] {
				errs = append(errs, fmt.Sprintf("%s: forbidden core/IO shadowing declaration `%s`", relPosix, fullName))
			}
			if relPosix != legacyVerifiedOpPath && relPosix != legacyLowerPath {
				for _, sym := range verifiedOpSyms {
					if baseName == sym || fullName == sym {
						errs = append(errs, fmt.Sprintf("%s: forbidden cross-module declaration shadowing `%s` (%q) outside %s", relPosix, sym, fullName, legacyVerifiedOpPath))
					}
				}
			}
			if relPosix != legacyVerifiedOpWave2Path && relPosix != legacyLowerPath {
				for _, sym := range verifiedOpWave2Syms {
					if baseName == sym || fullName == sym {
						errs = append(errs, fmt.Sprintf("%s: forbidden cross-module declaration shadowing `%s` (%q) outside %s", relPosix, sym, fullName, legacyVerifiedOpWave2Path))
					}
				}
			}
			if relPosix != legacyVerifiedOpWave3Path && relPosix != legacyLowerPath {
				for _, sym := range verifiedOpWave3Syms {
					if baseName == sym || fullName == sym {
						errs = append(errs, fmt.Sprintf("%s: forbidden cross-module declaration shadowing `%s` (%q) outside %s", relPosix, sym, fullName, legacyVerifiedOpWave3Path))
					}
				}
			}
			if relPosix != legacyVerifiedOpWave4Path && relPosix != legacyLowerPath {
				for _, sym := range verifiedOpWave4Syms {
					if baseName == sym || fullName == sym {
						errs = append(errs, fmt.Sprintf("%s: forbidden cross-module declaration shadowing `%s` (%q) outside %s", relPosix, sym, fullName, legacyVerifiedOpWave4Path))
					}
				}
			}
			if relPosix != legacyVerifiedOpWave5Path && relPosix != legacyLowerPath {
				for _, sym := range verifiedOpWave5Syms {
					if baseName == sym || fullName == sym {
						errs = append(errs, fmt.Sprintf("%s: forbidden cross-module declaration shadowing `%s` (%q) outside %s", relPosix, sym, fullName, legacyVerifiedOpWave5Path))
					}
				}
			}
			if relPosix != legacyVerifiedOpWave6Path && relPosix != legacyLowerPath {
				for _, sym := range verifiedOpWave6Syms {
					if baseName == sym || fullName == sym {
						errs = append(errs, fmt.Sprintf("%s: forbidden cross-module declaration shadowing `%s` (%q) outside %s", relPosix, sym, fullName, legacyVerifiedOpWave6Path))
					}
				}
			}
		}

		if relPosix == legacyVerifiedOpPath || relPosix == legacyVerifiedOpWave2Path || relPosix == legacyVerifiedOpWave3Path || relPosix == legacyVerifiedOpWave4Path || relPosix == legacyVerifiedOpWave5Path || relPosix == legacyVerifiedOpWave6Path || relPosix == legacyLowerPath {
			return nil
		}

		if exportWordRe.MatchString(crossCode) || renamingWordRe.MatchString(crossCode) {
			for _, sym := range verifiedOpSyms {
				if containsProtectedToken(crossCode, sym) {
					errs = append(errs, fmt.Sprintf("%s: forbidden `export`/`renaming` of `%s` outside %s", relPosix, sym, legacyVerifiedOpPath))
				}
			}
			for _, sym := range verifiedOpWave2Syms {
				if containsProtectedToken(crossCode, sym) {
					errs = append(errs, fmt.Sprintf("%s: forbidden `export`/`renaming` of `%s` outside %s", relPosix, sym, legacyVerifiedOpWave2Path))
				}
			}
			for _, sym := range verifiedOpWave3Syms {
				if containsProtectedToken(crossCode, sym) {
					errs = append(errs, fmt.Sprintf("%s: forbidden `export`/`renaming` of `%s` outside %s", relPosix, sym, legacyVerifiedOpWave3Path))
				}
			}
			for _, sym := range verifiedOpWave4Syms {
				if containsProtectedToken(crossCode, sym) {
					errs = append(errs, fmt.Sprintf("%s: forbidden `export`/`renaming` of `%s` outside %s", relPosix, sym, legacyVerifiedOpWave4Path))
				}
			}
			for _, sym := range verifiedOpWave5Syms {
				if containsProtectedToken(crossCode, sym) {
					errs = append(errs, fmt.Sprintf("%s: forbidden `export`/`renaming` of `%s` outside %s", relPosix, sym, legacyVerifiedOpWave5Path))
				}
			}
			for _, sym := range verifiedOpWave6Syms {
				if containsProtectedToken(crossCode, sym) {
					errs = append(errs, fmt.Sprintf("%s: forbidden `export`/`renaming` of `%s` outside %s", relPosix, sym, legacyVerifiedOpWave6Path))
				}
			}
		}
		if !allowedVerifiedOpRef[relPosix] {
			for _, sym := range verifiedOpSyms {
				if containsProtectedToken(crossCode, sym) {
					errs = append(errs, fmt.Sprintf("%s: forbidden reference to `%s` outside allowed VerifiedOp modules", relPosix, sym))
				}
			}
		}
		if !allowedVerifiedOpWave2Ref[relPosix] {
			for _, sym := range verifiedOpWave2Syms {
				if containsProtectedToken(crossCode, sym) {
					errs = append(errs, fmt.Sprintf("%s: forbidden reference to `%s` outside allowed VerifiedOpWave2 modules", relPosix, sym))
				}
			}
		}
		if !allowedVerifiedOpWave3Ref[relPosix] {
			for _, sym := range verifiedOpWave3Syms {
				if containsProtectedToken(crossCode, sym) {
					errs = append(errs, fmt.Sprintf("%s: forbidden reference to `%s` outside allowed VerifiedOpWave3 modules", relPosix, sym))
				}
			}
		}
		if !allowedVerifiedOpWave4Ref[relPosix] {
			for _, sym := range verifiedOpWave4Syms {
				if containsProtectedToken(crossCode, sym) {
					errs = append(errs, fmt.Sprintf("%s: forbidden reference to `%s` outside allowed VerifiedOpWave4 modules", relPosix, sym))
				}
			}
		}
		if !allowedVerifiedOpWave5Ref[relPosix] {
			for _, sym := range verifiedOpWave5Syms {
				if containsProtectedToken(crossCode, sym) {
					errs = append(errs, fmt.Sprintf("%s: forbidden reference to `%s` outside allowed VerifiedOpWave5 modules", relPosix, sym))
				}
			}
		}
		if !allowedVerifiedOpWave6Ref[relPosix] {
			for _, sym := range verifiedOpWave6Syms {
				if containsProtectedToken(crossCode, sym) {
					errs = append(errs, fmt.Sprintf("%s: forbidden reference to `%s` outside allowed VerifiedOpWave6 modules", relPosix, sym))
				}
			}
		}

		if allowedVane[relPosix] {
			return nil
		}
		for i, cline := range lexed.codeLines {
			if otherVaneForbiddenWordRe.MatchString(cline) {
				errs = append(errs, fmt.Sprintf("%s:%d: forbidden reference to `OnnxNode`/`OnnxGraph`/`OnnxModel`/`opType` outside allowed Vane modules: %q",
					relPosix, i+1, strings.TrimSpace(lexed.rawLines[i])))
			}
		}
		return nil
	})
	if err != nil {
		return nil, err
	}
	return errs, nil
}

// auditOnnxAstFile implements P1-1 (v9 + v10) + P0-2 (v11): scans Vane/Frontend/Onnx.lean
// (when present) to:
//  1. Forbid guillemets (`«...»`).
//  2. Ensure `\bopType\b` appears ONLY on the 2 canonical lines:
//     - `opType : String := ""` (once, inside `structure OnnxNode`)
//     - `nd := { nd with opType := s }` (once, inside `decodeNodeProto`'s `| 4 =>` arm).
//  3. Forbid positional field projections (`<ident>.<digit>`), anonymous constructors (`⟨...⟩`),
//     `OnnxNode.mk`/`OnnxGraph.mk`/`OnnxModel.mk`, `match` destructuring on `OnnxNode`/`nd`,
//     and struct-pattern match arms in `Onnx.lean`.
//  4. Pin the exact canonical normalized bodies of the entire protobuf node-decode pipeline
//     (`nextTag`, `readProtoBytes`, `readProtoString`, `decodeGraphProto`, `decodeNodeProto`,
//     `parseOnnx`, plus `readVarint` and `loadOnnx` when present) AND forbid any cross-line
//     shadowing, unauthorized namespaces, `renaming`, `export`, local `where`, or extra
//     declarations/occurrences of those pipeline symbols.
func auditOnnxAstFile(root string) error {
	onnxFullPath := filepath.Join(root, filepath.FromSlash(legacyOnnxPath))
	if !isRegularFile(onnxFullPath) {
		return nil
	}
	src, err := readUTF8File(onnxFullPath, legacyOnnxPath)
	if err != nil {
		return err
	}
	lexed, err := lexLeanDual(src, legacyOnnxPath)
	if err != nil {
		return err
	}
	if err := rejectGuillemets(lexed.maskLines, legacyOnnxPath); err != nil {
		return err
	}
	if err := rejectForbiddenInstancesAndSyntax(lexed.codeLines, lexed.rawLines, legacyOnnxPath); err != nil {
		return err
	}

	var opTypeFieldLines []int
	var opTypeAssignLines []int
	for i, mline := range lexed.maskLines {
		if !rawOpTypeWordRe.MatchString(mline) {
			continue
		}
		rtrim := strings.TrimSpace(lexed.rawLines[i])
		switch rtrim {
		case `opType : String := ""`:
			opTypeFieldLines = append(opTypeFieldLines, i)
		case `nd := { nd with opType := s }`:
			opTypeAssignLines = append(opTypeAssignLines, i)
		default:
			return fmt.Errorf("%s:%d: unaudited use of `opType` in Onnx.lean: %q (only `opType : String := \"\"` and `nd := { nd with opType := s }` are permitted)",
				legacyOnnxPath, i+1, rtrim)
		}
	}

	// v10 P1-1 + v13 P0-1: Forbid OnnxNode positional projections and destructuring/eliminators across Onnx.lean.
	joinedCode := strings.Join(lexed.codeLines, "\n")
	if onnxEliminatorRe.MatchString(joinedCode) {
		return fmt.Errorf("%s: forbidden `OnnxNode`/`OnnxGraph`/`OnnxModel` constructor/eliminator in Onnx.lean", legacyOnnxPath)
	}
	if strings.Contains(joinedCode, "⟨") {
		return fmt.Errorf("%s: forbidden anonymous constructor `⟨...⟩` in Onnx.lean", legacyOnnxPath)
	}
	if anyIdentPosProjRe.MatchString(joinedCode) || anyPosProjGe2Re.MatchString(joinedCode) {
		for i, cline := range lexed.codeLines {
			if anyIdentPosProjRe.MatchString(cline) || anyPosProjGe2Re.MatchString(cline) {
				return fmt.Errorf("%s:%d: forbidden positional field projection in Onnx.lean: %q",
					legacyOnnxPath, i+1, strings.TrimSpace(lexed.rawLines[i]))
			}
		}
	}
	if onnxStructPatArmRe.MatchString(joinedCode) {
		return fmt.Errorf("%s: forbidden struct-pattern destructuring arm in Onnx.lean", legacyOnnxPath)
	}
	if regexp.MustCompile(`\bmatch\s*\(?\s*nd\s*\)?\s*with\b`).MatchString(joinedCode) {
		return fmt.Errorf("%s: forbidden `match nd with` destructuring in Onnx.lean", legacyOnnxPath)
	}
	for _, m := range onnxBinderRe.FindAllStringSubmatch(joinedCode, -1) {
		for _, param := range strings.Fields(m[1]) {
			q := regexp.QuoteMeta(param)
			if regexp.MustCompile(`\bmatch\s*\(?\s*` + q + `\s*\)?\s*with\b`).MatchString(joinedCode) {
				return fmt.Errorf("%s: forbidden `match %s with` destructuring on Onnx AST parameter in Onnx.lean", legacyOnnxPath, param)
			}
		}
	}

	// v12 P0-3: Pin exact `import` and `open` header of Vane/Frontend/Onnx.lean.
	allowedOnnxImports := map[string]bool{
		"import Vane.Binary":               true,
		"import Vane.Float16":              true,
		"import Vane.Frontend.SafeTensors": true,
	}
	allowedOnnxOpens := map[string]bool{
		"open Vane.Binary":               true,
		"open Vane.Float16":              true,
		"open Vane.Frontend.SafeTensors": true,
	}
	reqOnnxImports := []string{
		"import Vane.Binary",
		"import Vane.Float16",
		"import Vane.Frontend.SafeTensors",
	}
	reqOnnxOpens := []string{
		"open Vane.Binary",
		"open Vane.Float16",
		"open Vane.Frontend.SafeTensors",
	}
	if err := auditImportsAndOpens(lexed.rawLines, lexed.maskLines, lexed.codeLines, lexed.startInStr, allowedOnnxImports, allowedOnnxOpens, reqOnnxImports, reqOnnxOpens, legacyOnnxPath); err != nil {
		return err
	}

	// v11 P0-2 + v12 P0-2/P0-3: Forbid unexpected namespaces, `renaming`, `export`, local `where`,
	// core/stdlib shadowing, and cross-line shadowing of the protobuf decode pipeline in Onnx.lean.
	allowedOnnxNamespaces := map[string]bool{
		"Vane.Frontend.Onnx": true,
		"OnnxModel":          true,
		"OnnxNode":           true,
		"OnnxTensor":         true,
	}
	for _, m := range namespaceDeclRe.FindAllStringSubmatch(joinedCode, -1) {
		if !allowedOnnxNamespaces[m[1]] {
			return fmt.Errorf("%s: forbidden `namespace %s` declaration in Onnx.lean", legacyOnnxPath, m[1])
		}
	}
	crossCode := collapseMaskWhitespace(lexed.codeLines, false)
	crossWithQuotes := collapseMaskWhitespace(lexed.maskLines, false)
	if renamingWordRe.MatchString(crossCode) {
		return fmt.Errorf("%s: forbidden `renaming` directive in Onnx.lean", legacyOnnxPath)
	}
	if exportWordRe.MatchString(crossCode) {
		return fmt.Errorf("%s: forbidden `export` directive in Onnx.lean", legacyOnnxPath)
	}
	for i, mline := range lexed.maskLines {
		var segs []string
		isTopCol0 := false
		if lexed.startInStr[i] {
			mr := []rune(mline)
			if i < len(lexed.closeStrRune) && lexed.closeStrRune[i] >= 0 && lexed.closeStrRune[i] < len(mr) {
				if pre := string(mr[:lexed.closeStrRune[i]]); strings.TrimSpace(pre) != "" {
					segs = append(segs, pre)
				}
				if lexed.closeStrRune[i]+1 < len(mr) {
					if post := string(mr[lexed.closeStrRune[i]+1:]); strings.TrimSpace(post) != "" {
						segs = append(segs, post)
					}
				}
			} else if strings.TrimSpace(mline) != "" {
				segs = append(segs, mline)
			}
		} else if strings.TrimSpace(mline) != "" {
			isTopCol0 = len(mline) > 0 && !unicode.IsSpace(rune(mline[0]))
			segs = append(segs, mline)
		}
		for _, seg := range segs {
			if whereWordRe.MatchString(seg) {
				if lexed.startInStr[i] || !isTopCol0 || !allowedTypeWhereLineRe.MatchString(mline) {
					return fmt.Errorf("%s:%d: forbidden `where` clause in Onnx.lean: %q", legacyOnnxPath, i+1, strings.TrimSpace(lexed.rawLines[i]))
				}
			}
		}
	}

	onnxPinnedNames := []string{
		"wireVarint",
		"wireFixed64",
		"wireBytes",
		"wireFixed32",
		"maxProtoDepth",
		"ProtoCursor",
		"ProtoCursor.done",
		"ProtoCursor.remaining",
		"readVarint",
		"nextTag",
		"readProtoBytes",
		"readProtoString",
		"skipField",
		"decodeGraphProto",
		"decodeNodeProto",
		"parseOnnx",
		"loadOnnx",
	}
	onnxPinnedSet := make(map[string]bool, len(onnxPinnedNames))
	for _, n := range onnxPinnedNames {
		onnxPinnedSet[n] = true
	}
	onnxNeverShadow := []string{
		"fromUTF8?",
		"extract",
		"push",
		"pure",
		"throw",
		"bind",
		"readBinFile",
		"FS",
		"writeBinFile",
		"readFile",
	}
	onnxNeverShadowSet := make(map[string]bool, len(onnxNeverShadow))
	for _, n := range onnxNeverShadow {
		onnxNeverShadowSet[n] = true
	}
	onnxAllProtected := append(append([]string{}, onnxPinnedNames...), onnxNeverShadow...)
	onnxProtectedSet := make(map[string]bool, len(onnxAllProtected))
	for _, n := range onnxAllProtected {
		onnxProtectedSet[n] = true
	}

	// Collect all top-level col-0 declarations in Onnx.lean.
	type declSpan struct {
		start int
		end   int
	}
	topDecls := make(map[string]declSpan)
	topDeclCounts := make(map[string]int)
	for i := 0; i < len(lexed.maskLines); i++ {
		if lexed.startInStr[i] || len(lexed.maskLines[i]) == 0 || unicode.IsSpace(rune(lexed.maskLines[i][0])) || !topLevelDeclRe.MatchString(lexed.maskLines[i]) {
			continue
		}
		nm := topLevelDeclNameRe.FindStringSubmatch(lexed.maskLines[i])
		if nm == nil {
			continue
		}
		declName := nm[1]
		declEnd := len(lexed.maskLines)
		for j := i + 1; j < len(lexed.maskLines); j++ {
			if !lexed.startInStr[j] && len(lexed.maskLines[j]) > 0 && !unicode.IsSpace(rune(lexed.maskLines[j][0])) && topLevelDeclRe.MatchString(lexed.maskLines[j]) {
				declEnd = j
				break
			}
		}
		topDeclCounts[declName]++
		if onnxPinnedSet[declName] {
			if topDeclCounts[declName] > 1 {
				return fmt.Errorf("%s:%d: duplicate declaration of `%s` in Onnx.lean", legacyOnnxPath, i+1, declName)
			}
			topDecls[declName] = declSpan{start: i, end: declEnd}
		}
	}

	// Cross-line shadowing & stdlib-shadowing checks across ALL of Onnx.lean.
	crossDeclCounts := make(map[string]int)
	for _, m := range anyDeclHeadRe.FindAllStringSubmatch(crossCode, -1) {
		fullName := m[1]
		if strings.Contains(fullName, "_root_.") || strings.HasPrefix(fullName, "_root_") {
			return fmt.Errorf("%s: forbidden `_root_` declaration `%s` in Onnx.lean", legacyOnnxPath, fullName)
		}
		if stdlibShadowPrefixRe.MatchString(fullName) {
			return fmt.Errorf("%s: forbidden core/stdlib shadowing declaration `%s` in Onnx.lean", legacyOnnxPath, fullName)
		}
		if strings.HasPrefix(fullName, "OnnxNode.") || strings.Contains(fullName, ".OnnxNode.") {
			return fmt.Errorf("%s: forbidden qualified `OnnxNode.*` declaration `%s` outside pinned `namespace OnnxNode` in Onnx.lean", legacyOnnxPath, fullName)
		}
		baseName := fullName
		if dot := strings.LastIndex(fullName, "."); dot >= 0 {
			baseName = fullName[dot+1:]
		}
		if onnxNeverShadowSet[baseName] || onnxNeverShadowSet[fullName] {
			return fmt.Errorf("%s: forbidden core/stdlib shadowing declaration `%s` in Onnx.lean", legacyOnnxPath, fullName)
		}
		if onnxPinnedSet[fullName] {
			crossDeclCounts[fullName]++
		} else if onnxPinnedSet[baseName] {
			return fmt.Errorf("%s: forbidden qualified declaration shadowing `%s` (%q) in Onnx.lean", legacyOnnxPath, baseName, fullName)
		}
	}
	for name, cnt := range crossDeclCounts {
		if cnt != topDeclCounts[name] {
			return fmt.Errorf("%s: forbidden cross-line or non-canonical declaration shadowing `%s` in Onnx.lean", legacyOnnxPath, name)
		}
	}
	for _, kwRe := range []*regexp.Regexp{letKeywordRe, haveKeywordRe} {
		for _, loc := range kwRe.FindAllStringIndex(crossCode, -1) {
			rest := crossCode[loc[1]:]
			endIdx := len(rest)
			for _, sep := range []string{":", "←", ";", "|"} {
				if idx := strings.Index(rest, sep); idx >= 0 && idx < endIdx {
					endIdx = idx
				}
			}
			lhs := rest[:endIdx]
			for _, name := range onnxAllProtected {
				if containsProtectedToken(lhs, name) {
					return fmt.Errorf("%s: forbidden `let`/`have` binding shadowing `%s` in Onnx.lean", legacyOnnxPath, name)
				}
			}
		}
	}
	for _, loc := range funKeywordRe.FindAllStringIndex(crossCode, -1) {
		rest := crossCode[loc[1]:]
		endIdx := len(rest)
		if idx := strings.Index(rest, "=>"); idx >= 0 {
			endIdx = idx
		}
		params := rest[:endIdx]
		for _, name := range onnxAllProtected {
			if containsProtectedToken(params, name) {
				return fmt.Errorf("%s: forbidden `fun` parameter shadowing `%s` in Onnx.lean", legacyOnnxPath, name)
			}
		}
	}
	for _, m := range typedBinderRe.FindAllStringSubmatch(crossCode, -1) {
		for _, tok := range strings.Fields(m[1]) {
			if onnxProtectedSet[tok] {
				return fmt.Errorf("%s: forbidden parameter binder shadowing `%s` in Onnx.lean", legacyOnnxPath, tok)
			}
		}
	}
	for _, loc := range forKeywordRe.FindAllStringIndex(crossCode, -1) {
		rest := crossCode[loc[1]:]
		inLoc := inKeywordRe.FindStringIndex(rest)
		if inLoc == nil {
			continue
		}
		binderSeg := rest[:inLoc[0]]
		if strings.ContainsAny(binderSeg, ";") || strings.Contains(binderSeg, ":=") || strings.Contains(binderSeg, "←") {
			continue
		}
		for _, name := range onnxAllProtected {
			if containsProtectedToken(binderSeg, name) {
				return fmt.Errorf("%s: forbidden `for` loop binder shadowing `%s` in Onnx.lean", legacyOnnxPath, name)
			}
		}
	}
	if err := checkCrossLineMatchArmShadowing(crossWithQuotes, onnxAllProtected, legacyOnnxPath); err != nil {
		return err
	}

	// v12 P0-2 + P0-3: Pin ALL 17 protobuf decode pipeline definitions as REQUIRED in Onnx.lean.
	pinnedPipeline := []struct {
		name string
		body string
	}{
		{"wireVarint", canonicalOnnxWireVarint},
		{"wireFixed64", canonicalOnnxWireFixed64},
		{"wireBytes", canonicalOnnxWireBytes},
		{"wireFixed32", canonicalOnnxWireFixed32},
		{"maxProtoDepth", canonicalOnnxMaxProtoDepth},
		{"ProtoCursor", canonicalOnnxProtoCursor},
		{"ProtoCursor.done", canonicalOnnxProtoCursorDone},
		{"ProtoCursor.remaining", canonicalOnnxProtoCursorRemaining},
		{"readVarint", canonicalOnnxReadVarint},
		{"nextTag", canonicalOnnxNextTag},
		{"readProtoBytes", canonicalOnnxReadProtoBytes},
		{"readProtoString", canonicalOnnxReadProtoString},
		{"skipField", canonicalOnnxSkipField},
		{"decodeGraphProto", canonicalOnnxDecodeGraphProto},
		{"decodeNodeProto", canonicalOnnxDecodeNodeProto},
		{"parseOnnx", canonicalOnnxParseOnnx},
		{"loadOnnx", canonicalOnnxLoadOnnx},
	}
	for _, fn := range pinnedPipeline {
		sp, ok := topDecls[fn.name]
		if !ok {
			return fmt.Errorf("%s: missing required pinned protobuf definition `%s` in Onnx.lean", legacyOnnxPath, fn.name)
		}
		norm := strings.Join(strings.Fields(strings.Join(lexed.rawLines[sp.start:sp.end], "\n")), " ")
		if norm != fn.body {
			return fmt.Errorf("%s:%d: `%s` in Onnx.lean does not match pinned canonical definition", legacyOnnxPath, sp.start+1, fn.name)
		}
	}

	// v13 P0-1: Pin the entire `namespace OnnxNode ... end OnnxNode` accessor block (all 7 methods)
	// so no `OnnxNode.*` method can be modified or added.
	onnxNodeNsStart := -1
	onnxNodeNsEnd := -1
	for i := 0; i < len(lexed.codeLines); i++ {
		if lexed.startInStr[i] || len(lexed.codeLines[i]) == 0 || unicode.IsSpace(rune(lexed.codeLines[i][0])) {
			continue
		}
		normLine := strings.Join(strings.Fields(lexed.codeLines[i]), " ")
		if normLine == "namespace OnnxNode" {
			if onnxNodeNsStart >= 0 {
				return fmt.Errorf("%s:%d: duplicate `namespace OnnxNode` block in Onnx.lean", legacyOnnxPath, i+1)
			}
			onnxNodeNsStart = i
			for j := i + 1; j < len(lexed.codeLines); j++ {
				if lexed.startInStr[j] || len(lexed.codeLines[j]) == 0 || unicode.IsSpace(rune(lexed.codeLines[j][0])) {
					continue
				}
				if strings.Join(strings.Fields(lexed.codeLines[j]), " ") == "end OnnxNode" {
					onnxNodeNsEnd = j + 1
					break
				}
			}
		}
	}
	if onnxNodeNsStart < 0 || onnxNodeNsEnd < 0 {
		return fmt.Errorf("%s: missing required pinned `namespace OnnxNode ... end OnnxNode` accessor block in Onnx.lean", legacyOnnxPath)
	}
	onnxNodeNsNorm := strings.Join(strings.Fields(strings.Join(lexed.rawLines[onnxNodeNsStart:onnxNodeNsEnd], "\n")), " ")
	if onnxNodeNsNorm != canonicalOnnxNodeNamespace {
		return fmt.Errorf("%s:%d: `namespace OnnxNode` accessor methods in Onnx.lean do not match pinned canonical definition", legacyOnnxPath, onnxNodeNsStart+1)
	}

	// Enforce strict occurrence allowlist for `decodeNodeProto`, `decodeGraphProto`, and `parseOnnx`
	// across ALL of Onnx.lean (outside comments/strings).
	graphSpan := topDecls["decodeGraphProto"]
	nodeSpan := topDecls["decodeNodeProto"]
	parseSpan := topDecls["parseOnnx"]
	loadSpan := topDecls["loadOnnx"]
	for i, mline := range lexed.maskLines {
		rtrim := strings.TrimSpace(lexed.rawLines[i])
		mtrim := strings.TrimSpace(mline)
		if c := countProtectedToken(mline, "decodeNodeProto"); c > 0 {
			isDef := !lexed.startInStr[i] && c == 1 && i == nodeSpan.start
			isCall := !lexed.startInStr[i] && c == 1 && i > graphSpan.start && i < graphSpan.end && mtrim == "let nd ← decodeNodeProto sub d"
			if !isDef && !isCall {
				return fmt.Errorf("%s:%d: unauthorized occurrence of `decodeNodeProto` in Onnx.lean: %q", legacyOnnxPath, i+1, rtrim)
			}
		}
		if c := countProtectedToken(mline, "decodeGraphProto"); c > 0 {
			isDef := !lexed.startInStr[i] && c == 1 && i == graphSpan.start
			isParseCall := !lexed.startInStr[i] && c == 1 && i > parseSpan.start && i < parseSpan.end && mtrim == "let g ← decodeGraphProto sub maxProtoDepth"
			isAttrCall := !lexed.startInStr[i] && c == 1 && mtrim == "let _ ← decodeGraphProto sub d"
			if !isDef && !isParseCall && !isAttrCall {
				return fmt.Errorf("%s:%d: unauthorized occurrence of `decodeGraphProto` in Onnx.lean: %q", legacyOnnxPath, i+1, rtrim)
			}
		}
		if c := countProtectedToken(mline, "parseOnnx"); c > 0 {
			isDef := !lexed.startInStr[i] && c == 1 && i == parseSpan.start
			isLoadCall := !lexed.startInStr[i] && c == 1 && i > loadSpan.start && i < loadSpan.end && mtrim == "return parseOnnx data"
			if !isDef && !isLoadCall {
				return fmt.Errorf("%s:%d: unauthorized occurrence of `parseOnnx` in Onnx.lean: %q", legacyOnnxPath, i+1, rtrim)
			}
		}
	}

	if len(opTypeFieldLines) != 1 {
		return fmt.Errorf("%s: expected exactly 1 `opType : String := \"\"` field declaration in Onnx.lean, got %d", legacyOnnxPath, len(opTypeFieldLines))
	}
	if len(opTypeAssignLines) != 1 || opTypeAssignLines[0] <= nodeSpan.start || opTypeAssignLines[0] >= nodeSpan.end {
		return fmt.Errorf("%s: `nd := { nd with opType := s }` must appear exactly once, strictly inside `decodeNodeProto` (got %d occurrence(s))",
			legacyOnnxPath, len(opTypeAssignLines))
	}
	return nil
}

// extractLegacyLowerOps extracts:
//   - lowerOps:   sorted, deduplicated ONNX opType strings dispatched directly in decodeOnnxToHighGraph
//   - outsideOps: sorted, deduplicated ONNX opType strings matched in helper functions outside
//     decodeOnnxToHighGraph in Vane/Frontend/Lower.lean
//
// while enforcing all fail-closed lexer, guillemet, shadowing, match-arm, region, Layer A pre-match
// `nd`/`ctx`/`lbl`/`g.nodes`/`try-catch` audit, and Layer B whole-file `opType`/`OnnxNode` audit invariants.
func extractLegacyLowerOps(src, rel string) (lowerOps []string, outsideOps []string, extraErrs []string, err error) {
	lexed, err := lexLeanDual(src, rel)
	if err != nil {
		return nil, nil, nil, err
	}
	if err := rejectGuillemets(lexed.maskLines, rel); err != nil {
		return nil, nil, nil, err
	}
	if err := rejectForbiddenInstancesAndSyntax(lexed.codeLines, lexed.rawLines, rel); err != nil {
		return nil, nil, nil, err
	}
	allRaw := lexed.rawLines
	allMask := lexed.maskLines
	allCode := lexed.codeLines
	allStartInStr := lexed.startInStr
	allCloseStrRune := lexed.closeStrRune
	allHasMultiLineStr := lexed.hasMultiLineStr
	allHasNestedInterp := lexed.hasNestedInterp

	startLine := -1
	for i, mline := range allMask {
		if allStartInStr[i] {
			continue
		}
		if decodeFnDefRe.MatchString(mline) {
			if startLine >= 0 {
				return nil, nil, nil, fmt.Errorf("%s: multiple `def decodeOnnxToHighGraph` declarations found", rel)
			}
			startLine = i
		}
	}
	if startLine < 0 {
		return nil, nil, nil, fmt.Errorf("%s: missing `def decodeOnnxToHighGraph`", rel)
	}
	endLine := len(allMask)
	for i := startLine + 1; i < len(allMask); i++ {
		if allStartInStr[i] {
			continue
		}
		if len(allMask[i]) > 0 && !unicode.IsSpace(rune(allMask[i][0])) && topLevelDeclRe.MatchString(allMask[i]) {
			endLine = i
			break
		}
	}
	fnRaw := allRaw[startLine:endLine]
	fnMask := allMask[startLine:endLine]
	fnCode := allCode[startLine:endLine]
	fnStartInStr := allStartInStr[startLine:endLine]
	fnCloseStrRune := allCloseStrRune[startLine:endLine]
	fnHasMultiLineStr := allHasMultiLineStr[startLine:endLine]
	fnHasNestedInterp := allHasNestedInterp[startLine:endLine]

	// v12 P0-4: Immediately reject nested string interpolations (`strDepth > 1` / `s!"...{s!"..."}..."`)
	// anywhere inside decodeOnnxToHighGraph.
	for i, nestedInterp := range fnHasNestedInterp {
		if nestedInterp {
			return nil, nil, nil, fmt.Errorf("%s: nested string interpolation inside decodeOnnxToHighGraph (line +%d) is forbidden: %q",
				rel, i+1, strings.TrimSpace(fnRaw[i]))
		}
	}

	opSet := make(map[string]bool)
	extractCmpOps := func(re *regexp.Regexp, maskLine, rawLine string) {
		for _, loc := range re.FindAllStringSubmatchIndex(maskLine, -1) {
			if len(loc) < 4 {
				continue
			}
			if strings.Contains(maskLine[loc[2]:loc[3]], "{") {
				continue
			}
			lit := sliceByRuneRange(rawLine, loc[2], loc[3], maskLine)
			if lit != "" {
				opSet[lit] = true
			}
		}
	}
	for i := range fnMask {
		extractCmpOps(opTypeCmpFwdMaskRe, fnMask[i], fnRaw[i])
		extractCmpOps(opTypeCmpRevMaskRe, fnMask[i], fnRaw[i])
	}

	type nestedMatch struct {
		stmtCol         int
		armCol          int
		openDepth       int
		allowStringArms bool
	}
	var blocks []matchBlock

	for i := 0; i < len(fnMask); i++ {
		loc := matchOpTypeStartRe.FindStringIndex(fnMask[i])
		if loc == nil {
			continue
		}
		matchCol := leadingSpaces(fnMask[i])
		blk := matchBlock{lineIdx: i, matchCol: matchCol, armCol: -1, catchStart: -1}
		restRaw, restMask, restCode := trimSpaceAligned(
			sliceByRuneRange(fnRaw[i], loc[1], len(fnMask[i]), fnMask[i]),
			fnMask[i][loc[1]:],
			sliceByRuneRange(fnCode[i], loc[1], len(fnMask[i]), fnMask[i]),
		)
		hadInlineArms := false
		inPat := false
		patOps := 0
		if restMask != "" {
			hadInlineArms = true
			blk.armCol = matchCol
			rawParts, maskParts, codeParts := splitTopLevelPipes(restRaw, restMask, restCode)
			var err error
			inPat, patOps, err = parseInlineMatchArms(rawParts, maskParts, codeParts, 0, i, opSet, &blk, rel)
			if err != nil {
				return nil, nil, nil, err
			}
		}

		j := i + 1
		for j < len(fnMask) && !fnStartInStr[j] && strings.TrimSpace(fnMask[j]) == "" {
			j++
		}
		if !hadInlineArms {
			if j >= len(fnMask) || fnStartInStr[j] || !strings.HasPrefix(strings.TrimSpace(fnMask[j]), "|") {
				return nil, nil, nil, fmt.Errorf("%s: `match nd.opType with` at line +%d has no pattern arms", rel, i+1)
			}
			blk.armCol = leadingSpaces(fnMask[j])
		} else if j < len(fnMask) && !fnStartInStr[j] && (inPat || (strings.HasPrefix(strings.TrimSpace(fnMask[j]), "|") && leadingSpaces(fnMask[j]) >= matchCol)) {
			if strings.HasPrefix(strings.TrimSpace(fnMask[j]), "|") {
				blk.armCol = leadingSpaces(fnMask[j])
			}
		} else {
			blocks = append(blocks, blk)
			continue
		}

		armCol := blk.armCol
		inCatchBody := false
		var nested []nestedMatch
		delimDepth := 0
		if hadInlineArms {
			delimDepth, _, _ = scanDelimAndTopPipe(restCode, 0)
		}

		popNestedForCol := func(col int, startsPipe bool) {
			for len(nested) > 0 {
				top := nested[len(nested)-1]
				if top.armCol >= 0 {
					if col < top.armCol || (col <= top.armCol && !startsPipe) || (col <= top.stmtCol && !startsPipe) {
						nested = nested[:len(nested)-1]
						continue
					}
				} else {
					if col < top.stmtCol || (col <= top.stmtCol && !startsPipe) {
						nested = nested[:len(nested)-1]
						continue
					}
				}
				break
			}
		}

		popNestedForDepth := func(depth int) {
			for len(nested) > 0 && depth < nested[len(nested)-1].openDepth {
				nested = nested[:len(nested)-1]
			}
		}

		pushNestedMatch := func(maskTrim, rawTrim string, lineCol, lineIdx, curDepth int) error {
			if !openEndedMatchWithRe.MatchString(maskTrim) {
				return fmt.Errorf("%s: non-canonical open-ended `match ... with` at line +%d is forbidden: %q", rel, lineIdx+1, rawTrim)
			}
			if lineCol <= armCol {
				return fmt.Errorf("%s: nested `match ... with` at line +%d (col %d <= armCol %d) is forbidden: %q", rel, lineIdx+1, lineCol, armCol, rawTrim)
			}
			nested = append(nested, nestedMatch{
				stmtCol:         lineCol,
				armCol:          -1,
				openDepth:       curDepth,
				allowStringArms: allowedNestedStrMatchRe.MatchString(maskTrim),
			})
			return nil
		}

		isAllowedLetThrowLine := func(rawStr, maskStr, codeStr string) bool {
			if !strings.HasPrefix(codeStr, "let ") || strings.Contains(codeStr, "=>") {
				return false
			}
			_, _, parts := splitTopLevelPipes(rawStr, maskStr, codeStr)
			return len(parts) == 2 && strings.HasPrefix(strings.TrimSpace(parts[1]), "throw ")
		}

		for ; j < len(fnMask); j++ {
			if fnStartInStr[j] {
				if inCatchBody {
					blk.catchBody = append(blk.catchBody, fnRaw[j])
				} else if fnCloseStrRune[j] >= 0 {
					cr := []rune(fnCode[j])
					if fnCloseStrRune[j]+1 < len(cr) {
						afterCode := string(cr[fnCloseStrRune[j]+1:])
						// P1-4: Reject ANY standalone `|` after closing multi-line string quote,
						// even if `=>` is on a subsequent line!
						if containsStandalonePipe(afterCode) {
							return nil, nil, nil, fmt.Errorf("%s: standalone `|` after closing multi-line string quote at line +%d is forbidden: %q",
								rel, j+1, strings.TrimSpace(fnRaw[j]))
						}
						if rawOpenEndedMatchWithRe.MatchString(afterCode) || ifThenMatchWithRe.MatchString(afterCode) {
							return nil, nil, nil, fmt.Errorf("%s: `match ... with` after closing multi-line string quote at line +%d is forbidden: %q",
								rel, j+1, strings.TrimSpace(fnRaw[j]))
						}
						var minD int
						delimDepth, minD, _ = scanDelimAndTopPipe(afterCode, delimDepth)
						popNestedForDepth(minD)
					}
				}
				continue
			}
			rawTrim, maskTrim, codeTrim := trimSpaceAligned(fnRaw[j], fnMask[j], fnCode[j])
			if maskTrim == "" {
				continue
			}
			col := leadingSpaces(fnMask[j])
			prevDepth := delimDepth
			var minDepth int
			var hasTopPipe bool
			delimDepth, minDepth, hasTopPipe = scanDelimAndTopPipe(fnCode[j], delimDepth)
			// Pop any parenthesized/bracketed nested match whose enclosing delimiter already closed
			// before this line began.
			popNestedForDepth(prevDepth)
			if !inPat && col < armCol {
				if prevDepth == 0 {
					break
				}
				// Inside a multi-line parenthesized/bracketed/braced expression, Lean 4 allows
				// col < armCol without ending the enclosing match. Do not break early, and reject
				// any top-level `|` appearing after the closing delimiter on this line.
				if hasTopPipe {
					return nil, nil, nil, fmt.Errorf("%s: standalone `|` after closing delimiter at line +%d (col %d < armCol %d) is forbidden: %q",
						rel, j+1, col, armCol, rawTrim)
				}
				if rawOpenEndedMatchWithRe.MatchString(codeTrim) || ifThenMatchWithRe.MatchString(codeTrim) {
					return nil, nil, nil, fmt.Errorf("%s: `match ... with` at under-indented line +%d (col %d < armCol %d) is forbidden: %q",
						rel, j+1, col, armCol, rawTrim)
				}
				popNestedForDepth(minDepth)
				if inCatchBody {
					blk.catchBody = append(blk.catchBody, fnRaw[j])
				}
				continue
			}

			// v11 P0-3a: Forbid `if ... then ... match ... with` anywhere inside primary match.
			if ifThenMatchWithRe.MatchString(codeTrim) {
				return nil, nil, nil, fmt.Errorf("%s: forbidden `if ... then ... match ... with` inside primary match at line +%d: %q",
					rel, j+1, rawTrim)
			}

			startsPipe := strings.HasPrefix(codeTrim, "|") && !strings.HasPrefix(codeTrim, "|>") && !strings.HasPrefix(codeTrim, "||")
			if !inPat {
				popNestedForCol(col, startsPipe)
			}

			isPrimaryArmLine := false
			if col == armCol && startsPipe {
				nested = nil
				isPrimaryArmLine = true
			} else if !inPat && col > armCol && startsPipe {
				if len(nested) > 0 {
					top := nested[len(nested)-1]
					topOpenDepth := top.openDepth
					// P1-2 (v5): Catch closing a parenthesized nested match followed by a top-level `|`
					// even when the line re-opens a delimiter (`| false => pure ()) | "SneakyOp" => (`).
					if (minDepth < topOpenDepth || topOpenDepth > 0) && hasTopPipe {
						return nil, nil, nil, fmt.Errorf("%s: standalone `|` after closing delimiter on nested arm line +%d is forbidden: %q",
							rel, j+1, rawTrim)
					}
					// v11 P0-3d: Forbid `else` at enclosing depth on any nested `|` arm line so a nested
					// arm cannot close an inner match and open an `else do` block.
					if hasWordAtDepth(fnCode[j], prevDepth, topOpenDepth, elseWordRe) {
						return nil, nil, nil, fmt.Errorf("%s: forbidden `else` on nested match arm line +%d: %q",
							rel, j+1, rawTrim)
					}
					afterPipe := strings.TrimSpace(codeTrim[1:])
					isLetThrow := strings.HasPrefix(afterPipe, "throw ") && !strings.Contains(codeTrim, "=>")
					if top.armCol >= 0 && col > top.armCol {
						if isLetThrow {
							popNestedForDepth(minDepth)
							continue
						}
						return nil, nil, nil, fmt.Errorf("%s: over-indented `|` arm at line +%d (col %d > nested armCol %d) outside any nested `match ... with`: %q",
							rel, j+1, col, top.armCol, rawTrim)
					}
					// v11 P0-3e: Reject string-literal `|` arms inside unaudited nested matches.
					if !isLetThrow && nestedStringPatRe.MatchString(maskTrim) && !top.allowStringArms {
						return nil, nil, nil, fmt.Errorf("%s: string-literal `|` arm inside unaudited nested match at line +%d is forbidden: %q",
							rel, j+1, rawTrim)
					}
					if nested[len(nested)-1].armCol < 0 {
						nested[len(nested)-1].armCol = col
					}
					popNestedForDepth(minDepth)
					if rawOpenEndedMatchWithRe.MatchString(codeTrim) {
						return nil, nil, nil, fmt.Errorf("%s: open-ended `match ... with` on nested arm line +%d is forbidden: %q",
							rel, j+1, rawTrim)
					}
					continue
				}
				afterPipe := strings.TrimSpace(codeTrim[1:])
				if strings.HasPrefix(afterPipe, "throw ") && !strings.Contains(codeTrim, "=>") {
					popNestedForDepth(minDepth)
					continue
				}
				return nil, nil, nil, fmt.Errorf("%s: misaligned or over-indented `|` arm at line +%d (col %d > armCol %d) outside any nested `match ... with`: %q",
					rel, j+1, col, armCol, rawTrim)
			}

			if isPrimaryArmLine {
				if inCatchBody {
					inCatchBody = false
				}
				if !inPat {
					patOps = 0
				}
				inPat = true
			}

			if inPat {
				arrow := strings.Index(codeTrim, "=>")
				if arrow >= 0 {
					patRaw := sliceByRuneRange(rawTrim, 0, arrow, codeTrim)
					patMask := sliceByRuneRange(maskTrim, 0, arrow, codeTrim)
					patCode := codeTrim[:arrow]
					qops, isCatch, err := extractStrictPatternOps(patRaw, patMask, patCode, patOps == 0, rel, j+1)
					if err != nil {
						return nil, nil, nil, err
					}
					for _, op := range qops {
						opSet[op] = true
						patOps++
					}
					afterArrowRaw, afterArrowMask, afterArrowCode := trimSpaceAligned(
						sliceByRuneRange(rawTrim, arrow+2, len(codeTrim), codeTrim),
						sliceByRuneRange(maskTrim, arrow+2, len(codeTrim), codeTrim),
						codeTrim[arrow+2:],
					)
					inPat = false
					if isCatch {
						blk.hasCatch = true
						blk.catchStart = j
						inCatchBody = true
						if afterArrowRaw != "" {
							blk.catchBody = append(blk.catchBody, afterArrowRaw)
						}
					} else {
						// v11 P0-3a: On a primary arm header line, FORBID `match ... with` on the
						// same line after `=>` (eliminating `| "Conv" => if false then match () with`
						// and all primary-arm-line nested-stack desyncs).
						if anyMatchWithRe.MatchString(afterArrowCode) {
							return nil, nil, nil, fmt.Errorf("%s: `match ... with` on primary arm header line +%d after `=>` is forbidden: %q",
								rel, j+1, rawTrim)
						}
						rawParts, maskParts, codeParts := splitTopLevelPipes(afterArrowRaw, afterArrowMask, afterArrowCode)
						if len(maskParts) > 1 {
							openP, openOps, err := parseInlineMatchArms(rawParts, maskParts, codeParts, 1, j, opSet, &blk, rel)
							if err != nil {
								return nil, nil, nil, err
							}
							if openP {
								inPat = true
								patOps = openOps
							} else {
								popNestedForDepth(minDepth)
							}
						} else {
							popNestedForDepth(minDepth)
						}
					}
				} else {
					qops, _, err := extractStrictPatternOps(rawTrim, maskTrim, codeTrim, false, rel, j+1)
					if err != nil {
						return nil, nil, nil, err
					}
					for _, op := range qops {
						opSet[op] = true
						patOps++
					}
				}
				continue
			} else if inCatchBody {
				blk.catchBody = append(blk.catchBody, fnRaw[j])
				popNestedForDepth(minDepth)
				continue
			}

			// P1-1 (v5): Ordinary body line (`!inPat && !startsPipe && !inCatchBody && col >= armCol`).
			// Reject any top-level standalone `|` UNLESS it is an audited `let ... | throw ...` line.
			if hasTopPipe && !isAllowedLetThrowLine(rawTrim, maskTrim, codeTrim) {
				return nil, nil, nil, fmt.Errorf("%s: standalone `|` on body line +%d is forbidden: %q",
					rel, j+1, rawTrim)
			}
			popNestedForDepth(minDepth)
			if rawOpenEndedMatchWithRe.MatchString(codeTrim) {
				// v11 P0-3b/c: Only clean canonical open-ended `match ... with` lines strictly
				// indented past `armCol` may push onto `nested`; all others fail closed.
				if err := pushNestedMatch(maskTrim, rawTrim, col, j, delimDepth); err != nil {
					return nil, nil, nil, err
				}
			}
		}
		blocks = append(blocks, blk)
	}

	if len(blocks) == 0 {
		return nil, nil, nil, fmt.Errorf("%s: no `match nd.opType with` dispatch found in decodeOnnxToHighGraph", rel)
	}

	primary := blocks[0]
	for _, b := range blocks[1:] {
		if b.armCol < primary.armCol {
			primary = b
		}
	}
	if !primary.hasCatch {
		return nil, nil, nil, fmt.Errorf("%s: primary `match nd.opType with` is missing a fail-closed catch-all arm", rel)
	}
	if err := validateCatchAllBody(primary.catchBody, rel); err != nil {
		return nil, nil, nil, err
	}

	validMatchLines := map[int]bool{primary.lineIdx: true}
	for _, b := range blocks {
		if b.lineIdx == primary.lineIdx {
			continue
		}
		if !(b.lineIdx > primary.lineIdx && b.lineIdx < primary.catchStart) {
			return nil, nil, nil, fmt.Errorf("%s: secondary `match nd.opType with` at line +%d is outside explicit legacy arms of primary match (lines +%d..+%d)",
				rel, b.lineIdx+1, primary.lineIdx+1, primary.catchStart+1)
		}
		validMatchLines[b.lineIdx] = true
	}

	if err := auditOpTypeUses(fnRaw, fnMask, fnCode, primary.lineIdx, primary.catchStart, validMatchLines, rel); err != nil {
		return nil, nil, nil, err
	}

	// Layer A: Strict pre-match & post-catch-all `nd` / `ctx` / `lbl` / `g.nodes` / `g` / `model` / `try-catch` audit inside decodeOnnxToHighGraph.
	forLoopLine, err := auditPreMatchNodeUses(fnRaw, fnMask, fnCode, fnStartInStr, primary.lineIdx, primary.catchStart, rel)
	if err != nil {
		return nil, nil, nil, err
	}

	// P0-1 + P0-3 + P0-6: Shadowing ban across all of Lower.lean (including post-quote and cross-line binders).
	forLoopAbs := -1
	if forLoopLine >= 0 {
		forLoopAbs = startLine + forLoopLine
	}
	if err := auditLowerShadowing(allRaw, allMask, allCode, allStartInStr, allCloseStrRune, startLine, endLine, forLoopAbs, rel); err != nil {
		return nil, nil, nil, err
	}

	// v12 P0-1: Pin exact `import` and `open` statements of Vane/Frontend/Lower.lean.
	isUnitDecode := decodeFnHeaderUnitRe.MatchString(strings.Join(strings.Fields(allMask[startLine]), " "))
	allowedLowerImports := map[string]bool{
		"public import Vane.Frontend.Onnx":        true,
		"import Vane.Frontend.VerifiedOp":         true,
		"import Vane.Frontend.VerifiedOpWave2":    true,
		"import Vane.Frontend.VerifiedOpWave3":    true,
		"import Vane.Frontend.VerifiedOpWave4":    true,
		"import Vane.Frontend.VerifiedOpWave5":    true,
		"import Vane.Frontend.VerifiedOpWave6":    true,
		"import Vane.Backend.LayoutSelect":        true,
		"import Vane.IR.Pipeline":                 true,
		"public import Vane.Frontend.SafeTensors": true,
		"public import Vane.Graph":                true,
	}
	allowedLowerOpens := map[string]bool{
		"open Vane.Binary":                   true,
		"open Vane.Float16":                  true,
		"open Vane.TaskStream":               true,
		"open Vane.Tiling":                   true,
		"open Vane.Quant":                    true,
		"open Vane.Pe":                       true,
		"open Vane.Lut":                      true,
		"open Vane.Pool":                     true,
		"open Vane.Conv":                     true,
		"open Vane.View":                     true,
		"open Vane.Matmul":                   true,
		"open Vane.Graph":                    true,
		"open Vane.Frontend.SafeTensors":     true,
		"open Vane.Frontend.Onnx":            true,
		"open Vane.Frontend.VerifiedOp":      true,
		"open Vane.Frontend.VerifiedOpWave2": true,
		"open Vane.Frontend.VerifiedOpWave3": true,
		"open Vane.Frontend.VerifiedOpWave4": true,
		"open Vane.Frontend.VerifiedOpWave5": true,
		"open Vane.Frontend.VerifiedOpWave6": true,
		"open Vane.IR":                       true,
		"open Vane.Ane":                      true,
		"open Vane.Machine":                  true,
		"open Vane.Backend.LayoutSelect":     true,
		"open Vane.Backend.SyncAndEmit":      true,
	}
	var reqLowerImports, reqLowerOpens []string
	if !isUnitDecode {
		reqLowerImports = []string{"import Vane.Frontend.VerifiedOp"}
		reqLowerOpens = []string{"open Vane.Frontend.VerifiedOp"}
	}
	if err := auditImportsAndOpens(allRaw, allMask, allCode, allStartInStr, allowedLowerImports, allowedLowerOpens, reqLowerImports, reqLowerOpens, rel); err != nil {
		return nil, nil, nil, err
	}

	// Layer B: Whole-file `Lower.lean` audit outside decodeOnnxToHighGraph (opType + OnnxNode destructuring).
	outsideOps, err = auditLowerOutsideDecode(allRaw, allMask, allCode, allStartInStr, startLine, endLine, rel)
	if err != nil {
		return nil, nil, nil, err
	}

	// v10 P0-1: Strict occurrence allowlist across ALL of Lower.lean for verified lowering & entry-point symbols.
	if err := auditProtectedSymbolOccurrences(allRaw, allMask, allStartInStr, startLine, startLine+primary.lineIdx, rel); err != nil {
		return nil, nil, nil, err
	}

	// v12 P0-4: Record multi-line string literals inside decodeOnnxToHighGraph as fail-closed errors
	// (reported alongside any extracted unverified op errors in cmdLegacyRatchet).
	for i, isML := range fnHasMultiLineStr {
		if isML {
			extraErrs = append(extraErrs, fmt.Sprintf("%s: multi-line string literal inside decodeOnnxToHighGraph (line +%d) is forbidden", rel, i+1))
			break
		}
	}

	ops := make([]string, 0, len(opSet))
	for op := range opSet {
		ops = append(ops, op)
	}
	sort.Strings(ops)
	return ops, outsideOps, extraErrs, nil
}

// extractVerifiedOps extracts the sorted, deduplicated list of ONNX opType strings
// from `def verifiedOnnxOps` in Vane/Frontend/VerifiedOp.lean, failing closed if the
// RHS contains anything other than a single `#[ "Op1", "Op2", ... ]` string-array literal.
func extractVerifiedOps(src, rel string) ([]string, error) {
	return extractVerifiedOpsNamed(src, rel, "verifiedOnnxOps", verifiedDefRe)
}

func extractVerifiedOpsNamed(src, rel, defName string, defRe *regexp.Regexp) ([]string, error) {
	lexed, err := lexLeanDual(src, rel)
	if err != nil {
		return nil, err
	}
	if err := rejectGuillemets(lexed.maskLines, rel); err != nil {
		return nil, err
	}
	if err := rejectForbiddenInstancesAndSyntax(lexed.codeLines, lexed.rawLines, rel); err != nil {
		return nil, err
	}
	crossCode := collapseMaskWhitespace(lexed.codeLines, false)
	for _, m := range anyDeclHeadRe.FindAllStringSubmatch(crossCode, -1) {
		fullName := m[1]
		if strings.Contains(fullName, "_root_.") || strings.HasPrefix(fullName, "_root_") {
			return nil, fmt.Errorf("%s: forbidden `_root_` declaration `%s`", rel, fullName)
		}
		if stdlibShadowPrefixRe.MatchString(fullName) {
			return nil, fmt.Errorf("%s: forbidden core/stdlib shadowing declaration `%s`", rel, fullName)
		}
	}
	rawLines := lexed.rawLines
	maskLines := lexed.maskLines
	codeLines := lexed.codeLines
	startInStr := lexed.startInStr

	startLine := -1
	for i, line := range maskLines {
		if startInStr[i] {
			continue
		}
		if defRe.MatchString(line) {
			if startLine >= 0 {
				return nil, fmt.Errorf("%s: multiple `def %s` declarations found", rel, defName)
			}
			startLine = i
		}
	}
	if startLine < 0 {
		return nil, fmt.Errorf("%s: missing `def %s`", rel, defName)
	}
	endLine := len(maskLines)
	for i := startLine + 1; i < len(maskLines); i++ {
		if startInStr[i] {
			continue
		}
		if len(maskLines[i]) > 0 && !unicode.IsSpace(rune(maskLines[i][0])) && topLevelDeclRe.MatchString(maskLines[i]) {
			endLine = i
			break
		}
	}
	declText := strings.Join(rawLines[startLine:endLine], "\n")
	declCode := strings.Join(codeLines[startLine:endLine], "\n")
	assignIdx := strings.Index(declCode, ":=")
	if assignIdx < 0 {
		return nil, fmt.Errorf("%s: `def %s` missing `:=`", rel, defName)
	}
	rhs := strings.TrimSpace(sliceByRuneRange(declText, assignIdx+2, len(declCode), declCode))
	if !strings.HasPrefix(rhs, "#[") || !strings.HasSuffix(rhs, "]") {
		return nil, fmt.Errorf("%s: `def %s` RHS must be a single `#[ ... ]` array literal of strings", rel, defName)
	}
	inner := strings.TrimSpace(rhs[2 : len(rhs)-1])
	if inner == "" {
		return nil, fmt.Errorf("%s: `%s` is empty; refusing to pass an empty verified registry", rel, defName)
	}

	var ops []string
	i := 0
	for i < len(inner) {
		for i < len(inner) && unicode.IsSpace(rune(inner[i])) {
			i++
		}
		if i >= len(inner) {
			break
		}
		if inner[i] != '"' {
			return nil, fmt.Errorf("%s: `def %s` must contain only quoted string literals (unexpected token near %q)", rel, defName, inner[i:])
		}
		j := i + 1
		for j < len(inner) && inner[j] != '"' {
			if inner[j] == '\\' {
				return nil, fmt.Errorf("%s: escaped character not allowed in %s entry", rel, defName)
			}
			j++
		}
		if j >= len(inner) {
			return nil, fmt.Errorf("%s: unterminated string literal in %s", rel, defName)
		}
		ops = append(ops, inner[i+1:j])
		i = j + 1
		for i < len(inner) && unicode.IsSpace(rune(inner[i])) {
			i++
		}
		if i < len(inner) {
			if inner[i] != ',' {
				return nil, fmt.Errorf("%s: `def %s` must be a pure `#[...]` literal (unexpected trailing token near %q)", rel, defName, inner[i:])
			}
			i++
		}
	}

	if len(ops) == 0 {
		return nil, fmt.Errorf("%s: `%s` is empty; refusing to pass an empty verified registry", rel, defName)
	}
	seen := make(map[string]bool, len(ops))
	for idx, op := range ops {
		if !onnxOpIdentRe.MatchString(op) {
			return nil, fmt.Errorf("%s: invalid opType %q in %s", rel, op, defName)
		}
		if seen[op] {
			return nil, fmt.Errorf("%s: duplicate opType %q in %s", rel, op, defName)
		}
		seen[op] = true
		if idx > 0 && ops[idx-1] >= op {
			return nil, fmt.Errorf("%s: %s is not strictly sorted (%q before %q)", rel, defName, ops[idx-1], op)
		}
	}
	return ops, nil
}

// parseLegacyAllowlist parses Vane/Frontend/legacy-onnx-ops.txt, enforcing strict sorting,
// no duplicates, and valid opType identifiers.
func parseLegacyAllowlist(src, rel string) ([]string, error) {
	var ops []string
	seen := make(map[string]int)
	for i, raw := range strings.Split(src, "\n") {
		lineno := i + 1
		line := strings.TrimSuffix(raw, "\r")
		if strings.TrimSpace(line) == "" || strings.HasPrefix(line, "#") {
			continue
		}
		if line != strings.TrimSpace(line) || !onnxOpIdentRe.MatchString(line) {
			return nil, fmt.Errorf("%s:%d: invalid legacy ONNX opType %q", rel, lineno, line)
		}
		if prevLine, dup := seen[line]; dup {
			return nil, fmt.Errorf("%s:%d: duplicate legacy ONNX opType %q (first seen on line %d)", rel, lineno, line, prevLine)
		}
		if len(ops) > 0 && ops[len(ops)-1] > line {
			return nil, fmt.Errorf("%s:%d: legacy ONNX opTypes must be strictly sorted (%q precedes %q)", rel, lineno, ops[len(ops)-1], line)
		}
		seen[line] = lineno
		ops = append(ops, line)
	}
	return ops, nil
}

// extractTopLevelTheoremSigs parses every top-level `theorem <Name> <sig> := ...` in
// comment-stripped (string-preserving) Lean source and maps <Name> -> normalized signature.
func extractTopLevelTheoremSigs(src, rel string) (map[string]string, error) {
	lexed, err := lexLeanDual(src, rel)
	if err != nil {
		return nil, err
	}
	rawLines := lexed.rawLines
	maskLines := lexed.maskLines
	codeLines := lexed.codeLines
	startInStr := lexed.startInStr
	sigs := make(map[string]string)

	for i := 0; i < len(maskLines); i++ {
		if startInStr[i] {
			continue
		}
		m := topLevelTheoremRe.FindStringSubmatchIndex(maskLines[i])
		if m == nil {
			continue
		}
		name := maskLines[i][m[2]:m[3]]
		end := len(maskLines)
		for j := i + 1; j < len(maskLines); j++ {
			if startInStr[j] {
				continue
			}
			if len(maskLines[j]) > 0 && !unicode.IsSpace(rune(maskLines[j][0])) && topLevelDeclRe.MatchString(maskLines[j]) {
				end = j
				break
			}
		}
		decl := sliceByRuneRange(rawLines[i], m[3], len(maskLines[i]), maskLines[i])
		declCode := sliceByRuneRange(codeLines[i], m[3], len(maskLines[i]), maskLines[i])
		if end > i+1 {
			decl += "\n" + strings.Join(rawLines[i+1:end], "\n")
			declCode += "\n" + strings.Join(codeLines[i+1:end], "\n")
		}
		assignIdx := strings.Index(declCode, ":=")
		if assignIdx < 0 {
			return nil, fmt.Errorf("%s:%d: theorem %q is missing `:=`", rel, i+1, name)
		}
		sig := strings.Join(strings.Fields(sliceByRuneRange(decl, 0, assignIdx, declCode)), " ")
		if _, dup := sigs[name]; dup {
			return nil, fmt.Errorf("%s:%d: duplicate theorem %q", rel, i+1, name)
		}
		sigs[name] = sig
	}
	return sigs, nil
}

func checkRegistryTheoremSig(name, sig string) bool {
	switch name {
	case "verifiedOnnxOps_all_sound":
		return sigAllSoundFrozenRe.MatchString(sig)
	case "verifiedOnnxOps_complete_unary":
		return sigCompleteUnaryFrozen.MatchString(sig)
	case "verifiedOnnxOps_complete_binary":
		return sigCompleteBinFrozen.MatchString(sig)
	case "verifiedOnnxOps_nodup":
		return sigNodupFrozenRe.MatchString(sig)
	case "verifiedOnnxOps_unary_binary_disjoint":
		return sigDisjointFrozenRe.MatchString(sig)
	default:
		return false
	}
}

// checkVerifiedProofs structurally verifies that Vane/Proofs/VerifiedOp.lean declares:
//  1. No local `Vane.Spec` namespace or declaration shadowing (`namespace Vane.Spec`, `def Vane.Spec.*`, etc.);
//  2. A top-level `theorem verifiedOpProof_<Op> : VerifiedOpProof "<Op>"` for EVERY op in verifiedOps;
//  3. All 5 registry-wide soundness/completeness/nodup/disjointness theorems with exact anchored
//     `: Vane.Spec.S_verifiedOnnxOps_*` signatures.
func checkVerifiedProofs(src, rel string, verifiedOps []string) ([]string, error) {
	lexed, err := lexLeanDual(src, rel)
	if err != nil {
		return nil, err
	}
	if err := rejectGuillemets(lexed.maskLines, rel); err != nil {
		return nil, err
	}
	var errs []string
	// P2-1: Cross-line namespace & spec-shadowing defense in Vane/Proofs/VerifiedOp.lean.
	// Forbid any namespace other than `Vane.Proofs` (closing nested `namespace Vane` / `namespace Spec`),
	// and forbid any declaration naming `S_verifiedOnnxOps_`, `VerifiedOpProof`, or `Vane.Spec.*`.
	joinedMask := strings.Join(lexed.maskLines, "\n")
	for _, m := range namespaceDeclRe.FindAllStringSubmatch(joinedMask, -1) {
		if m[1] != "Vane.Proofs" {
			errs = append(errs, fmt.Sprintf("%s: forbidden `namespace %s` declaration in proofs file (only `namespace Vane.Proofs` is permitted)", rel, m[1]))
		}
	}
	for _, m := range proofsForbiddenDeclRe.FindAllString(joinedMask, -1) {
		errs = append(errs, fmt.Sprintf("%s: forbidden spec-shadowing declaration in proofs file: %q", rel, m))
	}
	if renamingWordRe.MatchString(joinedMask) {
		errs = append(errs, fmt.Sprintf("%s: forbidden `renaming` directive in proofs file", rel))
	}
	if exportWordRe.MatchString(joinedMask) {
		errs = append(errs, fmt.Sprintf("%s: forbidden `export` directive in proofs file", rel))
	}

	sigs, err := extractTopLevelTheoremSigs(src, rel)
	if err != nil {
		return nil, err
	}

	requiredRegistryTheorems := []string{
		"verifiedOnnxOps_all_sound",
		"verifiedOnnxOps_complete_unary",
		"verifiedOnnxOps_complete_binary",
		"verifiedOnnxOps_nodup",
		"verifiedOnnxOps_unary_binary_disjoint",
	}
	for _, name := range requiredRegistryTheorems {
		sig, ok := sigs[name]
		if !ok {
			errs = append(errs, fmt.Sprintf("%s is missing required theorem `%s`", rel, name))
			continue
		}
		if !checkRegistryTheoremSig(name, sig) {
			errs = append(errs, fmt.Sprintf("theorem `%s` in %s has invalid signature %q", name, rel, sig))
		}
	}

	for _, op := range verifiedOps {
		thmName := "verifiedOpProof_" + op
		sig, ok := sigs[thmName]
		if !ok {
			errs = append(errs, fmt.Sprintf("verified op %q is missing soundness witness `theorem %s` in %s", op, thmName, rel))
			continue
		}
		want1 := fmt.Sprintf(`: VerifiedOpProof "%s"`, op)
		want2 := fmt.Sprintf(`: Vane.Spec.VerifiedOpProof "%s"`, op)
		if sig != want1 && sig != want2 {
			errs = append(errs, fmt.Sprintf("theorem `%s` in %s has invalid signature %q (expected %q)", thmName, rel, sig, want1))
		}
	}
	return errs, nil
}

func checkWave2RegistryTheoremSig(name, sig string) bool {
	switch name {
	case "wave2_paramUnaryCore_sound":
		return sigWave2ParamSoundRe.MatchString(sig)
	case "wave2_compositeUnaryCore_sound":
		return sigWave2CompositeSoundRe.MatchString(sig)
	case "wave2_highUnary_sound":
		return sigWave2HighSoundRe.MatchString(sig)
	case "wave2_passthrough_sound":
		return sigWave2PassthroughRe.MatchString(sig)
	case "verifiedOnnxOpsWave2_nodup":
		return sigWave2NodupRe.MatchString(sig)
	case "verifiedOnnxOpsWave2_disjoint_wave1":
		return sigWave2DisjointRe.MatchString(sig)
	case "verifiedOnnxOpsWave2_complete":
		return sigWave2CompleteRe.MatchString(sig)
	case "wave2_nonvacuous":
		return sigWave2NonvacuousRe.MatchString(sig)
	default:
		return false
	}
}

// checkVerifiedWave2Proofs structurally verifies that Vane/Proofs/VerifiedOpWave2.lean declares:
//  1. No local `Vane.Spec` namespace or declaration shadowing;
//  2. A top-level `theorem verifiedOpWave2Proof_<Op> : VerifiedOpWave2Proof "<Op>"` for EVERY op in wave2Ops;
//  3. All 8 frozen Wave 2 soundness/completeness/nodup/disjointness/non-vacuity theorems with exact
//     anchored `: Vane.Spec.S_*` signatures.
func checkVerifiedWave2Proofs(src, rel string, wave2Ops []string) ([]string, error) {
	lexed, err := lexLeanDual(src, rel)
	if err != nil {
		return nil, err
	}
	if err := rejectGuillemets(lexed.maskLines, rel); err != nil {
		return nil, err
	}
	var errs []string
	joinedMask := strings.Join(lexed.maskLines, "\n")
	for _, m := range namespaceDeclRe.FindAllStringSubmatch(joinedMask, -1) {
		if m[1] != "Vane.Proofs" {
			errs = append(errs, fmt.Sprintf("%s: forbidden `namespace %s` declaration in proofs file (only `namespace Vane.Proofs` is permitted)", rel, m[1]))
		}
	}
	for _, m := range proofsWave2ForbiddenDeclRe.FindAllString(joinedMask, -1) {
		errs = append(errs, fmt.Sprintf("%s: forbidden spec-shadowing declaration in proofs file: %q", rel, m))
	}
	if renamingWordRe.MatchString(joinedMask) {
		errs = append(errs, fmt.Sprintf("%s: forbidden `renaming` directive in proofs file", rel))
	}
	if exportWordRe.MatchString(joinedMask) {
		errs = append(errs, fmt.Sprintf("%s: forbidden `export` directive in proofs file", rel))
	}

	sigs, err := extractTopLevelTheoremSigs(src, rel)
	if err != nil {
		return nil, err
	}

	requiredWave2Theorems := []string{
		"wave2_paramUnaryCore_sound",
		"wave2_compositeUnaryCore_sound",
		"wave2_highUnary_sound",
		"wave2_passthrough_sound",
		"verifiedOnnxOpsWave2_nodup",
		"verifiedOnnxOpsWave2_disjoint_wave1",
		"verifiedOnnxOpsWave2_complete",
		"wave2_nonvacuous",
	}
	for _, name := range requiredWave2Theorems {
		sig, ok := sigs[name]
		if !ok {
			errs = append(errs, fmt.Sprintf("%s is missing required theorem `%s`", rel, name))
			continue
		}
		if !checkWave2RegistryTheoremSig(name, sig) {
			errs = append(errs, fmt.Sprintf("theorem `%s` in %s has invalid signature %q", name, rel, sig))
		}
	}

	for _, op := range wave2Ops {
		thmName := "verifiedOpWave2Proof_" + op
		sig, ok := sigs[thmName]
		if !ok {
			errs = append(errs, fmt.Sprintf("verified Wave 2 op %q is missing soundness witness `theorem %s` in %s", op, thmName, rel))
			continue
		}
		want1 := fmt.Sprintf(`: VerifiedOpWave2Proof "%s"`, op)
		want2 := fmt.Sprintf(`: Vane.Spec.VerifiedOpWave2Proof "%s"`, op)
		if sig != want1 && sig != want2 {
			errs = append(errs, fmt.Sprintf("theorem `%s` in %s has invalid signature %q (expected %q)", thmName, rel, sig, want1))
		}
	}
	return errs, nil
}

func checkWave3RegistryTheoremSig(name, sig string) bool {
	switch name {
	case "wave3_compare_sound":
		return sigWave3CompareSoundRe.MatchString(sig)
	case "wave3_logic_sound":
		return sigWave3LogicSoundRe.MatchString(sig)
	case "wave3_where_sound":
		return sigWave3WhereSoundRe.MatchString(sig)
	case "wave3_prelu_sound":
		return sigWave3PReluSoundRe.MatchString(sig)
	case "wave3_cast_sound":
		return sigWave3CastSoundRe.MatchString(sig)
	case "verifiedOnnxOpsWave3_nodup":
		return sigWave3NodupRe.MatchString(sig)
	case "verifiedOnnxOpsWave3_disjoint":
		return sigWave3DisjointRe.MatchString(sig)
	case "verifiedOnnxOpsWave3_complete":
		return sigWave3CompleteRe.MatchString(sig)
	case "wave3_nonvacuous":
		return sigWave3NonvacuousRe.MatchString(sig)
	case "wave3_compare_math":
		return sigWave3CompareMathRe.MatchString(sig)
	case "wave3_logic_cast_math":
		return sigWave3LogicCastMathRe.MatchString(sig)
	case "wave3_where_math":
		return sigWave3WhereMathRe.MatchString(sig)
	case "wave3_prelu_math":
		return sigWave3PReluMathRe.MatchString(sig)
	default:
		return false
	}
}

// checkVerifiedWave3Proofs structurally verifies that Vane/Proofs/VerifiedOpWave3.lean declares:
//  1. No local `Vane.Spec` namespace or declaration shadowing;
//  2. A top-level `theorem verifiedOpWave3Proof_<Op> : VerifiedOpWave3Proof "<Op>"` for EVERY op in wave3Ops;
//  3. All 13 frozen Wave 3 soundness/completeness/nodup/disjointness/non-vacuity/math theorems with exact
//     anchored `: Vane.Spec.S_*` signatures.
func checkVerifiedWave3Proofs(src, rel string, wave3Ops []string) ([]string, error) {
	lexed, err := lexLeanDual(src, rel)
	if err != nil {
		return nil, err
	}
	if err := rejectGuillemets(lexed.maskLines, rel); err != nil {
		return nil, err
	}
	var errs []string
	joinedMask := strings.Join(lexed.maskLines, "\n")
	for _, m := range namespaceDeclRe.FindAllStringSubmatch(joinedMask, -1) {
		if m[1] != "Vane.Proofs" {
			errs = append(errs, fmt.Sprintf("%s: forbidden `namespace %s` declaration in proofs file (only `namespace Vane.Proofs` is permitted)", rel, m[1]))
		}
	}
	for _, m := range proofsWave3ForbiddenDeclRe.FindAllString(joinedMask, -1) {
		errs = append(errs, fmt.Sprintf("%s: forbidden spec-shadowing declaration in proofs file: %q", rel, m))
	}
	if renamingWordRe.MatchString(joinedMask) {
		errs = append(errs, fmt.Sprintf("%s: forbidden `renaming` directive in proofs file", rel))
	}
	if exportWordRe.MatchString(joinedMask) {
		errs = append(errs, fmt.Sprintf("%s: forbidden `export` directive in proofs file", rel))
	}

	sigs, err := extractTopLevelTheoremSigs(src, rel)
	if err != nil {
		return nil, err
	}

	requiredWave3Theorems := []string{
		"wave3_compare_sound",
		"wave3_logic_sound",
		"wave3_where_sound",
		"wave3_prelu_sound",
		"wave3_cast_sound",
		"verifiedOnnxOpsWave3_nodup",
		"verifiedOnnxOpsWave3_disjoint",
		"verifiedOnnxOpsWave3_complete",
		"wave3_nonvacuous",
		"wave3_compare_math",
		"wave3_logic_cast_math",
		"wave3_where_math",
		"wave3_prelu_math",
	}
	for _, name := range requiredWave3Theorems {
		sig, ok := sigs[name]
		if !ok {
			errs = append(errs, fmt.Sprintf("%s is missing required theorem `%s`", rel, name))
			continue
		}
		if !checkWave3RegistryTheoremSig(name, sig) {
			errs = append(errs, fmt.Sprintf("theorem `%s` in %s has invalid signature %q", name, rel, sig))
		}
	}

	for _, op := range wave3Ops {
		thmName := "verifiedOpWave3Proof_" + op
		sig, ok := sigs[thmName]
		if !ok {
			errs = append(errs, fmt.Sprintf("verified Wave 3 op %q is missing soundness witness `theorem %s` in %s", op, thmName, rel))
			continue
		}
		want1 := fmt.Sprintf(`: VerifiedOpWave3Proof "%s"`, op)
		want2 := fmt.Sprintf(`: Vane.Spec.VerifiedOpWave3Proof "%s"`, op)
		if sig != want1 && sig != want2 {
			errs = append(errs, fmt.Sprintf("theorem `%s` in %s has invalid signature %q (expected %q)", thmName, rel, sig, want1))
		}
	}
	return errs, nil
}

func checkWave4RegistryTheoremSig(name, sig string) bool {
	switch name {
	case "wave4_reduce_sound":
		return sigWave4ReduceSoundRe.MatchString(sig)
	case "wave4_softmax_sound":
		return sigWave4SoftmaxSoundRe.MatchString(sig)
	case "wave4_logSoftmax_sound":
		return sigWave4LogSoftmaxSoundRe.MatchString(sig)
	case "wave4_argMaxMin_sound":
		return sigWave4ArgMaxMinSoundRe.MatchString(sig)
	case "verifiedOnnxOpsWave4_nodup":
		return sigWave4NodupRe.MatchString(sig)
	case "verifiedOnnxOpsWave4_disjoint":
		return sigWave4DisjointRe.MatchString(sig)
	case "verifiedOnnxOpsWave4_complete":
		return sigWave4CompleteRe.MatchString(sig)
	case "wave4_nonvacuous":
		return sigWave4NonvacuousRe.MatchString(sig)
	case "wave4_natToF16Exact_math":
		return sigWave4NatToF16ExactMathRe.MatchString(sig)
	case "wave4_argMaxMin_math":
		return sigWave4ArgMaxMinMathRe.MatchString(sig)
	case "wave4_size1_zero_math":
		return sigWave4Size1ZeroMathRe.MatchString(sig)
	case "wave4_softmax_decompose_eq":
		return sigWave4SoftmaxDecomposeEqRe.MatchString(sig)
	case "wave4_reduce_axes_shape_math":
		return sigWave4ReduceAxesShapeMathRe.MatchString(sig)
	case "wave4_argMaxMin_tensor_bridge":
		return sigWave4ArgMaxMinBridgeRe.MatchString(sig)
	case "wave4_softmax_math":
		return sigWave4SoftmaxMathRe.MatchString(sig)
	case "wave4_logSoftmax_math":
		return sigWave4LogSoftmaxMathRe.MatchString(sig)
	default:
		return false
	}
}

// checkVerifiedWave4Proofs structurally verifies that Vane/Proofs/VerifiedOpWave4.lean declares:
//  1. No local `Vane.Spec` namespace or declaration shadowing;
//  2. A top-level `theorem verifiedOpWave4Proof_<Op> : VerifiedOpWave4Proof "<Op>"` for EVERY op in wave4Ops;
//  3. All 16 frozen Wave 4 soundness/completeness/nodup/disjointness/non-vacuity/math/bridge/equivalence theorems
//     with exact anchored `: Vane.Spec.S_*` signatures.
func checkVerifiedWave4Proofs(src, rel string, wave4Ops []string) ([]string, error) {
	lexed, err := lexLeanDual(src, rel)
	if err != nil {
		return nil, err
	}
	if err := rejectGuillemets(lexed.maskLines, rel); err != nil {
		return nil, err
	}
	var errs []string
	joinedMask := strings.Join(lexed.maskLines, "\n")
	for _, m := range namespaceDeclRe.FindAllStringSubmatch(joinedMask, -1) {
		if m[1] != "Vane.Proofs" {
			errs = append(errs, fmt.Sprintf("%s: forbidden `namespace %s` declaration in proofs file (only `namespace Vane.Proofs` is permitted)", rel, m[1]))
		}
	}
	for _, m := range proofsWave4ForbiddenDeclRe.FindAllString(joinedMask, -1) {
		errs = append(errs, fmt.Sprintf("%s: forbidden spec-shadowing declaration in proofs file: %q", rel, m))
	}
	if renamingWordRe.MatchString(joinedMask) {
		errs = append(errs, fmt.Sprintf("%s: forbidden `renaming` directive in proofs file", rel))
	}
	if exportWordRe.MatchString(joinedMask) {
		errs = append(errs, fmt.Sprintf("%s: forbidden `export` directive in proofs file", rel))
	}

	sigs, err := extractTopLevelTheoremSigs(src, rel)
	if err != nil {
		return nil, err
	}

	requiredWave4Theorems := []string{
		"wave4_reduce_sound",
		"wave4_softmax_sound",
		"wave4_logSoftmax_sound",
		"wave4_argMaxMin_sound",
		"verifiedOnnxOpsWave4_nodup",
		"verifiedOnnxOpsWave4_disjoint",
		"verifiedOnnxOpsWave4_complete",
		"wave4_nonvacuous",
		"wave4_natToF16Exact_math",
		"wave4_argMaxMin_math",
		"wave4_size1_zero_math",
		"wave4_softmax_decompose_eq",
		"wave4_reduce_axes_shape_math",
		"wave4_argMaxMin_tensor_bridge",
		"wave4_softmax_math",
		"wave4_logSoftmax_math",
	}
	for _, name := range requiredWave4Theorems {
		sig, ok := sigs[name]
		if !ok {
			errs = append(errs, fmt.Sprintf("%s is missing required theorem `%s`", rel, name))
			continue
		}
		if !checkWave4RegistryTheoremSig(name, sig) {
			errs = append(errs, fmt.Sprintf("theorem `%s` in %s has invalid signature %q", name, rel, sig))
		}
	}

	for _, op := range wave4Ops {
		thmName := "verifiedOpWave4Proof_" + op
		sig, ok := sigs[thmName]
		if !ok {
			errs = append(errs, fmt.Sprintf("verified Wave 4 op %q is missing soundness witness `theorem %s` in %s", op, thmName, rel))
			continue
		}
		want1 := fmt.Sprintf(`: VerifiedOpWave4Proof "%s"`, op)
		want2 := fmt.Sprintf(`: Vane.Spec.VerifiedOpWave4Proof "%s"`, op)
		if sig != want1 && sig != want2 {
			errs = append(errs, fmt.Sprintf("theorem `%s` in %s has invalid signature %q (expected %q)", thmName, rel, sig, want1))
		}
	}
	return errs, nil
}

func checkWave5RegistryTheoremSig(name, sig string) bool {
	switch name {
	case "wave5_constant_sound":
		return sigWave5ConstantSoundRe.MatchString(sig)
	case "wave5_view_reshape_family_sound":
		return sigWave5ViewReshapeSoundRe.MatchString(sig)
	case "wave5_transpose_sound":
		return sigWave5TransposeSoundRe.MatchString(sig)
	case "wave5_concat_sound":
		return sigWave5ConcatSoundRe.MatchString(sig)
	case "wave5_slice_sound":
		return sigWave5SliceSoundRe.MatchString(sig)
	case "wave5_split_sound":
		return sigWave5SplitSoundRe.MatchString(sig)
	case "wave5_expand_sound":
		return sigWave5ExpandSoundRe.MatchString(sig)
	case "wave5_tile_sound":
		return sigWave5TileSoundRe.MatchString(sig)
	case "wave5_pad_sound":
		return sigWave5PadSoundRe.MatchString(sig)
	case "wave5_depth_space_sound":
		return sigWave5DepthSpaceSoundRe.MatchString(sig)
	case "wave5_resize_upsample_sound":
		return sigWave5ResizeUpsampleSoundRe.MatchString(sig)
	case "verifiedOnnxOpsWave5_nodup":
		return sigWave5NodupRe.MatchString(sig)
	case "verifiedOnnxOpsWave5_disjoint":
		return sigWave5DisjointRe.MatchString(sig)
	case "verifiedOnnxOpsWave5_complete":
		return sigWave5CompleteRe.MatchString(sig)
	case "wave5_nonvacuous":
		return sigWave5NonvacuousRe.MatchString(sig)
	default:
		return false
	}
}

// checkVerifiedWave5Proofs structurally verifies that Vane/Proofs/VerifiedOpWave5.lean declares:
//  1. No local `Vane.Spec` namespace or declaration shadowing;
//  2. A top-level `theorem verifiedOpWave5Proof_<Op> : VerifiedOpWave5Proof "<Op>"` for EVERY op in wave5Ops;
//  3. All 15 frozen Wave 5 soundness/completeness/nodup/disjointness/non-vacuity theorems
//     with exact anchored `: Vane.Spec.S_*` signatures.
func checkVerifiedWave5Proofs(src, rel string, wave5Ops []string) ([]string, error) {
	lexed, err := lexLeanDual(src, rel)
	if err != nil {
		return nil, err
	}
	if err := rejectGuillemets(lexed.maskLines, rel); err != nil {
		return nil, err
	}
	var errs []string
	joinedMask := strings.Join(lexed.maskLines, "\n")
	for _, m := range namespaceDeclRe.FindAllStringSubmatch(joinedMask, -1) {
		if m[1] != "Vane.Proofs" {
			errs = append(errs, fmt.Sprintf("%s: forbidden `namespace %s` declaration in proofs file (only `namespace Vane.Proofs` is permitted)", rel, m[1]))
		}
	}
	for _, m := range proofsWave5ForbiddenDeclRe.FindAllString(joinedMask, -1) {
		errs = append(errs, fmt.Sprintf("%s: forbidden spec-shadowing declaration in proofs file: %q", rel, m))
	}
	if renamingWordRe.MatchString(joinedMask) {
		errs = append(errs, fmt.Sprintf("%s: forbidden `renaming` directive in proofs file", rel))
	}
	if exportWordRe.MatchString(joinedMask) {
		errs = append(errs, fmt.Sprintf("%s: forbidden `export` directive in proofs file", rel))
	}

	sigs, err := extractTopLevelTheoremSigs(src, rel)
	if err != nil {
		return nil, err
	}

	requiredWave5Theorems := []string{
		"wave5_constant_sound",
		"wave5_view_reshape_family_sound",
		"wave5_transpose_sound",
		"wave5_concat_sound",
		"wave5_slice_sound",
		"wave5_split_sound",
		"wave5_expand_sound",
		"wave5_tile_sound",
		"wave5_pad_sound",
		"wave5_depth_space_sound",
		"wave5_resize_upsample_sound",
		"verifiedOnnxOpsWave5_nodup",
		"verifiedOnnxOpsWave5_disjoint",
		"verifiedOnnxOpsWave5_complete",
		"wave5_nonvacuous",
	}
	for _, name := range requiredWave5Theorems {
		sig, ok := sigs[name]
		if !ok {
			errs = append(errs, fmt.Sprintf("%s is missing required theorem `%s`", rel, name))
			continue
		}
		if !checkWave5RegistryTheoremSig(name, sig) {
			errs = append(errs, fmt.Sprintf("theorem `%s` in %s has invalid signature %q", name, rel, sig))
		}
	}

	for _, op := range wave5Ops {
		thmName := "verifiedOpWave5Proof_" + op
		sig, ok := sigs[thmName]
		if !ok {
			errs = append(errs, fmt.Sprintf("verified Wave 5 op %q is missing soundness witness `theorem %s` in %s", op, thmName, rel))
			continue
		}
		want1 := fmt.Sprintf(`: VerifiedOpWave5Proof "%s"`, op)
		want2 := fmt.Sprintf(`: Vane.Spec.VerifiedOpWave5Proof "%s"`, op)
		if sig != want1 && sig != want2 {
			errs = append(errs, fmt.Sprintf("theorem `%s` in %s has invalid signature %q (expected %q)", thmName, rel, sig, want1))
		}
	}
	return errs, nil
}

func checkWave6RegistryTheoremSig(name, sig string) bool {
	switch name {
	case "wave6_conv_sound":
		return sigWave6ConvSoundRe.MatchString(sig)
	case "wave6_pool_sound":
		return sigWave6PoolSoundRe.MatchString(sig)
	case "wave6_linear_sound":
		return sigWave6LinearSoundRe.MatchString(sig)
	case "wave6_batchNorm_sound":
		return sigWave6BatchNormSoundRe.MatchString(sig)
	case "wave6_layerRmsNorm_sound":
		return sigWave6LayerRmsNormSoundRe.MatchString(sig)
	case "wave6_instanceGroupNorm_sound":
		return sigWave6InstGroupNormSoundRe.MatchString(sig)
	case "wave6_gather_sound":
		return sigWave6GatherSoundRe.MatchString(sig)
	case "wave6_dequantizeLinear_sound":
		return sigWave6DequantizeLinearRe.MatchString(sig)
	case "verifiedOnnxOpsWave6_nodup":
		return sigWave6NodupRe.MatchString(sig)
	case "verifiedOnnxOpsWave6_disjoint":
		return sigWave6DisjointRe.MatchString(sig)
	case "verifiedOnnxOpsWave6_complete":
		return sigWave6CompleteRe.MatchString(sig)
	case "wave6_nonvacuous":
		return sigWave6NonvacuousRe.MatchString(sig)
	default:
		return false
	}
}

// checkVerifiedWave6Proofs structurally verifies that Vane/Proofs/VerifiedOpWave6.lean declares:
//  1. No local `Vane.Spec` namespace or declaration shadowing;
//  2. A top-level `theorem verifiedOpWave6Proof_<Op> : VerifiedOpWave6Proof "<Op>"` for EVERY op in wave6Ops;
//  3. All 12 frozen Wave 6 soundness/completeness/nodup/disjointness/non-vacuity theorems
//     with exact anchored `: Vane.Spec.S_*` signatures.
func checkVerifiedWave6Proofs(src, rel string, wave6Ops []string) ([]string, error) {
	lexed, err := lexLeanDual(src, rel)
	if err != nil {
		return nil, err
	}
	if err := rejectGuillemets(lexed.maskLines, rel); err != nil {
		return nil, err
	}
	var errs []string
	joinedMask := strings.Join(lexed.maskLines, "\n")
	for _, m := range namespaceDeclRe.FindAllStringSubmatch(joinedMask, -1) {
		if m[1] != "Vane.Proofs" {
			errs = append(errs, fmt.Sprintf("%s: forbidden `namespace %s` declaration in proofs file (only `namespace Vane.Proofs` is permitted)", rel, m[1]))
		}
	}
	for _, m := range proofsWave6ForbiddenDeclRe.FindAllString(joinedMask, -1) {
		errs = append(errs, fmt.Sprintf("%s: forbidden spec-shadowing declaration in proofs file: %q", rel, m))
	}
	if renamingWordRe.MatchString(joinedMask) {
		errs = append(errs, fmt.Sprintf("%s: forbidden `renaming` directive in proofs file", rel))
	}
	if exportWordRe.MatchString(joinedMask) {
		errs = append(errs, fmt.Sprintf("%s: forbidden `export` directive in proofs file", rel))
	}

	sigs, err := extractTopLevelTheoremSigs(src, rel)
	if err != nil {
		return nil, err
	}

	requiredWave6Theorems := []string{
		"wave6_conv_sound",
		"wave6_pool_sound",
		"wave6_linear_sound",
		"wave6_batchNorm_sound",
		"wave6_layerRmsNorm_sound",
		"wave6_instanceGroupNorm_sound",
		"wave6_gather_sound",
		"wave6_dequantizeLinear_sound",
		"verifiedOnnxOpsWave6_nodup",
		"verifiedOnnxOpsWave6_disjoint",
		"verifiedOnnxOpsWave6_complete",
		"wave6_nonvacuous",
	}
	for _, name := range requiredWave6Theorems {
		sig, ok := sigs[name]
		if !ok {
			errs = append(errs, fmt.Sprintf("%s is missing required theorem `%s`", rel, name))
			continue
		}
		if !checkWave6RegistryTheoremSig(name, sig) {
			errs = append(errs, fmt.Sprintf("theorem `%s` in %s has invalid signature %q", name, rel, sig))
		}
	}

	for _, op := range wave6Ops {
		thmName := "verifiedOpWave6Proof_" + op
		sig, ok := sigs[thmName]
		if !ok {
			errs = append(errs, fmt.Sprintf("verified Wave 6 op %q is missing soundness witness `theorem %s` in %s", op, thmName, rel))
			continue
		}
		want1 := fmt.Sprintf(`: VerifiedOpWave6Proof "%s"`, op)
		want2 := fmt.Sprintf(`: Vane.Spec.VerifiedOpWave6Proof "%s"`, op)
		if sig != want1 && sig != want2 {
			errs = append(errs, fmt.Sprintf("theorem `%s` in %s has invalid signature %q (expected %q)", thmName, rel, sig, want1))
		}
	}
	return errs, nil
}

func cmdLegacyRatchet(root string, stdout, stderr io.Writer) int {
	lowerSrc, err := readUTF8File(filepath.Join(root, filepath.FromSlash(legacyLowerPath)), legacyLowerPath)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
		return 1
	}
	verifiedSrc, err := readUTF8File(filepath.Join(root, filepath.FromSlash(legacyVerifiedOpPath)), legacyVerifiedOpPath)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
		return 1
	}
	allowSrc, err := readUTF8File(filepath.Join(root, filepath.FromSlash(legacyAllowlistPath)), legacyAllowlistPath)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
		return 1
	}
	proofsSrc, err := readUTF8File(filepath.Join(root, filepath.FromSlash(legacyProofsPath)), legacyProofsPath)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
		return 1
	}

	lowerOps, outsideOps, lowerExtraErrs, err := extractLegacyLowerOps(lowerSrc, legacyLowerPath)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
		return 1
	}
	verifiedOps, err := extractVerifiedOps(verifiedSrc, legacyVerifiedOpPath)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
		return 1
	}
	allowOps, err := parseLegacyAllowlist(allowSrc, legacyAllowlistPath)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
		return 1
	}

	// Wave 2 support: required whenever Lower.lean imports VerifiedOpWave2 or either Wave 2 file exists.
	wave2Full := filepath.Join(root, filepath.FromSlash(legacyVerifiedOpWave2Path))
	proofsWave2Full := filepath.Join(root, filepath.FromSlash(legacyProofsWave2Path))
	hasWave2 := isRegularFile(wave2Full) || isRegularFile(proofsWave2Full) ||
		strings.Contains(lowerSrc, "Vane.Frontend.VerifiedOpWave2")
	var wave2Ops []string
	var proofsWave2Src string
	if hasWave2 {
		wave2Src, err := readUTF8File(wave2Full, legacyVerifiedOpWave2Path)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
			return 1
		}
		proofsWave2Src, err = readUTF8File(proofsWave2Full, legacyProofsWave2Path)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
			return 1
		}
		wave2Ops, err = extractVerifiedOpsNamed(wave2Src, legacyVerifiedOpWave2Path, "verifiedOnnxOpsWave2", verifiedWave2DefRe)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
			return 1
		}
	}

	// Wave 3 support: required whenever Lower.lean imports VerifiedOpWave3 or either Wave 3 file exists.
	wave3Full := filepath.Join(root, filepath.FromSlash(legacyVerifiedOpWave3Path))
	proofsWave3Full := filepath.Join(root, filepath.FromSlash(legacyProofsWave3Path))
	hasWave3 := isRegularFile(wave3Full) || isRegularFile(proofsWave3Full) ||
		strings.Contains(lowerSrc, "Vane.Frontend.VerifiedOpWave3")
	var wave3Ops []string
	var proofsWave3Src string
	if hasWave3 {
		wave3Src, err := readUTF8File(wave3Full, legacyVerifiedOpWave3Path)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
			return 1
		}
		proofsWave3Src, err = readUTF8File(proofsWave3Full, legacyProofsWave3Path)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
			return 1
		}
		wave3Ops, err = extractVerifiedOpsNamed(wave3Src, legacyVerifiedOpWave3Path, "verifiedOnnxOpsWave3", verifiedWave3DefRe)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
			return 1
		}
	}

	// Wave 4 support: required whenever Lower.lean imports VerifiedOpWave4 or either Wave 4 file exists.
	wave4Full := filepath.Join(root, filepath.FromSlash(legacyVerifiedOpWave4Path))
	proofsWave4Full := filepath.Join(root, filepath.FromSlash(legacyProofsWave4Path))
	hasWave4 := isRegularFile(wave4Full) || isRegularFile(proofsWave4Full) ||
		strings.Contains(lowerSrc, "Vane.Frontend.VerifiedOpWave4")
	var wave4Ops []string
	var proofsWave4Src string
	if hasWave4 {
		wave4Src, err := readUTF8File(wave4Full, legacyVerifiedOpWave4Path)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
			return 1
		}
		proofsWave4Src, err = readUTF8File(proofsWave4Full, legacyProofsWave4Path)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
			return 1
		}
		wave4Ops, err = extractVerifiedOpsNamed(wave4Src, legacyVerifiedOpWave4Path, "verifiedOnnxOpsWave4", verifiedWave4DefRe)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
			return 1
		}
	}

	// Wave 5 support: required whenever Lower.lean imports VerifiedOpWave5 or either Wave 5 file exists.
	wave5Full := filepath.Join(root, filepath.FromSlash(legacyVerifiedOpWave5Path))
	proofsWave5Full := filepath.Join(root, filepath.FromSlash(legacyProofsWave5Path))
	hasWave5 := isRegularFile(wave5Full) || isRegularFile(proofsWave5Full) ||
		strings.Contains(lowerSrc, "Vane.Frontend.VerifiedOpWave5")
	var wave5Ops []string
	var proofsWave5Src string
	if hasWave5 {
		wave5Src, err := readUTF8File(wave5Full, legacyVerifiedOpWave5Path)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
			return 1
		}
		proofsWave5Src, err = readUTF8File(proofsWave5Full, legacyProofsWave5Path)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
			return 1
		}
		wave5Ops, err = extractVerifiedOpsNamed(wave5Src, legacyVerifiedOpWave5Path, "verifiedOnnxOpsWave5", verifiedWave5DefRe)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
			return 1
		}
	}

	// Wave 6 support: required whenever Lower.lean imports VerifiedOpWave6 or either Wave 6 file exists.
	wave6Full := filepath.Join(root, filepath.FromSlash(legacyVerifiedOpWave6Path))
	proofsWave6Full := filepath.Join(root, filepath.FromSlash(legacyProofsWave6Path))
	hasWave6 := isRegularFile(wave6Full) || isRegularFile(proofsWave6Full) ||
		strings.Contains(lowerSrc, "Vane.Frontend.VerifiedOpWave6")
	var wave6Ops []string
	var proofsWave6Src string
	if hasWave6 {
		wave6Src, err := readUTF8File(wave6Full, legacyVerifiedOpWave6Path)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
			return 1
		}
		proofsWave6Src, err = readUTF8File(proofsWave6Full, legacyProofsWave6Path)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
			return 1
		}
		wave6Ops, err = extractVerifiedOpsNamed(wave6Src, legacyVerifiedOpWave6Path, "verifiedOnnxOpsWave6", verifiedWave6DefRe)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
			return 1
		}
	}

	var errs []string
	errs = append(errs, lowerExtraErrs...)
	allowSet := make(map[string]bool, len(allowOps))
	for _, op := range allowOps {
		allowSet[op] = true
	}
	lowerSet := make(map[string]bool, len(lowerOps))
	for _, op := range lowerOps {
		lowerSet[op] = true
	}
	verifiedSet := make(map[string]bool, len(verifiedOps))
	for _, op := range verifiedOps {
		verifiedSet[op] = true
	}
	wave2Set := make(map[string]bool, len(wave2Ops))
	for _, op := range wave2Ops {
		wave2Set[op] = true
	}
	wave3Set := make(map[string]bool, len(wave3Ops))
	for _, op := range wave3Ops {
		wave3Set[op] = true
	}
	wave4Set := make(map[string]bool, len(wave4Ops))
	for _, op := range wave4Ops {
		wave4Set[op] = true
	}
	wave5Set := make(map[string]bool, len(wave5Ops))
	for _, op := range wave5Ops {
		wave5Set[op] = true
	}
	wave6Set := make(map[string]bool, len(wave6Ops))
	for _, op := range wave6Ops {
		wave6Set[op] = true
	}

	// Invariant 1: Every ONNX opType dispatched in Lower.lean must be in legacy-onnx-ops.txt.
	for _, op := range lowerOps {
		if !allowSet[op] {
			errs = append(errs, fmt.Sprintf("unverified ONNX op %q dispatched in %s is not in %s (add it to %s + %s instead)",
				op, legacyLowerPath, legacyAllowlistPath, legacyVerifiedOpPath, legacyProofsPath))
		}
	}

	// Invariant 1b (Layer B): Every ONNX opType matched outside decodeOnnxToHighGraph in Lower.lean
	// must also belong to legacy-onnx-ops.txt (blocks helper-function op dispatch bypass).
	for _, op := range outsideOps {
		if !allowSet[op] {
			errs = append(errs, fmt.Sprintf("unverified ONNX op %q matched outside decodeOnnxToHighGraph in %s is not in %s",
				op, legacyLowerPath, legacyAllowlistPath))
		}
	}

	// P1-1: Audit Vane/Frontend/Onnx.lean (guillemets + exact opType sites).
	if err := auditOnnxAstFile(root); err != nil {
		fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
		return 1
	}

	// Invariant 1c (Layer B): No other .lean file under Vane/ may reference OnnxNode/OnnxGraph/OnnxModel/opType.
	otherVaneErrs, err := auditOtherVaneFiles(root)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
		return 1
	}
	errs = append(errs, otherVaneErrs...)

	// Invariant 2: legacy-onnx-ops.txt must be disjoint from verifiedOnnxOps (Wave 1),
	// verifiedOnnxOpsWave2 (Wave 2), verifiedOnnxOpsWave3 (Wave 3), verifiedOnnxOpsWave4 (Wave 4),
	// verifiedOnnxOpsWave5 (Wave 5), and verifiedOnnxOpsWave6 (Wave 6), and Waves 1..6 must be mutually disjoint.
	for _, op := range allowOps {
		if verifiedSet[op] {
			errs = append(errs, fmt.Sprintf("ONNX op %q is in both verifiedOnnxOps (%s) and %s; remove it from %s",
				op, legacyVerifiedOpPath, legacyAllowlistPath, legacyAllowlistPath))
		}
		if wave2Set[op] {
			errs = append(errs, fmt.Sprintf("ONNX op %q is in both verifiedOnnxOpsWave2 (%s) and %s; remove it from %s",
				op, legacyVerifiedOpWave2Path, legacyAllowlistPath, legacyAllowlistPath))
		}
		if wave3Set[op] {
			errs = append(errs, fmt.Sprintf("ONNX op %q is in both verifiedOnnxOpsWave3 (%s) and %s; remove it from %s",
				op, legacyVerifiedOpWave3Path, legacyAllowlistPath, legacyAllowlistPath))
		}
		if wave4Set[op] {
			errs = append(errs, fmt.Sprintf("ONNX op %q is in both verifiedOnnxOpsWave4 (%s) and %s; remove it from %s",
				op, legacyVerifiedOpWave4Path, legacyAllowlistPath, legacyAllowlistPath))
		}
		if wave5Set[op] {
			errs = append(errs, fmt.Sprintf("ONNX op %q is in both verifiedOnnxOpsWave5 (%s) and %s; remove it from %s",
				op, legacyVerifiedOpWave5Path, legacyAllowlistPath, legacyAllowlistPath))
		}
		if wave6Set[op] {
			errs = append(errs, fmt.Sprintf("ONNX op %q is in both verifiedOnnxOpsWave6 (%s) and %s; remove it from %s",
				op, legacyVerifiedOpWave6Path, legacyAllowlistPath, legacyAllowlistPath))
		}
	}
	for _, op := range wave2Ops {
		if verifiedSet[op] {
			errs = append(errs, fmt.Sprintf("ONNX op %q is in both verifiedOnnxOps (%s) and verifiedOnnxOpsWave2 (%s)",
				op, legacyVerifiedOpPath, legacyVerifiedOpWave2Path))
		}
	}
	for _, op := range wave3Ops {
		if verifiedSet[op] {
			errs = append(errs, fmt.Sprintf("ONNX op %q is in both verifiedOnnxOps (%s) and verifiedOnnxOpsWave3 (%s)",
				op, legacyVerifiedOpPath, legacyVerifiedOpWave3Path))
		}
		if wave2Set[op] {
			errs = append(errs, fmt.Sprintf("ONNX op %q is in both verifiedOnnxOpsWave2 (%s) and verifiedOnnxOpsWave3 (%s)",
				op, legacyVerifiedOpWave2Path, legacyVerifiedOpWave3Path))
		}
	}
	for _, op := range wave4Ops {
		if verifiedSet[op] {
			errs = append(errs, fmt.Sprintf("ONNX op %q is in both verifiedOnnxOps (%s) and verifiedOnnxOpsWave4 (%s)",
				op, legacyVerifiedOpPath, legacyVerifiedOpWave4Path))
		}
		if wave2Set[op] {
			errs = append(errs, fmt.Sprintf("ONNX op %q is in both verifiedOnnxOpsWave2 (%s) and verifiedOnnxOpsWave4 (%s)",
				op, legacyVerifiedOpWave2Path, legacyVerifiedOpWave4Path))
		}
		if wave3Set[op] {
			errs = append(errs, fmt.Sprintf("ONNX op %q is in both verifiedOnnxOpsWave3 (%s) and verifiedOnnxOpsWave4 (%s)",
				op, legacyVerifiedOpWave3Path, legacyVerifiedOpWave4Path))
		}
	}
	for _, op := range wave5Ops {
		if verifiedSet[op] {
			errs = append(errs, fmt.Sprintf("ONNX op %q is in both verifiedOnnxOps (%s) and verifiedOnnxOpsWave5 (%s)",
				op, legacyVerifiedOpPath, legacyVerifiedOpWave5Path))
		}
		if wave2Set[op] {
			errs = append(errs, fmt.Sprintf("ONNX op %q is in both verifiedOnnxOpsWave2 (%s) and verifiedOnnxOpsWave5 (%s)",
				op, legacyVerifiedOpWave2Path, legacyVerifiedOpWave5Path))
		}
		if wave3Set[op] {
			errs = append(errs, fmt.Sprintf("ONNX op %q is in both verifiedOnnxOpsWave3 (%s) and verifiedOnnxOpsWave5 (%s)",
				op, legacyVerifiedOpWave3Path, legacyVerifiedOpWave5Path))
		}
		if wave4Set[op] {
			errs = append(errs, fmt.Sprintf("ONNX op %q is in both verifiedOnnxOpsWave4 (%s) and verifiedOnnxOpsWave5 (%s)",
				op, legacyVerifiedOpWave4Path, legacyVerifiedOpWave5Path))
		}
	}
	for _, op := range wave6Ops {
		if verifiedSet[op] {
			errs = append(errs, fmt.Sprintf("ONNX op %q is in both verifiedOnnxOps (%s) and verifiedOnnxOpsWave6 (%s)",
				op, legacyVerifiedOpPath, legacyVerifiedOpWave6Path))
		}
		if wave2Set[op] {
			errs = append(errs, fmt.Sprintf("ONNX op %q is in both verifiedOnnxOpsWave2 (%s) and verifiedOnnxOpsWave6 (%s)",
				op, legacyVerifiedOpWave2Path, legacyVerifiedOpWave6Path))
		}
		if wave3Set[op] {
			errs = append(errs, fmt.Sprintf("ONNX op %q is in both verifiedOnnxOpsWave3 (%s) and verifiedOnnxOpsWave6 (%s)",
				op, legacyVerifiedOpWave3Path, legacyVerifiedOpWave6Path))
		}
		if wave4Set[op] {
			errs = append(errs, fmt.Sprintf("ONNX op %q is in both verifiedOnnxOpsWave4 (%s) and verifiedOnnxOpsWave6 (%s)",
				op, legacyVerifiedOpWave4Path, legacyVerifiedOpWave6Path))
		}
		if wave5Set[op] {
			errs = append(errs, fmt.Sprintf("ONNX op %q is in both verifiedOnnxOpsWave5 (%s) and verifiedOnnxOpsWave6 (%s)",
				op, legacyVerifiedOpWave5Path, legacyVerifiedOpWave6Path))
		}
	}

	// Invariant 3: Every entry in legacy-onnx-ops.txt must actually exist in Lower.lean (no stale entries).
	for _, op := range allowOps {
		if !lowerSet[op] {
			errs = append(errs, fmt.Sprintf("stale entry %q in %s is not dispatched in %s; remove it to tighten the ratchet",
				op, legacyAllowlistPath, legacyLowerPath))
		}
	}

	// Invariant 4: Every op in verifiedOnnxOps must have a real soundness theorem + all 5 exact registry theorems.
	proofErrs, err := checkVerifiedProofs(proofsSrc, legacyProofsPath, verifiedOps)
	if err != nil {
		fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
		return 1
	}
	errs = append(errs, proofErrs...)

	// Invariant 4b (Wave 2): Every op in verifiedOnnxOpsWave2 must have a real soundness witness + all 8 frozen theorems.
	if hasWave2 {
		proofWave2Errs, err := checkVerifiedWave2Proofs(proofsWave2Src, legacyProofsWave2Path, wave2Ops)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
			return 1
		}
		errs = append(errs, proofWave2Errs...)
	}

	// Invariant 4c (Wave 3): Every op in verifiedOnnxOpsWave3 must have a real soundness witness + all 13 frozen theorems.
	if hasWave3 {
		proofWave3Errs, err := checkVerifiedWave3Proofs(proofsWave3Src, legacyProofsWave3Path, wave3Ops)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
			return 1
		}
		errs = append(errs, proofWave3Errs...)
	}

	// Invariant 4d (Wave 4): Every op in verifiedOnnxOpsWave4 must have a real soundness witness + all 13 frozen theorems.
	if hasWave4 {
		proofWave4Errs, err := checkVerifiedWave4Proofs(proofsWave4Src, legacyProofsWave4Path, wave4Ops)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
			return 1
		}
		errs = append(errs, proofWave4Errs...)
	}

	// Invariant 4e (Wave 5): Every op in verifiedOnnxOpsWave5 must have a real soundness witness + all 15 frozen theorems.
	if hasWave5 {
		proofWave5Errs, err := checkVerifiedWave5Proofs(proofsWave5Src, legacyProofsWave5Path, wave5Ops)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
			return 1
		}
		errs = append(errs, proofWave5Errs...)
	}

	// Invariant 4f (Wave 6): Every op in verifiedOnnxOpsWave6 must have a real soundness witness + all 12 frozen theorems.
	if hasWave6 {
		proofWave6Errs, err := checkVerifiedWave6Proofs(proofsWave6Src, legacyProofsWave6Path, wave6Ops)
		if err != nil {
			fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %v\n", err)
			return 1
		}
		errs = append(errs, proofWave6Errs...)
	}

	sort.Strings(errs)
	for _, e := range errs {
		fmt.Fprintf(stderr, "[FAIL] legacy-ratchet: %s\n", e)
	}
	if len(errs) > 0 {
		return 1
	}
	if hasWave5 && hasWave6 {
		fmt.Fprintf(stdout, "[PASS] legacy-ratchet: %d verified ONNX op(s) proven (%d Wave 1 + %d Wave 2 + %d Wave 3 + %d Wave 4 + %d Wave 5 + %d Wave 6); %d legacy ONNX op(s) pinned in %s (disjoint, sorted, zero drift)\n",
			len(verifiedOps)+len(wave2Ops)+len(wave3Ops)+len(wave4Ops)+len(wave5Ops)+len(wave6Ops), len(verifiedOps), len(wave2Ops), len(wave3Ops), len(wave4Ops), len(wave5Ops), len(wave6Ops), len(allowOps), legacyAllowlistPath)
	} else if hasWave6 {
		fmt.Fprintf(stdout, "[PASS] legacy-ratchet: %d verified ONNX op(s) proven (%d Wave 1 + %d Wave 2 + %d Wave 3 + %d Wave 4 + %d Wave 6); %d legacy ONNX op(s) pinned in %s (disjoint, sorted, zero drift)\n",
			len(verifiedOps)+len(wave2Ops)+len(wave3Ops)+len(wave4Ops)+len(wave6Ops), len(verifiedOps), len(wave2Ops), len(wave3Ops), len(wave4Ops), len(wave6Ops), len(allowOps), legacyAllowlistPath)
	} else if hasWave5 {
		fmt.Fprintf(stdout, "[PASS] legacy-ratchet: %d verified ONNX op(s) proven (%d Wave 1 + %d Wave 2 + %d Wave 3 + %d Wave 4 + %d Wave 5); %d legacy ONNX op(s) pinned in %s (disjoint, sorted, zero drift)\n",
			len(verifiedOps)+len(wave2Ops)+len(wave3Ops)+len(wave4Ops)+len(wave5Ops), len(verifiedOps), len(wave2Ops), len(wave3Ops), len(wave4Ops), len(wave5Ops), len(allowOps), legacyAllowlistPath)
	} else if hasWave4 {
		fmt.Fprintf(stdout, "[PASS] legacy-ratchet: %d verified ONNX op(s) proven (%d Wave 1 + %d Wave 2 + %d Wave 3 + %d Wave 4); %d legacy ONNX op(s) pinned in %s (disjoint, sorted, zero drift)\n",
			len(verifiedOps)+len(wave2Ops)+len(wave3Ops)+len(wave4Ops), len(verifiedOps), len(wave2Ops), len(wave3Ops), len(wave4Ops), len(allowOps), legacyAllowlistPath)
	} else if hasWave3 {
		fmt.Fprintf(stdout, "[PASS] legacy-ratchet: %d verified ONNX op(s) proven (%d Wave 1 + %d Wave 2 + %d Wave 3); %d legacy ONNX op(s) pinned in %s (disjoint, sorted, zero drift)\n",
			len(verifiedOps)+len(wave2Ops)+len(wave3Ops), len(verifiedOps), len(wave2Ops), len(wave3Ops), len(allowOps), legacyAllowlistPath)
	} else if hasWave2 {
		fmt.Fprintf(stdout, "[PASS] legacy-ratchet: %d verified ONNX op(s) proven (%d Wave 1 + %d Wave 2); %d legacy ONNX op(s) pinned in %s (disjoint, sorted, zero drift)\n",
			len(verifiedOps)+len(wave2Ops), len(verifiedOps), len(wave2Ops), len(allowOps), legacyAllowlistPath)
	} else {
		fmt.Fprintf(stdout, "[PASS] legacy-ratchet: %d verified ONNX op(s) proven in %s; %d legacy ONNX op(s) pinned in %s (disjoint, sorted, zero drift)\n",
			len(verifiedOps), legacyProofsPath, len(allowOps), legacyAllowlistPath)
	}
	return 0
}
