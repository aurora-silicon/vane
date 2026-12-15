module

public import Test.Harness
import Vane.Frontend.Lower

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Verify
open Vane.Pe
open Vane.UnifiedChain
open Vane.Frontend.Onnx
open Vane.Frontend.Lower
open Vane.Spec
open Vane.Spec.Machine

/-!
# End-to-End Sealed ONNX → HWX Tests (`Test.E2E`)

End-to-end anti-vacuity, boundary, negative, and 0-ULP numerical parity tests for
`compileOnnxBytes`, `evalOnnxBytes`, and `runProgram` (`sim-hwx`) across `h16` and `h17`.
-/

namespace E2ETests

private def pbVITyped (name : String) (dims : Array Int) (elemType : Int) : ProtoBuilder := Id.run do
  let mut sh := ProtoBuilder.empty
  for d in dims do
    sh := sh.writeMessage 1 (ProtoBuilder.empty.writeInt64 1 d)
  let tt := (ProtoBuilder.empty.writeInt64 1 elemType).writeMessage 2 sh
  let tp := ProtoBuilder.empty.writeMessage 1 tt
  (ProtoBuilder.empty.writeString 1 name).writeMessage 2 tp

private def pbTensorFp16Raw (name : String) (dims : Array Int) (words : Array UInt16) : ProtoBuilder :=
  let b := (ProtoBuilder.empty.writeString 8 name).writeInt64 2 onnxFloat16
  let b := if dims.isEmpty then b else b.writePackedInt64 1 dims
  b.writeBytes 9 (u16ArrayToBytes words)

private def mkReluTestOnnx (dims : Array Int) (opType : String := "Relu")
    (attrs : Array ProtoBuilder := #[])
    (elemType : Int := onnxFloat16)
    (inits : Array ProtoBuilder := #[]) : ByteArray :=
  let nd := pbNode opType "op0" #["x"] #["y"] attrs
  let viIn := pbVITyped "x" dims elemType
  let viOut := pbVITyped "y" dims elemType
  let g := pbGraph "test_relu" #[viIn] #[viOut] inits #[nd]
  pbWrapModel 17 g

private def testFp16Values : Array UInt16 := #[
  0x0000, -- +0.0
  0x8000, -- -0.0
  0x3c00, -- +1.0
  0xbc00, -- -1.0
  0x4200, -- +3.0
  0xc200, -- -3.0
  0x0001, -- +min subnormal
  0x8001, -- -min subnormal
  0x03ff, -- +max subnormal
  0x83ff, -- -max subnormal
  0x0400, -- +min normal
  0x8400, -- -min normal
  0x7bff, -- +max finite
  0xfbff, -- -max finite
  0x7c00, -- +Inf
  0xfc00  -- -Inf
]

private def mkSurfaceFromPattern (d : TensorDims) (vals : Array UInt16) : Machine.Surface UInt16 :=
  surfaceOf d fun ch r col =>
    let idx := ((ch.val * d.h + r.val) * d.w + col.val) % vals.size
    vals.getD idx 0x0000

/-- Compile an ONNX model for both `h16` and `h17`, verify HWX task summaries,
    and assert 0-ULP bit-exact parity between `evalOnnxBytes` and `runProgram`
    across all active `(ch, r, col)` coordinates of `outD`. -/
private def checkOnnx0Ulp (label : String) (rawOnnx : ByteArray)
    (inSurfs : Array (Machine.Surface UInt16)) (outD : TensorDims)
    (expectNonNaN : Option Bool := none)
    (checkSummary : TaskVerifySummary → Except String Unit := fun _ => pure ()) :
    Except String Unit := do
  -- `evalOnnxBytes` is target-independent, so compute reference outputs once.
  let wantSurfs ← evalOnnxBytes rawOnnx { target := .h16 } inSurfs
  if wantSurfs.size != 1 then
    throw s!"{label}: expected 1 output surface from evalOnnxBytes, got {wantSurfs.size}"
  let want := wantSurfs[0]!
  for tgt in #[Target.h16, Target.h17] do
    let opts : CompileOnnxOpts := { target := tgt }
    let chain ← compileOnnxBytes rawOnnx opts
    if let some exp := expectNonNaN then
      let gotFlag := unifiedChainRequiresNonNaNInputs chain
      if gotFlag != exp then
        throw s!"{label}/{tgt.name}: expected requires_non_nan_inputs={exp}, got {gotFlag}"
    if chain.stageHwx.size != 1 then
      throw s!"{label}/{tgt.name}: expected 1 stage HWX, got {chain.stageHwx.size}"
    let some vh := chain.stageHwx[0]?
      | throw s!"{label}/{tgt.name}: missing stageHwx[0]"
    let summ ← verifyHwxTasksSummary vh.hwx vh.info (requireKnownTask := true)
    checkSummary summ
    let gotSurfs ← runProgram vh.hwx vh.info inSurfs
    if gotSurfs.size != 1 then
      throw s!"{label}/{tgt.name}: expected 1 output surface from runProgram, got {gotSurfs.size}"
    let got := gotSurfs[0]!
    for hCh : ch in [:outD.c] do
      for hR : r in [:outD.h] do
        for hCol : col in [:outD.w] do
          let wv := elem outD want ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
          let gv := elem outD got ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
          if gv != wv then
            throw s!"{label}/{tgt.name}: 0-ULP mismatch at ({ch},{r},{col}): got={repr gv} want={repr wv}"

/-- Compile a full model for both `h16` and `h17`, verify HWX task summaries,
    and assert 0-ULP bit-exact cross-target parity (`h16 == h17`), finiteness of
    every output element, and an optional non-triviality/value predicate on the
    `h17` output surface. -/
private def checkOnnxCrossTarget (label : String) (rawOnnx : ByteArray)
    (inSurfs : Array (Machine.Surface UInt16)) (outD : TensorDims)
    (expectNonNaN : Option Bool := none)
    (checkSummary : Target → TaskVerifySummary → Except String Unit := fun _ _ => pure ())
    (checkOutput : Machine.Surface UInt16 → Except String Unit := fun _ => pure ()) :
    Except String Unit := do
  let chain16 ← compileOnnxBytes rawOnnx { target := .h16 }
  let chain17 ← compileOnnxBytes rawOnnx { target := .h17 }
  if let some exp := expectNonNaN then
    if unifiedChainRequiresNonNaNInputs chain16 != exp || unifiedChainRequiresNonNaNInputs chain17 != exp then
      throw s!"{label}: expected requires_non_nan_inputs={exp} on h16 & h17"
  let some vh16 := chain16.stageHwx[0]? | throw s!"{label}/h16: missing stageHwx[0]"
  let some vh17 := chain17.stageHwx[0]? | throw s!"{label}/h17: missing stageHwx[0]"
  let s16 ← verifyHwxTasksSummary vh16.hwx vh16.info (requireKnownTask := true)
  let s17 ← verifyHwxTasksSummary vh17.hwx vh17.info (requireKnownTask := true)
  checkSummary .h16 s16
  checkSummary .h17 s17
  let got16 ← runProgram vh16.hwx vh16.info inSurfs
  let got17 ← runProgram vh17.hwx vh17.info inSurfs
  if got16.size != 1 || got17.size != 1 then
    throw s!"{label}: expected 1 output from runProgram"
  for hCh : ch in [:outD.c] do
    for hR : r in [:outD.h] do
      for hCol : col in [:outD.w] do
        let g16 := elem outD got16[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
        let g17 := elem outD got17[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
        if g16 != g17 then
          throw s!"{label}: h16 vs h17 mismatch at ({ch},{r},{col}): h16={repr g16} h17={repr g17}"
        match g17 with
        | none => throw s!"{label}: missing output element at ({ch},{r},{col})"
        | some v =>
          if !f16IsFinite v then
            throw s!"{label}: non-finite output {repr v} at ({ch},{r},{col})"
  checkOutput got17[0]!

private def checkReluModelBytes (label : String) (rawOnnx : ByteArray)
    (d : TensorDims) : Except String Unit := do
  let inSurf := mkSurfaceFromPattern d testFp16Values
  checkOnnx0Ulp label rawOnnx #[inSurf] d (expectNonNaN := some true)
  let wantSurfs ← evalOnnxBytes rawOnnx { target := .h17 } #[inSurf]
  let want := wantSurfs[0]!
  for hCh : ch in [:d.c] do
    for hR : r in [:d.h] do
      for hCol : col in [:d.w] do
        let inp := elem d inSurf ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
        let wv := elem d want ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
        match inp, wv with
        | some iv, some ov =>
          let expected := onnxFp16Relu iv
          if ov != expected then
            throw s!"{label}: evalOnnxBytes mismatch at ({ch},{r},{col}): in={repr iv} got={repr ov} want={repr expected}"
        | _, _ =>
          throw s!"{label}: missing active element at ({ch},{r},{col})"

public def runE2ETests (parallel : Bool := true) : IO (Array TestResult) := do
  -- Fail closed if the pinned real ONNX corpus files are missing.
  let diskBytes ← IO.FS.readBinFile "tests/models/relu_fp16.onnx"
  let dncnnBytes ← IO.FS.readBinFile "tests/models/dncnn20_fp16.onnx"
  let mbv2Bytes ← IO.FS.readBinFile "tests/models/mobilenetv2_compact_fp16.onnx"

  let mut tasks : Array (Unit → TestResult) := #[]

  tasks := tasks.push (fun () => checkOk "v3 e2e: pinned tests/models/relu_fp16.onnx compiles & matches evalOnnxBytes <-> runProgram bit-exactly (0 ULP) on h16 & h17" (do
    let d : TensorDims := { c := 16, h := 8, w := 8 }
    checkReluModelBytes "relu_fp16" diskBytes d
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e: pinned relu_fp16.onnx compiles under strip-height auto, partition auto, and spatial-tile 2x2 on h17" (do
    let _ ← compileOnnxBytes diskBytes { target := .h17, stripMode := .auto }
    let _ ← compileOnnxBytes diskBytes { target := .h17, partitionMode := .auto }
    let _ ← compileOnnxBytes diskBytes { target := .h17, spatialTileMode := .grid { gridH := 2, gridW := 2 } }
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e: onnxFp16Relu preserves IEEE NaN and maps -0.0/-Inf -> +0.0" (do
    for nanBits in #[0x7e00, 0x7c01, 0xfe00, 0xffff] do
      if onnxFp16Relu nanBits != nanBits then
        throw s!"expected onnxFp16Relu({repr nanBits}) = {repr nanBits}"
    if onnxFp16Relu 0x8000 != 0x0000 then throw "expected onnxFp16Relu(-0.0) = +0.0"
    if onnxFp16Relu 0xfc00 != 0x0000 then throw "expected onnxFp16Relu(-Inf) = +0.0"
    if onnxFp16Relu 0x7c00 != 0x7c00 then throw "expected onnxFp16Relu(+Inf) = +Inf"
    if onnxFp16Relu 0x3c00 != 0x3c00 then throw "expected onnxFp16Relu(+1.0) = +1.0"
    if onnxFp16Relu 0xbc00 != 0x0000 then throw "expected onnxFp16Relu(-1.0) = +0.0"
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "v3 e2e neg: unsupported ONNX op (Erf) fails closed" (do
    let raw := mkReluTestOnnx #[1, 16, 8, 8] "Erf"
    compileOnnxBytes raw { target := .h17 }
  ) "unsupported ONNX op")

  tasks := tasks.push (fun () => checkErr "v3 e2e neg: non-FP16 ONNX input fails closed" (do
    let raw := mkReluTestOnnx #[1, 16, 8, 8] "Relu" #[] onnxFloat
    compileOnnxBytes raw { target := .h17 }
  ) "FLOAT16")

  tasks := tasks.push (fun () => checkErr "v3 e2e neg: ONNX subgraph attribute (AttributeProto.g field 6) fails closed" (do
    let subG := pbGraph "sub" #[pbVITyped "a" #[1, 4, 4, 4] onnxFloat16] #[pbVITyped "b" #[1, 4, 4, 4] onnxFloat16] #[] #[]
    let gAttr := (ProtoBuilder.empty.writeString 1 "body").writeMessage 6 subG
    let raw := mkReluTestOnnx #[1, 16, 8, 8] "Relu" #[gAttr]
    compileOnnxBytes raw { target := .h17 }
  ) "subgraph")

  tasks := tasks.push (fun () => checkErr "v3 e2e neg: ONNX subgraph attribute type (AttributeProto.type=GRAPH) fails closed" (do
    let gAttr := (ProtoBuilder.empty.writeString 1 "body").writeInt64 20 5
    let raw := mkReluTestOnnx #[1, 16, 8, 8] "Relu" #[gAttr]
    compileOnnxBytes raw { target := .h17 }
  ) "subgraph")

  tasks := tasks.push (fun () => checkErr "v3 e2e neg: non-FP16 ONNX initializer fails closed" (do
    let initT := (((ProtoBuilder.empty.writeString 8 "w").writeInt64 2 onnxFloat).writePackedInt64 1 #[1]).writeBytes 9 (ByteArray.mk #[0, 0, 0x80, 0x3f])
    let raw := mkReluTestOnnx #[1, 16, 8, 8] "Relu" #[] onnxFloat16 #[initT]
    compileOnnxBytes raw { target := .h17 }
  ) "FLOAT16")

  tasks := tasks.push (fun () => checkErr "v3 e2e neg: external-data ONNX initializer fails closed" (do
    let initT := ((((ProtoBuilder.empty.writeString 8 "w").writeInt64 2 onnxFloat16).writePackedInt64 1 #[1]).writeInt64 14 1).writeBytes 9 (u16ArrayToBytes #[0x3c00])
    let raw := mkReluTestOnnx #[1, 16, 8, 8] "Relu" #[] onnxFloat16 #[initT]
    compileOnnxBytes raw { target := .h17 }
  ) "data_location")

  tasks := tasks.push (fun () => checkOk "v3 e2e spec: evalOnnxBytes supports Sub (same-shape and right-aligned broadcast) matching peF16Binary .sub" (do
    let dA : TensorDims := { c := 4, h := 4, w := 8 }
    let dB : TensorDims := { c := 4, h := 1, w := 1 }
    let nd := pbNode "Sub" "sub0" #["a", "b"] #["y"] #[]
    let gSame := pbGraph "test_sub_same" #[pbVITyped "a" #[1, 4, 4, 8] onnxFloat16, pbVITyped "b" #[1, 4, 4, 8] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 4, 8] onnxFloat16] #[] #[nd]
    let rawSame := pbWrapModel 17 gSame
    let sA := mkSurfaceFromPattern dA testFp16Values
    let sB := mkSurfaceFromPattern dA (testFp16Values.reverse)
    let outsSame ← evalOnnxBytes rawSame { target := .h17 } #[sA, sB]
    if outsSame.size != 1 then throw "expected 1 output for Sub same-shape"
    for hCh : ch in [:dA.c] do
      for hR : r in [:dA.h] do
        for hCol : col in [:dA.w] do
          let av := (elem dA sA ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩).getD 0
          let bv := (elem dA sB ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩).getD 0
          let gv := (elem dA outsSame[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩).getD 0
          let want := peF16Binary .sub av bv
          if gv != want then
            throw s!"Sub same-shape mismatch at ({ch},{r},{col}): got={repr gv} want={repr want}"
    let gBcast := pbGraph "test_sub_bcast" #[pbVITyped "a" #[1, 4, 4, 8] onnxFloat16, pbVITyped "b" #[1, 4, 1, 1] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 4, 8] onnxFloat16] #[] #[nd]
    let rawBcast := pbWrapModel 17 gBcast
    let sBcast := mkSurfaceFromPattern dB #[0x3c00, 0xbc00, 0x4000, 0x0000]
    let outsBcast ← evalOnnxBytes rawBcast { target := .h17 } #[sA, sBcast]
    if outsBcast.size != 1 then throw "expected 1 output for Sub broadcast"
    for hCh : ch in [:dA.c] do
      for hR : r in [:dA.h] do
        for hCol : col in [:dA.w] do
          let av := (elem dA sA ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩).getD 0
          let bv := (elem dB sBcast ⟨ch, hCh.2.1⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩).getD 0
          let gv := (elem dA outsBcast[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩).getD 0
          let want := peF16Binary .sub av bv
          if gv != want then
            throw s!"Sub broadcast mismatch at ({ch},{r},{col}): got={repr gv} want={repr want}"
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e: Sub (same-shape and broadcast) compiles & matches evalOnnxBytes <-> runProgram (0 ULP) on h16 & h17" (do
    let dA : TensorDims := { c := 8, h := 8, w := 8 }
    let dB : TensorDims := { c := 8, h := 1, w := 1 }
    let nd := pbNode "Sub" "sub0" #["a", "b"] #["y"] #[]
    let rawSame := pbWrapModel 17 (pbGraph "test_sub_same"
      #[pbVITyped "a" #[1, 8, 8, 8] onnxFloat16, pbVITyped "b" #[1, 8, 8, 8] onnxFloat16]
      #[pbVITyped "y" #[1, 8, 8, 8] onnxFloat16] #[] #[nd])
    let rawBcast := pbWrapModel 17 (pbGraph "test_sub_bcast"
      #[pbVITyped "a" #[1, 8, 8, 8] onnxFloat16, pbVITyped "b" #[1, 8, 1, 1] onnxFloat16]
      #[pbVITyped "y" #[1, 8, 8, 8] onnxFloat16] #[] #[nd])
    let valsWithNan := testFp16Values ++ #[0x7e00, 0xfe00]
    let sA := mkSurfaceFromPattern dA valsWithNan
    let sB := mkSurfaceFromPattern dA valsWithNan.reverse
    let sBcast := mkSurfaceFromPattern dB #[0x3c00, 0xbc00, 0x4000, 0x0000, 0x3800, 0xb800, 0x7e00, 0x4200]
    checkOnnx0Ulp "sub_same" rawSame #[sA, sB] dA (expectNonNaN := some false)
    checkOnnx0Ulp "sub_bcast" rawBcast #[sA, sBcast] dA (expectNonNaN := some false)
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e: residual Relu+Sub (x - Relu(x)) compiles (h16/h17/strip/partition/tile) & matches evalOnnxBytes <-> runProgram (0 ULP)" (do
    let d : TensorDims := { c := 16, h := 8, w := 8 }
    let nRelu := pbNode "Relu" "relu0" #["x"] #["r"] #[]
    let nSub := pbNode "Sub" "sub0" #["x", "r"] #["y"] #[]
    let raw := pbWrapModel 17 (pbGraph "test_res_sub"
      #[pbVITyped "x" #[1, 16, 8, 8] onnxFloat16]
      #[pbVITyped "y" #[1, 16, 8, 8] onnxFloat16] #[] #[nRelu, nSub])
    let sX := mkSurfaceFromPattern d testFp16Values
    checkOnnx0Ulp "res_sub" raw #[sX] d (expectNonNaN := some true)
    let _ ← compileOnnxBytes raw { target := .h17, stripMode := .auto }
    let _ ← compileOnnxBytes raw { target := .h17, partitionMode := .auto }
    let _ ← compileOnnxBytes raw { target := .h17, spatialTileMode := .grid { gridH := 2, gridW := 2 } }
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e: Add (same-shape and broadcast) compiles & matches evalOnnxBytes <-> runProgram (0 ULP) on h16 & h17" (do
    let dA : TensorDims := { c := 4, h := 4, w := 8 }
    let dC : TensorDims := { c := 4, h := 1, w := 1 }
    let cases : Array (String × Array Int × TensorDims × Array UInt16 × Array UInt16) := #[
      ("same_shape", #[1, 4, 4, 8], dA, testFp16Values, testFp16Values.reverse),
      ("bcast_c",    #[1, 4, 1, 1], dC, testFp16Values, #[0x3c00, 0xbc00, 0x4000, 0x3800])
    ]
    for (label, bDims, dB, aPat, bPat) in cases do
      let raw := pbWrapModel 17 (pbGraph s!"test_add_{label}"
        #[pbVITyped "a" #[1, 4, 4, 8] onnxFloat16, pbVITyped "b" bDims onnxFloat16]
        #[pbVITyped "y" #[1, 4, 4, 8] onnxFloat16] #[] #[pbNode "Add" "add0" #["a", "b"] #["y"] #[]])
      checkOnnx0Ulp s!"add/{label}" raw #[mkSurfaceFromPattern dA aPat, mkSurfaceFromPattern dB bPat]
        dA (expectNonNaN := some false)
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e: Clip (ReLU6 [0,6], general [-1.5,2.5], min==max [1,1], fused Conv+ReLU6/Clip, and multi-consumer fusion suppression) on h16 & h17" (do
    let d : TensorDims := { c := 4, h := 4, w := 8 }
    let clipPat : Array UInt16 := #[0xc800, 0xbe00, 0xbc00, 0x8000, 0x0000, 0x3800, 0x3c00, 0x4200, 0x4600, 0x4800, 0x7bff, 0xfbff]
    let clipCases : Array (String × UInt16 × UInt16) := #[
      ("relu6",   0x0000, 0x4600),
      ("general", 0xbe00, 0x4100),
      ("eq_bounds", 0x3c00, 0x3c00)
    ]
    for (label, loW, hiW) in clipCases do
      let raw := pbWrapModel 17 (pbGraph s!"test_clip_{label}"
        #[pbVITyped "x" #[1, 4, 4, 8] onnxFloat16]
        #[pbVITyped "y" #[1, 4, 4, 8] onnxFloat16]
        #[pbTensorFp16Raw "c_min" #[] #[loW], pbTensorFp16Raw "c_max" #[] #[hiW]]
        #[pbNode "Clip" "clip0" #["x", "c_min", "c_max"] #["y"] #[]])
      checkOnnx0Ulp s!"clip/{label}" raw #[mkSurfaceFromPattern d clipPat] d (expectNonNaN := some true)
    -- Fused Conv 1x1 + Clip(0, 6) (ReLU6) and Conv 1x1 + general Clip(-1.5, 2.5) must each fold into 1 neConv and 0 neAct
    let wWords : Array UInt16 := (List.range 16).toArray.map fun i => if i % 2 == 0 then 0x3800 else 0xb400
    let bWords : Array UInt16 := #[0x3c00, 0xbc00, 0x4400, 0x0000]
    let tW := pbTensorFp16Raw "w" #[4, 4, 1, 1] wWords
    let tB := pbTensorFp16Raw "b" #[4] bWords
    let sX := mkSurfaceFromPattern d #[0x3800, 0xb800, 0x4200, 0x4500, 0x0000, 0xbc00, 0x4000, 0x3400]
    for (label, loW, hiW) in #[("conv_relu6", (0x0000 : UInt16), (0x4600 : UInt16)),
                                ("conv_clip_general", 0xbe00, 0x4100)] do
      let rawFused := pbWrapModel 17 (pbGraph s!"test_{label}"
        #[pbVITyped "x" #[1, 4, 4, 8] onnxFloat16]
        #[pbVITyped "y" #[1, 4, 4, 8] onnxFloat16]
        #[tW, tB, pbTensorFp16Raw "c_min" #[] #[loW], pbTensorFp16Raw "c_max" #[] #[hiW]]
        #[pbNode "Conv" "conv0" #["x", "w", "b"] #["h"] #[pbAttrInts "kernel_shape" #[1, 1]],
          pbNode "Clip" "clip0" #["h", "c_min", "c_max"] #["y"] #[]])
      checkOnnx0Ulp label rawFused #[sX] d (expectNonNaN := some true) (checkSummary := fun summ => do
        if summ.total != 1 || summ.neConv != 1 || summ.neAct != 0 then
          throw s!"{label}: expected 1 fused neConv (0 neAct), got {repr summ}")
    -- Multi-consumer Conv -> (Clip, Add): fusion must be suppressed (1 neConv, 1 neAct)
    let rawMulti := pbWrapModel 17 (pbGraph "test_conv_multi_clip_add"
      #[pbVITyped "x" #[1, 4, 4, 8] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 4, 8] onnxFloat16]
      #[tW, tB, pbTensorFp16Raw "c_min" #[] #[0x0000], pbTensorFp16Raw "c_max" #[] #[0x4600]]
      #[pbNode "Conv" "conv0" #["x", "w", "b"] #["h"] #[pbAttrInts "kernel_shape" #[1, 1]],
        pbNode "Clip" "clip0" #["h", "c_min", "c_max"] #["c"] #[],
        pbNode "Add" "add0" #["h", "c"] #["y"] #[]])
    checkOnnx0Ulp "conv_multi_clip_add" rawMulti #[sX] d (expectNonNaN := some true)
      (checkSummary := fun summ => do
        if summ.neConv != 1 || summ.neAct != 1 then
          throw s!"conv_multi_clip_add: expected fusion suppressed (neConv=1, neAct=1), got {repr summ}")
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e neg: Clip rejects min > max and non-finite bounds (+Inf, NaN)" (do
    let mkClip (name : String) (loW hiW : UInt16) : ByteArray :=
      pbWrapModel 17 (pbGraph name
        #[pbVITyped "x" #[1, 4, 4, 8] onnxFloat16]
        #[pbVITyped "y" #[1, 4, 4, 8] onnxFloat16]
        #[pbTensorFp16Raw "c_min" #[] #[loW], pbTensorFp16Raw "c_max" #[] #[hiW]]
        #[pbNode "Clip" "clip0" #["x", "c_min", "c_max"] #["y"] #[]])
    for (label, loW, hiW, expectedSub) in #[
      ("min_gt_max", (0x4000 : UInt16), (0x3c00 : UInt16), "> max"),
      ("pos_inf_max", 0x0000, 0x7c00, "bounds must be finite FP16"),
      ("pos_inf_min", 0x7c00, 0x4600, "bounds must be finite FP16"),
      ("nan_min", 0x7e00, 0x4600, "bounds must be finite FP16"),
      ("nan_max", 0x0000, 0x7e00, "bounds must be finite FP16")
    ] do
      match compileOnnxBytes (mkClip label loW hiW) { target := .h17 } with
      | .ok _ => throw s!"expected Clip ({label}) to be rejected"
      | .error e =>
        if (e.splitOn expectedSub).length <= 1 then
          throw s!"Clip ({label}): expected error containing '{expectedSub}', got '{e}'"
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e: dead Relu + live Sub compiles & matches evalOnnxBytes <-> runProgram (0 ULP) even on NaN inputs" (do
    let d : TensorDims := { c := 4, h := 4, w := 8 }
    let raw := pbWrapModel 17 (pbGraph "test_dead_relu_sub"
      #[pbVITyped "a" #[1, 4, 4, 8] onnxFloat16, pbVITyped "b" #[1, 4, 4, 8] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 4, 8] onnxFloat16] #[]
      #[pbNode "Relu" "dead_relu" #["a"] #["unused"] #[],
        pbNode "Sub" "sub0" #["a", "b"] #["y"] #[]])
    let sA := mkSurfaceFromPattern d (testFp16Values ++ #[0x7e00])
    let sB := mkSurfaceFromPattern d (testFp16Values.reverse ++ #[0xfe00])
    checkOnnx0Ulp "dead_relu_sub" raw #[sA, sB] d (expectNonNaN := some false)
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e spec: evalOnnxBytes supports FP16 initializers (raw_data & int32_data) and Conv (dense 3x3 + bias + SAME_UPPER + depthwise)" (do
    let dIn : TensorDims := { c := 2, h := 4, w := 4 }
    let dOut : TensorDims := { c := 2, h := 4, w := 4 }
    -- Weight [2, 2, 3, 3] with center taps = 1.0 (identity channels) and others = 0.0
    let mut wWords : Array UInt16 := Array.replicate (2 * 2 * 9) 0x0000
    wWords := wWords.set! ((0 * 2 + 0) * 9 + 4) 0x3c00
    wWords := wWords.set! ((1 * 2 + 1) * 9 + 4) 0x3c00
    let bWords : Array UInt16 := #[0x3c00, 0xbc00] -- +1.0, -1.0
    let wInit := pbTensorFp16Raw "w" #[2, 2, 3, 3] wWords
    -- Encode bias using int32_data (field 5) to exercise the int32_data path too
    let bInit := ((((ProtoBuilder.empty.writeString 8 "b").writeInt64 2 onnxFloat16).writePackedInt64 1 #[2]).writePackedInt32 5 (bWords.map fun u => (u.toNat : Int)))
    let nd := pbNode "Conv" "conv0" #["x", "w", "b"] #["y"]
      #[pbAttrInts "pads" #[1, 1, 1, 1], pbAttrInts "kernel_shape" #[3, 3],
        pbAttrInts "strides" #[1, 1], pbAttrInts "dilations" #[1, 1]]
    let raw := pbWrapModel 17 (pbGraph "test_conv_spec"
      #[pbVITyped "x" #[1, 2, 4, 4] onnxFloat16]
      #[pbVITyped "y" #[1, 2, 4, 4] onnxFloat16] #[wInit, bInit] #[nd])
    let sX := mkSurfaceFromPattern dIn #[0x0000, 0x3c00, 0x4000, 0xbc00]
    let outs ← evalOnnxBytes raw { target := .h17 } #[sX]
    if outs.size != 1 then throw "expected 1 output for Conv spec"
    for hCh : ch in [:dOut.c] do
      for hR : r in [:dOut.h] do
        for hCol : col in [:dOut.w] do
          let xv := (elem dIn sX ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩).getD 0
          let gv := (elem dOut outs[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩).getD 0
          let bv := bWords.getD ch 0
          let want := q15ToFp16 (macAdd (macProd bv 0x3c00) (macProd xv 0x3c00))
          if gv != want then
            throw s!"Conv spec mismatch at ({ch},{r},{col}): got={repr gv} want={repr want}"
    -- Also test auto_pad="SAME_UPPER" without explicit pads
    let ndSame := pbNode "Conv" "conv_same" #["x", "w", "b"] #["y"] #[pbAttrString "auto_pad" "SAME_UPPER"]
    let rawSame := pbWrapModel 17 (pbGraph "test_conv_same"
      #[pbVITyped "x" #[1, 2, 4, 4] onnxFloat16]
      #[pbVITyped "y" #[1, 2, 4, 4] onnxFloat16] #[wInit, bInit] #[ndSame])
    let outsSame ← evalOnnxBytes rawSame { target := .h17 } #[sX]
    if outsSame != outs then throw "Conv auto_pad=SAME_UPPER differed from pads=[1,1,1,1]"
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "v3 e2e neg: Conv with dilations=[2,2] fails closed in evalOnnxBytes" (do
    let wInit := pbTensorFp16Raw "w" #[2, 2, 3, 3] (Array.replicate 36 0x3c00)
    let nd := pbNode "Conv" "conv0" #["x", "w"] #["y"] #[pbAttrInts "dilations" #[2, 2]]
    let g := pbGraph "test_conv_dil" #[pbVITyped "x" #[1, 2, 4, 4] onnxFloat16]
      #[pbVITyped "y" #[1, 2, 4, 4] onnxFloat16] #[wInit] #[nd]
    let sX := mkSurfaceFromPattern { c := 2, h := 4, w := 4 } #[0x3c00]
    evalOnnxBytes (pbWrapModel 17 g) { target := .h17 } #[sX]
  ) "dilations")

  tasks := tasks.push (fun () => checkOk "v3 e2e: Conv (dense 3x3 + bias, no-bias, SAME_UPPER, depthwise) compiles & matches evalOnnxBytes <-> runProgram (0 ULP) on h16 & h17" (do
    let dIn : TensorDims := { c := 4, h := 8, w := 8 }
    let dOut : TensorDims := { c := 4, h := 8, w := 8 }
    let wVals : Array UInt16 := #[0x3400, 0xb400, 0x3800, 0xb000, 0x3000, 0x0000, 0x3200, 0xb200]
    let wDense : Array UInt16 := Array.ofFn (n := 4 * 4 * 9) fun i => wVals.getD ((i.val * 7 + 3) % wVals.size) 0x0000
    let bWords : Array UInt16 := #[0x3800, 0xb400, 0x3400, 0x0000]
    let wInit := pbTensorFp16Raw "w" #[4, 4, 3, 3] wDense
    let bInit := pbTensorFp16Raw "b" #[4] bWords
    let rawBias := pbWrapModel 17 (pbGraph "test_conv_bias"
      #[pbVITyped "x" #[1, 4, 8, 8] onnxFloat16] #[pbVITyped "y" #[1, 4, 8, 8] onnxFloat16]
      #[wInit, bInit]
      #[pbNode "Conv" "conv_bias" #["x", "w", "b"] #["y"] #[pbAttrInts "pads" #[1, 1, 1, 1], pbAttrInts "kernel_shape" #[3, 3]]])
    let rawNoBias := pbWrapModel 17 (pbGraph "test_conv_nobias"
      #[pbVITyped "x" #[1, 4, 8, 8] onnxFloat16] #[pbVITyped "y" #[1, 4, 8, 8] onnxFloat16]
      #[wInit]
      #[pbNode "Conv" "conv_nobias" #["x", "w"] #["y"] #[pbAttrString "auto_pad" "SAME_UPPER"]])
    let wDw : Array UInt16 := Array.ofFn (n := 4 * 9) fun i => wVals.getD ((i.val * 5 + 1) % wVals.size) 0x0000
    let wDwInit := pbTensorFp16Raw "wdw" #[4, 1, 3, 3] wDw
    let rawDw := pbWrapModel 17 (pbGraph "test_conv_dw"
      #[pbVITyped "x" #[1, 4, 8, 8] onnxFloat16] #[pbVITyped "y" #[1, 4, 8, 8] onnxFloat16]
      #[wDwInit, bInit]
      #[pbNode "Conv" "conv_dw" #["x", "wdw", "b"] #["y"] #[pbAttrInts "pads" #[1, 1, 1, 1], pbAttrInt "group" 4]])
    let sX := mkSurfaceFromPattern dIn #[0x0000, 0x3c00, 0xbc00, 0x3800, 0xb800, 0x4000, 0xc000, 0x3400]
    for (label, raw) in #[("conv_bias", rawBias), ("conv_nobias", rawNoBias), ("conv_dw", rawDw)] do
      checkOnnx0Ulp label raw #[sX] dOut (expectNonNaN := some true)
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e: mini-DnCNN residual block (Conv -> Relu -> Conv -> Sub) compiles (h16/h17/strip/partition/tile) & matches evalOnnxBytes <-> runProgram (0 ULP)" (do
    let d : TensorDims := { c := 4, h := 8, w := 8 }
    let wVals : Array UInt16 := #[0x3000, 0xb000, 0x3400, 0xb400, 0x2c00, 0xac00, 0x0000]
    let w1 : Array UInt16 := Array.ofFn (n := 8 * 4 * 9) fun i => wVals.getD ((i.val * 3 + 1) % wVals.size) 0x0000
    let w2 : Array UInt16 := Array.ofFn (n := 4 * 8 * 9) fun i => wVals.getD ((i.val * 5 + 2) % wVals.size) 0x0000
    let b1 : Array UInt16 := #[0x3000, 0xb000, 0x3400, 0x0000, 0x2c00, 0xac00, 0x3000, 0xb400]
    let b2 : Array UInt16 := #[0x2c00, 0xac00, 0x3000, 0x0000]
    let pad1 := #[pbAttrInts "pads" #[1, 1, 1, 1], pbAttrInts "kernel_shape" #[3, 3]]
    let raw := pbWrapModel 17 (pbGraph "mini_dncnn"
      #[pbVITyped "x" #[1, 4, 8, 8] onnxFloat16] #[pbVITyped "y" #[1, 4, 8, 8] onnxFloat16]
      #[pbTensorFp16Raw "w1" #[8, 4, 3, 3] w1, pbTensorFp16Raw "b1" #[8] b1,
        pbTensorFp16Raw "w2" #[4, 8, 3, 3] w2, pbTensorFp16Raw "b2" #[4] b2]
      #[pbNode "Conv" "conv1" #["x", "w1", "b1"] #["h1"] pad1,
        pbNode "Relu" "relu1" #["h1"] #["r1"] #[],
        pbNode "Conv" "conv2" #["r1", "w2", "b2"] #["noise"] pad1,
        pbNode "Sub" "res_sub" #["x", "noise"] #["y"] #[]])
    let sX := mkSurfaceFromPattern d #[0x3800, 0xb800, 0x3c00, 0xbc00, 0x3400, 0x0000, 0x4000]
    checkOnnx0Ulp "mini_dncnn" raw #[sX] d (expectNonNaN := some true)
    let _ ← compileOnnxBytes raw { target := .h17, stripMode := .auto }
    let _ ← compileOnnxBytes raw { target := .h17, partitionMode := .auto }
    let _ ← compileOnnxBytes raw { target := .h17, spatialTileMode := .grid { gridH := 2, gridW := 2 } }
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e: pinned tests/models/dncnn20_fp16.onnx (20 Conv 3x3 + 19 Relu + Sub) compiles, verifies, and runs identically (0 ULP) on h16 & h17" (do
    let d : TensorDims := { c := 3, h := 32, w := 32 }
    let sX := mkSurfaceFromPattern d #[0x3800, 0xb800, 0x3c00, 0xbc00, 0x3400, 0x0000, 0x3600, 0xb400]
    checkOnnxCrossTarget "dncnn20" dncnnBytes #[sX] d (expectNonNaN := some true)
      (checkSummary := fun tgt s => do
        -- Conv+ReLU fusion collapses 20 Conv + 19 Relu + 1 Sub (40 tasks) into 20 Conv + 0 NeAct + 1 PE (21 tasks).
        if s.total != 21 || s.neConv != 20 || s.neAct != 0 || s.peOp != 1 then
          throw s!"dncnn20/{tgt.name}: expected 21 fused tasks (20 neConv, 0 neAct, 1 peOp), got {repr s}")
      (checkOutput := fun outSurf => do
        let mut changed : Nat := 0
        for hCh : ch in [:d.c] do
          for hR : r in [:d.h] do
            for hCol : col in [:d.w] do
              if elem d outSurf ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩ !=
                 elem d sX ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩ then
                changed := changed + 1
        if changed < 1000 then
          throw s!"dncnn20: expected residual branch to alter >=1000 elements, only {changed} changed")
    let _ ← compileOnnxBytes dncnnBytes { target := .h17, stripMode := .auto }
    let _ ← compileOnnxBytes dncnnBytes { target := .h17, partitionMode := .auto }
    let _ ← compileOnnxBytes dncnnBytes { target := .h17, spatialTileMode := .grid { gridH := 2, gridW := 2 } }
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "v3 e2e neg: empty protobuf fails closed" (do
    compileOnnxBytes ByteArray.empty { target := .h17 }
  ) "onnx buffer is empty")

  tasks := tasks.push (fun () => checkOk "v3 e2e neg: opset < 7 fails closed in both evalOnnxBytes and compileOnnxBytes" (do
    let dims : Array Int := #[1, 2, 2, 4]
    let nd := pbNode "Sub" "s0" #["a", "b"] #["y"] #[]
    let g := pbGraph "sub_opset6" #[pbVITyped "a" dims onnxFloat16, pbVITyped "b" dims onnxFloat16]
      #[pbVITyped "y" dims onnxFloat16] #[] #[nd]
    let raw := pbWrapModel 6 g
    match compileOnnxBytes raw { target := .h17 } with
    | .ok _ => throw "expected opset 6 compileOnnxBytes to fail"
    | .error e =>
      if (e.splitOn "minimum supported: 7").length <= 1 then
        throw s!"unexpected opset 6 compile error: {e}"
    let d : TensorDims := { c := 2, h := 2, w := 4 }
    let s := mkSurfaceFromPattern d #[0x3c00]
    match evalOnnxBytes raw { target := .h17 } #[s, s] with
    | .ok _ => throw "expected opset 6 evalOnnxBytes to fail"
    | .error e =>
      if (e.splitOn "minimum supported: 7").length <= 1 then
        throw s!"unexpected opset 6 eval error: {e}"
    -- Missing default-domain opset_import fails closed in both compileOnnxBytes and evalOnnxBytes
    let rawNoOpset := ((ProtoBuilder.empty.writeInt64 1 9).writeMessage 7 g).buf
    match compileOnnxBytes rawNoOpset { target := .h17 } with
    | .ok _ => throw "expected missing opset compileOnnxBytes to fail"
    | .error e =>
      if (e.splitOn "missing default-domain opset_import").length <= 1 then
        throw s!"unexpected missing-opset compile error: {e}"
    match evalOnnxBytes rawNoOpset { target := .h17 } #[s, s] with
    | .ok _ => throw "expected missing opset evalOnnxBytes to fail"
    | .error e =>
      if (e.splitOn "missing default-domain opset_import").length <= 1 then
        throw s!"unexpected missing-opset eval error: {e}"
    -- Duplicate default-domain opset_import fails closed
    let op1 := (ProtoBuilder.empty.writeString 1 "").writeInt64 2 17
    let op2 := (ProtoBuilder.empty.writeString 1 "ai.onnx").writeInt64 2 17
    let rawDupOpset := ((((ProtoBuilder.empty.writeInt64 1 9).writeMessage 7 g).writeMessage 8 op1).writeMessage 8 op2).buf
    match compileOnnxBytes rawDupOpset { target := .h17 } with
    | .ok _ => throw "expected duplicate default opset compileOnnxBytes to fail"
    | .error e =>
      if (e.splitOn "duplicate default-domain opset_import").length <= 1 then
        throw s!"unexpected dup-opset compile error: {e}"
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e neg: TensorProto segment/string_data/uint64_data, TypeProto non-tensor, and ModelProto functions fail closed" (do
    let dims : Array Int := #[1, 2, 2, 4]
    let viIn := pbVITyped "x" dims onnxFloat16
    let viOut := pbVITyped "y" dims onnxFloat16
    let nd := pbNode "Relu" "r0" #["x"] #["y"] #[]
    let wrapWithInit (initPb : ProtoBuilder) : ByteArray :=
      pbWrapModel 17 (pbGraph "bad_init" #[viIn] #[viOut] #[initPb] #[nd])
    let baseInit := ((ProtoBuilder.empty.writeInt64 1 1).writeInt64 2 onnxFloat16).writeString 8 "w"
    -- field 3: segment
    let segInit := baseInit.writeMessage 3 (ProtoBuilder.empty.writeInt64 1 0)
    match parseOnnx (wrapWithInit segInit) with
    | .ok _ => throw "expected TensorProto.segment to be rejected"
    | .error e => if (e.splitOn "TensorProto.segment").length <= 1 then throw s!"unexpected error: {e}"
    -- field 6: string_data
    let strInit := baseInit.writeString 6 "hello"
    match parseOnnx (wrapWithInit strInit) with
    | .ok _ => throw "expected TensorProto.string_data to be rejected"
    | .error e => if (e.splitOn "TensorProto.string_data").length <= 1 then throw s!"unexpected error: {e}"
    -- field 11: uint64_data
    let u64Init := baseInit.writeInt64 11 42
    match parseOnnx (wrapWithInit u64Init) with
    | .ok _ => throw "expected TensorProto.uint64_data to be rejected"
    | .error e => if (e.splitOn "TensorProto.uint64_data").length <= 1 then throw s!"unexpected error: {e}"
    -- TypeProto non-tensor oneofs (4=sequence_type, 5=map_type, 8=sparse_tensor_type, 9=optional_type)
    for (fld, expected) in #[(4, "TypeProto.sequence_type"), (5, "TypeProto.map_type"),
                             (8, "TypeProto.sparse_tensor_type"), (9, "TypeProto.optional_type")] do
      let badType := ProtoBuilder.empty.writeMessage fld ProtoBuilder.empty
      let badOut := (ProtoBuilder.empty.writeString 1 "y").writeMessage 2 badType
      let badModel := pbWrapModel 17 (pbGraph "bad_type" #[viIn] #[badOut] #[] #[nd])
      match parseOnnx badModel with
      | .ok _ => throw s!"expected {expected} to be rejected"
      | .error e => if (e.splitOn expected).length <= 1 then throw s!"unexpected error for {expected}: {e}"
    -- ModelProto field 20: functions
    let g := pbGraph "fn_model" #[viIn] #[viOut] #[] #[nd]
    let fnModel := ((((ProtoBuilder.empty.writeInt64 1 9).writeMessage 7 g).writeMessage 8
      (ProtoBuilder.empty.writeInt64 2 17)).writeMessage 20 (ProtoBuilder.empty.writeString 1 "f")).buf
    match parseOnnx fnModel with
    | .ok _ => throw "expected ModelProto.functions to be rejected"
    | .error e => if (e.splitOn "ModelProto.functions").length <= 1 then throw s!"unexpected error: {e}"
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e: GlobalAveragePool (standard, split boundaries C=384/385/768 & W=512/513, and Conv+ReLU6->GAP)" (do
    let mkGapOnnx (name : String) (c h w : Nat) : ByteArray :=
      pbWrapModel 17 (pbGraph name
        #[pbVITyped "x" #[1, c, h, w] onnxFloat16]
        #[pbVITyped "y" #[1, c, 1, 1] onnxFloat16] #[]
        #[pbNode "GlobalAveragePool" "gap0" #["x"] #["y"] #[]])
    let gapPat : Array UInt16 := #[0x3c00, 0xbc00, 0x4000, 0x3800, 0x4400, 0xb800, 0x4200, 0x0000]
    let checkGap (name : String) (c h w : Nat) (expectNonNaN : Bool) : Except String Unit := do
      let raw := mkGapOnnx name c h w
      let xSurf := mkSurfaceFromPattern { c := c, h := h, w := w } gapPat
      checkOnnx0Ulp name raw #[xSurf] { c := c, h := 1, w := 1 } (expectNonNaN := some expectNonNaN)
    checkGap "gap_4x4x8" 4 4 8 false
    checkGap "gap_16x7x7" 16 7 7 false
    checkGap "gap_400x4x4_split" 400 4 4 true
    -- Channel split boundaries around 384-channel multi-pass PE SRAM limit
    checkGap "gap_384x2x2_max_unsplit" 384 2 2 false
    checkGap "gap_385x2x2_split_384_plus_1" 385 2 2 true
    checkGap "gap_768x2x2_split_384_plus_384" 768 2 2 true
    -- W-triggered split boundary: H=1, W=512 (single-pass unsplit) vs H=1, W=513 (W-triggered split)
    let checkGapWideW (name : String) (w : Nat) (expectNonNaN : Bool) : Except String Unit := do
      let raw := mkGapOnnx name 400 1 w
      let xSurf := mkSurfaceFromPattern { c := 400, h := 1, w := w } #[0x3c00, 0x4000, 0x3800, 0x4200, 0x3400]
      let outD : TensorDims := { c := 400, h := 1, w := 1 }
      checkOnnxCrossTarget name raw #[xSurf] outD (expectNonNaN := some expectNonNaN)
        (checkOutput := fun outSurf => do
          let mut nonZero : Nat := 0
          for hCh : ch in [:outD.c] do
            if let some v := elem outD outSurf ⟨ch, hCh.2.1⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ then
              if (v &&& 0x7fff) != 0 then nonZero := nonZero + 1
          if nonZero == 0 then
            throw s!"{name}: expected non-zero GAP output")
    checkGapWideW "gap_400x1x512_unsplit" 512 false
    checkGapWideW "gap_400x1x513_w_split" 513 true
    -- Conv1x1 + ReLU6 -> GlobalAveragePool (MobileNetV2 tail pattern)
    let wWords : Array UInt16 := Array.ofFn (n := 8 * 4) fun i =>
      if i.val % 3 == 0 then 0x3800 else if i.val % 3 == 1 then 0xb400 else 0x3400
    let bWords : Array UInt16 := Array.replicate 8 0x3000
    let rawComb := pbWrapModel 17 (pbGraph "conv_relu6_gap"
      #[pbVITyped "x" #[1, 4, 7, 7] onnxFloat16] #[pbVITyped "y" #[1, 8, 1, 1] onnxFloat16]
      #[pbTensorFp16Raw "w" #[8, 4, 1, 1] wWords, pbTensorFp16Raw "b" #[8] bWords,
        pbTensorFp16Raw "c0" #[] #[0x0000], pbTensorFp16Raw "c6" #[] #[0x4600]]
      #[pbNode "Conv" "conv0" #["x", "w", "b"] #["h0"] #[pbAttrInts "kernel_shape" #[1, 1]],
        pbNode "Clip" "clip0" #["h0", "c0", "c6"] #["h1"] #[],
        pbNode "GlobalAveragePool" "gap0" #["h1"] #["y"] #[]])
    let xSurf := mkSurfaceFromPattern { c := 4, h := 7, w := 7 } #[0x3c00, 0xbc00, 0x4000, 0x3800, 0x4200]
    checkOnnx0Ulp "conv_relu6_gap" rawComb #[xSurf] { c := 8, h := 1, w := 1 }
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e: Flatten (GAP->Flatten axis default/0/1/-4/-3, Conv+ReLU6->GAP->Flatten, standalone Flatten->Gemm)" (do
    let checkGapFlat (name : String) (c h w : Nat) (attrs : Array ProtoBuilder) : Except String Unit := do
      let raw := pbWrapModel 17 (pbGraph name
        #[pbVITyped "x" #[1, c, h, w] onnxFloat16]
        #[pbVITyped "y" #[1, c] onnxFloat16] #[]
        #[pbNode "GlobalAveragePool" "gap0" #["x"] #["g0"] #[],
          pbNode "Flatten" "flat0" #["g0"] #["y"] attrs])
      let xSurf := mkSurfaceFromPattern { c := c, h := h, w := w }
        #[0x3c00, 0xbc00, 0x4000, 0x3800, 0x4400, 0xb800, 0x4200, 0x0000]
      checkOnnx0Ulp name raw #[xSurf] { c := c, h := 1, w := 1 } (expectNonNaN := some false)
    checkGapFlat "gap_flat_default" 16 7 7 #[]
    checkGapFlat "gap_flat_axis0" 8 4 4 #[pbAttrInt "axis" 0]
    checkGapFlat "gap_flat_axis1" 8 4 4 #[pbAttrInt "axis" 1]
    checkGapFlat "gap_flat_axis_neg4" 8 4 4 #[pbAttrInt "axis" (-4)]
    checkGapFlat "gap_flat_axis_neg3" 8 4 4 #[pbAttrInt "axis" (-3)]
    -- Standalone Flatten -> Gemm directly on 4D graph input [1, 8, 1, 1]
    let fwWords : Array UInt16 := Array.ofFn (n := 6 * 8) fun i =>
      if i.val % 3 == 0 then 0x3800 else if i.val % 3 == 1 then 0xb400 else 0x3400
    let fbWords : Array UInt16 := Array.replicate 6 0x3000
    let rawFlatGemm := pbWrapModel 17 (pbGraph "standalone_flat_gemm"
      #[pbVITyped "x" #[1, 8, 1, 1] onnxFloat16]
      #[pbVITyped "y" #[1, 6] onnxFloat16]
      #[pbTensorFp16Raw "w" #[6, 8] fwWords, pbTensorFp16Raw "b" #[6] fbWords]
      #[pbNode "Flatten" "flat0" #["x"] #["f0"] #[pbAttrInt "axis" 1],
        pbNode "Gemm" "gemm0" #["f0", "w", "b"] #["y"] #[pbAttrFloat "alpha" 1.0, pbAttrFloat "beta" 1.0, pbAttrInt "transB" 1]])
    let xFlatSurf := mkSurfaceFromPattern { c := 8, h := 1, w := 1 } #[0x3c00, 0xbc00, 0x4000, 0x3800, 0x4200, 0xb800]
    checkOnnx0Ulp "standalone_flat_gemm" rawFlatGemm #[xFlatSurf] { c := 6, h := 1, w := 1 }
      (expectNonNaN := some true)
    -- Conv1x1+ReLU6 -> GlobalAveragePool -> Flatten (MobileNetV2 classifier head input)
    let wWords : Array UInt16 := Array.ofFn (n := 16 * 4) fun i =>
      if i.val % 3 == 0 then 0x3800 else if i.val % 3 == 1 then 0xb400 else 0x3400
    let bWords : Array UInt16 := Array.replicate 16 0x3000
    let rawHead := pbWrapModel 17 (pbGraph "conv_relu6_gap_flat"
      #[pbVITyped "x" #[1, 4, 7, 7] onnxFloat16] #[pbVITyped "y" #[1, 16] onnxFloat16]
      #[pbTensorFp16Raw "w" #[16, 4, 1, 1] wWords, pbTensorFp16Raw "b" #[16] bWords,
        pbTensorFp16Raw "c0" #[] #[0x0000], pbTensorFp16Raw "c6" #[] #[0x4600]]
      #[pbNode "Conv" "conv0" #["x", "w", "b"] #["h0"] #[pbAttrInts "kernel_shape" #[1, 1]],
        pbNode "Clip" "clip0" #["h0", "c0", "c6"] #["h1"] #[],
        pbNode "GlobalAveragePool" "gap0" #["h1"] #["h2"] #[],
        pbNode "Flatten" "flat0" #["h2"] #["y"] #[pbAttrInt "axis" 1]])
    let xSurf := mkSurfaceFromPattern { c := 4, h := 7, w := 7 } #[0x3c00, 0xbc00, 0x4000, 0x3800, 0x4200]
    checkOnnx0Ulp "conv_relu6_gap_flat" rawHead #[xSurf] { c := 16, h := 1, w := 1 }
    -- Negative: invalid axis=2 rejected
    let gBad := pbGraph "gap_flat_bad_axis"
      #[pbVITyped "x" #[1, 4, 4, 4] onnxFloat16] #[pbVITyped "y" #[4, 1] onnxFloat16] #[]
      #[pbNode "GlobalAveragePool" "gap0" #["x"] #["g0"] #[],
        pbNode "Flatten" "flat0" #["g0"] #["y"] #[pbAttrInt "axis" 2]]
    match compileOnnxBytes (pbWrapModel 17 gBad) {} with
    | .ok _ => throw "expected Flatten(axis=2) on [1,4,1,1] to be rejected"
    | .error _ => pure ()
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e: Gemm (bias, nobias, omitted empty-string bias, MobileNetV2 head, and negative attr checks)" (do
    let checkGemm (label : String) (cin cout : Nat) (biasMode : Nat) : Except String Unit := do
      let wWords : Array UInt16 := Array.ofFn (n := cout * cin) fun i =>
        if i.val % 4 == 0 then 0x3800 else if i.val % 4 == 1 then 0xb400 else if i.val % 4 == 2 then 0x3400 else 0x3000
      let bWords : Array UInt16 := Array.ofFn (n := cout) fun i =>
        if i.val % 2 == 0 then 0x3400 else 0xb000
      let (inits, ins) :=
        match biasMode with
        | 0 => (#[pbTensorFp16Raw "w" #[cout, cin] wWords], #["x", "w"])
        | 1 => (#[pbTensorFp16Raw "w" #[cout, cin] wWords, pbTensorFp16Raw "b" #[cout] bWords], #["x", "w", "b"])
        | _ => (#[pbTensorFp16Raw "w" #[cout, cin] wWords], #["x", "w", ""])
      let attrs := #[pbAttrFloat "alpha" 1.0, pbAttrFloat "beta" 1.0, pbAttrInt "transB" 1]
      let raw := pbWrapModel 17 (pbGraph label
        #[pbVITyped "x" #[1, cin] onnxFloat16] #[pbVITyped "y" #[1, cout] onnxFloat16]
        inits #[pbNode "Gemm" "gemm0" ins #["y"] attrs])
      let xSurf := mkSurfaceFromPattern { c := cin, h := 1, w := 1 } #[0x3c00, 0xbc00, 0x4000, 0x3800, 0x4200, 0xb800]
      checkOnnx0Ulp label raw #[xSurf] { c := cout, h := 1, w := 1 }
    checkGemm "gemm_bias" 16 8 1
    checkGemm "gemm_nobias" 16 8 0
    checkGemm "gemm_empty_bias_input" 16 8 2
    -- Full MobileNetV2 classifier head: Conv1x1+ReLU6 -> GAP -> Flatten -> Gemm
    let cwWords : Array UInt16 := Array.ofFn (n := 16 * 4) fun i =>
      if i.val % 3 == 0 then 0x3800 else if i.val % 3 == 1 then 0xb400 else 0x3400
    let cbWords : Array UInt16 := Array.replicate 16 0x3000
    let gwWords : Array UInt16 := Array.ofFn (n := 10 * 16) fun i =>
      if i.val % 3 == 0 then 0x3400 else if i.val % 3 == 1 then 0xb000 else 0x3000
    let gbWords : Array UInt16 := Array.replicate 10 0x2c00
    let rawHead := pbWrapModel 17 (pbGraph "mbv2_head"
      #[pbVITyped "x" #[1, 4, 7, 7] onnxFloat16] #[pbVITyped "y" #[1, 10] onnxFloat16]
      #[pbTensorFp16Raw "cw" #[16, 4, 1, 1] cwWords, pbTensorFp16Raw "cb" #[16] cbWords,
        pbTensorFp16Raw "c0" #[] #[0x0000], pbTensorFp16Raw "c6" #[] #[0x4600],
        pbTensorFp16Raw "gw" #[10, 16] gwWords, pbTensorFp16Raw "gb" #[10] gbWords]
      #[pbNode "Conv" "conv0" #["x", "cw", "cb"] #["h0"] #[pbAttrInts "kernel_shape" #[1, 1]],
        pbNode "Clip" "clip0" #["h0", "c0", "c6"] #["h1"] #[],
        pbNode "GlobalAveragePool" "gap0" #["h1"] #["h2"] #[],
        pbNode "Flatten" "flat0" #["h2"] #["h3"] #[pbAttrInt "axis" 1],
        pbNode "Gemm" "gemm0" #["h3", "gw", "gb"] #["y"] #[pbAttrFloat "alpha" 1.0, pbAttrFloat "beta" 1.0, pbAttrInt "transB" 1]])
    let xSurf := mkSurfaceFromPattern { c := 4, h := 7, w := 7 } #[0x3c00, 0xbc00, 0x4000, 0x3800, 0x4200]
    checkOnnx0Ulp "mbv2_head" rawHead #[xSurf] { c := 10, h := 1, w := 1 }
    -- Negative checks: transB=0, alpha=2.0, transA=1, beta=2.0, alpha=NaN rejected
    let wBad : Array UInt16 := Array.replicate (8 * 4) 0x3800
    for (badName, badAttrs) in #[
      ("transB0", #[pbAttrInt "transB" 0]),
      ("alpha2", #[pbAttrFloat "alpha" 2.0, pbAttrInt "transB" 1]),
      ("transA1", #[pbAttrInt "transA" 1, pbAttrInt "transB" 1]),
      ("beta2", #[pbAttrFloat "beta" 2.0, pbAttrInt "transB" 1]),
      ("alphaNaN", #[pbAttrFloat "alpha" (0.0 / 0.0), pbAttrInt "transB" 1])
    ] do
      let gBad := pbGraph badName
        #[pbVITyped "x" #[1, 4] onnxFloat16] #[pbVITyped "y" #[1, 8] onnxFloat16]
        #[pbTensorFp16Raw "w" #[8, 4] wBad]
        #[pbNode "Gemm" "gemm0" #["x", "w"] #["y"] badAttrs]
      match compileOnnxBytes (pbWrapModel 17 gBad) {} with
      | .ok _ => throw s!"expected Gemm ({badName}) to be rejected"
      | .error _ => pure ()
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e: pinned tests/models/mobilenetv2_compact_fp16.onnx compiles, verifies, and runs identically (0 ULP) on h16 & h17" (do
    let inD : TensorDims := { c := 3, h := 28, w := 28 }
    let outD : TensorDims := { c := 16, h := 1, w := 1 }
    let xSurf := mkSurfaceFromPattern inD #[0x3800, 0xb800, 0x3c00, 0xbc00, 0x3400, 0xb400, 0x0000]
    checkOnnxCrossTarget "mobilenetv2_compact" mbv2Bytes #[xSurf] outD (expectNonNaN := some true)
      (checkSummary := fun tgt s => do
        if s.total == 0 then
          throw s!"mobilenetv2_compact/{tgt.name}: expected non-empty task stream, got {repr s}")
      (checkOutput := fun outSurf => do
        let mut nonZero : Nat := 0
        for hCh : ch in [:outD.c] do
          if let some v := elem outD outSurf ⟨ch, hCh.2.1⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ then
            if (v &&& 0x7fff) != 0 then nonZero := nonZero + 1
        if nonZero == 0 then
          throw "mobilenetv2_compact: expected non-zero logits")
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e m5c1: 3x3 s=2 SOK-split dense convs (256->512 dense & adversarial sparse 0-ULP, ResNet-18/50 full shapes)" (do
    let mkConvOnnx (name : String) (cin cout h w kh kw sh sw : Nat) (pads : Array Int)
        (wWords : Array UInt16) (bWords : Array UInt16) : ByteArray :=
      let pt := pads[0]!.toNat; let pl := pads[1]!.toNat; let pb := pads[2]!.toNat; let pr := pads[3]!.toNat
      let ho := (h + pt + pb - kh) / sh + 1
      let wo := (w + pl + pr - kw) / sw + 1
      let attrs := #[
        pbAttrInts "kernel_shape" #[kh, kw],
        pbAttrInts "strides" #[sh, sw],
        pbAttrInts "pads" pads
      ]
      pbWrapModel 17 (pbGraph name
        #[pbVITyped "x" #[1, cin, h, w] onnxFloat16]
        #[pbVITyped "y" #[1, cout, ho, wo] onnxFloat16]
        #[pbTensorFp16Raw "w" #[cout, cin, kh, kw] wWords,
          pbTensorFp16Raw "b" #[cout] bWords]
        #[pbNode "Conv" "conv0" #["x", "w", "b"] #["y"] attrs])

    let b512 : Array UInt16 := Array.ofFn (n := 512) fun i => if i.val % 2 == 0 then 0x2c00 else 0xac00
    let b256 : Array UInt16 := Array.ofFn (n := 256) fun i => if i.val % 2 == 0 then 0x2c00 else 0xac00
    -- Non-sparse (100% nonzero) weights for 256->512 3x3
    let w512Dense : Array UInt16 := Array.ofFn (n := 512 * 256 * 9) fun i =>
      if i.val % 5 == 0 then 0x2800
      else if i.val % 5 == 1 then 0xa800
      else if i.val % 5 == 2 then 0x2400
      else if i.val % 5 == 3 then 0xa400
      else 0x2000
    -- Adversarial alternating zero/nonzero (50% sparse, worst-case per-vector mask overhead per nonzero)
    let w512Alt50 : Array UInt16 := Array.ofFn (n := 512 * 256 * 9) fun i =>
      if i.val % 2 == 0 then (if i.val % 4 == 0 then 0x2800 else 0xa800) else 0x0000
    -- Adversarial 7/8 alternating nonzero (forces 3 slices despite sparse zeros)
    let w512Alt78 : Array UInt16 := Array.ofFn (n := 512 * 256 * 9) fun i =>
      if i.val % 8 == 7 then 0x0000 else if i.val % 3 == 0 then 0x2400 else 0xa400

    let xCompact := mkSurfaceFromPattern { c := 256, h := 2, w := 4 }
      #[0x3800, 0xb800, 0x3400, 0xb400, 0x3000, 0xb000, 0x0000]

    -- 1. 0-ULP reference parity (evalOnnxBytes == runProgram) on compact 2x4->1x2 (exact 256->512 SOK slices) for all 3 weight patterns
    checkOnnx0Ulp "conv3x3_s2_256x512_dense_2x4"
      (mkConvOnnx "c33s2_dense_2x4" 256 512 2 4 3 3 2 2 #[1, 1, 1, 1] w512Dense b512)
      #[xCompact] { c := 512, h := 1, w := 2 }
      (checkSummary := fun s => do
        if s.neConv != 3 then throw s!"conv3x3_s2_256x512_dense_2x4: expected 3 neConv slices, got {repr s}")
    checkOnnx0Ulp "conv3x3_s2_256x512_alt50_2x4"
      (mkConvOnnx "c33s2_alt50_2x4" 256 512 2 4 3 3 2 2 #[1, 1, 1, 1] w512Alt50 b512)
      #[xCompact] { c := 512, h := 1, w := 2 }
      (checkSummary := fun s => do
        if s.neConv != 2 then throw s!"conv3x3_s2_256x512_alt50_2x4: expected 2 neConv slices, got {repr s}")
    checkOnnx0Ulp "conv3x3_s2_256x512_alt78_2x4"
      (mkConvOnnx "c33s2_alt78_2x4" 256 512 2 4 3 3 2 2 #[1, 1, 1, 1] w512Alt78 b512)
      #[xCompact] { c := 512, h := 1, w := 2 }
      (checkSummary := fun s => do
        if s.neConv != 3 then throw s!"conv3x3_s2_256x512_alt78_2x4: expected 3 neConv slices, got {repr s}")

    -- 2. Exact ResNet-18 layer4.0.conv1 (256->512, 14x14->7x7, dense & alt50) and
    --    ResNet-50 layer3.0.conv2 (256->256, 28x28->14x14) & layer4.0.conv2 (512->512, 14x14->7x7) compile + verify on H16 & H17
    let rawRn18Dense := mkConvOnnx "rn18_l4_conv1_dense" 256 512 14 14 3 3 2 2 #[1, 1, 1, 1] w512Dense b512
    let rawRn18Alt50 := mkConvOnnx "rn18_l4_conv1_alt50" 256 512 14 14 3 3 2 2 #[1, 1, 1, 1] w512Alt50 b512
    let w256x256 : Array UInt16 := Array.ofFn (n := 256 * 256 * 9) fun i => if i.val % 2 == 0 then 0x2800 else 0xa800
    let rawRn50L3 := mkConvOnnx "rn50_l3_conv2" 256 256 28 28 3 3 2 2 #[1, 1, 1, 1] w256x256 b256
    let w512x512 : Array UInt16 := Array.ofFn (n := 512 * 512 * 9) fun i => if i.val % 2 == 0 then 0x2400 else 0xa400
    let rawRn50L4 := mkConvOnnx "rn50_l4_conv2" 512 512 14 14 3 3 2 2 #[1, 1, 1, 1] w512x512 b512
    for tgt in #[Target.h16, Target.h17] do
      for (lbl, raw, expConv) in #[
        ("rn18_l4_conv1_dense", rawRn18Dense, 3),
        ("rn18_l4_conv1_alt50", rawRn18Alt50, 2),
        ("rn50_l3_conv2", rawRn50L3, 2),
        ("rn50_l4_conv2", rawRn50L4, 6)
      ] do
        let ch ← compileOnnxBytes raw { target := tgt }
        let some vh := ch.stageHwx[0]? | throw s!"{lbl}/{tgt.name}: missing stageHwx[0]"
        let s ← verifyHwxTasksSummary vh.hwx vh.info (requireKnownTask := true)
        if s.neConv != expConv then
          throw s!"{lbl}/{tgt.name}: expected {expConv} neConv slices, got {repr s}"
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e m5c1: 1x1 s=2 dense convs (64->128 single, 256->512 SOK-split, and ResNet-18 layer4.0 residual 3x3s2+1x1s2->Add) 0-ULP on H16 & H17" (do
    let mkConv1x1S2 (name : String) (cin cout h w : Nat) (wWords : Array UInt16) (bWords : Array UInt16) : ByteArray :=
      let ho := (h - 1) / 2 + 1
      let wo := (w - 1) / 2 + 1
      let attrs := #[pbAttrInts "kernel_shape" #[1, 1], pbAttrInts "strides" #[2, 2], pbAttrInts "pads" #[0, 0, 0, 0]]
      pbWrapModel 17 (pbGraph name
        #[pbVITyped "x" #[1, cin, h, w] onnxFloat16]
        #[pbVITyped "y" #[1, cout, ho, wo] onnxFloat16]
        #[pbTensorFp16Raw "w" #[cout, cin, 1, 1] wWords, pbTensorFp16Raw "b" #[cout] bWords]
        #[pbNode "Conv" "conv0" #["x", "w", "b"] #["y"] attrs])

    -- 1. Single 1x1 s=2 64->128 (8x8->4x4 0-ULP + exact 56x56->28x28 compile & verify)
    let w64x128 : Array UInt16 := Array.ofFn (n := 128 * 64) fun i =>
      if i.val % 3 == 0 then 0x2c00 else if i.val % 3 == 1 then 0xac00 else 0x2800
    let b128 : Array UInt16 := Array.ofFn (n := 128) fun i => if i.val % 2 == 0 then 0x2800 else 0xa800
    let x64 := mkSurfaceFromPattern { c := 64, h := 8, w := 8 } #[0x3800, 0xb800, 0x3c00, 0xbc00, 0x3400]
    checkOnnx0Ulp "conv1x1_s2_64x128_8x8"
      (mkConv1x1S2 "c11s2_64x128_8x8" 64 128 8 8 w64x128 b128)
      #[x64] { c := 128, h := 4, w := 4 }
      (checkSummary := fun s => do
        if s.neConv != 1 || s.total != 1 then throw s!"conv1x1_s2_64x128_8x8: expected 1 neConv, got {repr s}")
    let raw64x128Full := mkConv1x1S2 "c11s2_64x128_56x56" 64 128 56 56 w64x128 b128
    for tgt in #[Target.h16, Target.h17] do
      let ch ← compileOnnxBytes raw64x128Full { target := tgt }
      let some vh := ch.stageHwx[0]? | throw s!"c11s2_64x128_56x56/{tgt.name}: missing stageHwx[0]"
      let s ← verifyHwxTasksSummary vh.hwx vh.info (requireKnownTask := true)
      if s.neConv != 1 || s.total != 1 then
        throw s!"c11s2_64x128_56x56/{tgt.name}: expected 1 neConv, got {repr s}"

    -- 2. SOK-split 1x1 s=2 256->512 (2x4->1x2 0-ULP + exact ResNet-18 layer4.0.downsample.0 14x14->7x7 cross-target)
    let w256x512_1x1 : Array UInt16 := Array.ofFn (n := 512 * 256) fun i =>
      if i.val % 4 == 0 then 0x2800 else if i.val % 4 == 1 then 0xa800 else if i.val % 4 == 2 then 0x2400 else 0xa400
    let b512 : Array UInt16 := Array.ofFn (n := 512) fun i => if i.val % 2 == 0 then 0x2800 else 0xa800
    let x256Small := mkSurfaceFromPattern { c := 256, h := 2, w := 4 } #[0x3800, 0xb800, 0x3400, 0xb400, 0x3000]
    checkOnnx0Ulp "conv1x1_s2_256x512_2x4"
      (mkConv1x1S2 "c11s2_256x512_2x4" 256 512 2 4 w256x512_1x1 b512)
      #[x256Small] { c := 512, h := 1, w := 2 }
      (checkSummary := fun s => do
        if s.neConv != 2 then throw s!"conv1x1_s2_256x512_2x4: expected 2 neConv slices, got {repr s}")
    let x256Full := mkSurfaceFromPattern { c := 256, h := 14, w := 14 } #[0x3800, 0xb800, 0x3400, 0xb400, 0x3000]
    let outFull : TensorDims := { c := 512, h := 7, w := 7 }
    checkOnnxCrossTarget "rn18_l4_downsample_14x14"
      (mkConv1x1S2 "rn18_l4_ds" 256 512 14 14 w256x512_1x1 b512)
      #[x256Full] outFull
      (checkSummary := fun tgt s => do
        if s.neConv != 2 then throw s!"rn18_l4_ds/{tgt.name}: expected 2 neConv slices, got {repr s}")
      (checkOutput := fun outSurf => do
        let mut nz : Nat := 0
        for hCh : ch in [:outFull.c] do
          for hR : r in [:outFull.h] do
            for hCol : col in [:outFull.w] do
              if let some v := elem outFull outSurf ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩ then
                if (v &&& 0x7fff) != 0 then nz := nz + 1
        if nz == 0 then throw "rn18_l4_ds: expected non-zero output")

    -- 3. ResNet-18 layer4.0 downsample residual pattern: (Conv 3x3 s=2 256->512) + (Conv 1x1 s=2 256->512) -> Add (Pattern 1A zero-copy SOK, 0-ULP)
    let w256x512_3x3 : Array UInt16 := Array.ofFn (n := 512 * 256 * 9) fun i =>
      if i.val % 3 == 0 then 0x2400 else if i.val % 3 == 1 then 0xa400 else 0x2000
    let rawRes := pbWrapModel 17 (pbGraph "rn18_l4_residual"
      #[pbVITyped "x" #[1, 256, 2, 4] onnxFloat16]
      #[pbVITyped "y" #[1, 512, 1, 2] onnxFloat16]
      #[pbTensorFp16Raw "w3" #[512, 256, 3, 3] w256x512_3x3, pbTensorFp16Raw "b3" #[512] b512,
        pbTensorFp16Raw "w1" #[512, 256, 1, 1] w256x512_1x1, pbTensorFp16Raw "b1" #[512] b512]
      #[pbNode "Conv" "conv3" #["x", "w3", "b3"] #["h3"]
          #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[2, 2], pbAttrInts "pads" #[1, 1, 1, 1]],
        pbNode "Conv" "conv1" #["x", "w1", "b1"] #["h1"]
          #[pbAttrInts "kernel_shape" #[1, 1], pbAttrInts "strides" #[2, 2], pbAttrInts "pads" #[0, 0, 0, 0]],
        pbNode "Add" "add0" #["h3", "h1"] #["y"] #[]])
    checkOnnx0Ulp "rn18_l4_residual_3x3s2_plus_1x1s2_2x4" rawRes #[x256Small] { c := 512, h := 1, w := 2 }
      (checkSummary := fun s => do
        if s.neConv != 5 || s.peOp != 1 || s.neView != 0 then
          throw s!"rn18_l4_residual: expected 5 neConv (3+2 SOK) + 1 peOp + 0 neView, got {repr s}")
  ))

  -- Milestone 5 C3+C4: ONNX MaxPool & AveragePool E2E positive, negative, and ResNet stem+block tests
  let mkPoolOnnx (opType name : String) (inDims outDims : Array Int) (attrs : Array ProtoBuilder)
      (outs : Array String := #["y"]) : ByteArray :=
    let outVIs := outs.map fun o => pbVITyped o outDims onnxFloat16
    pbWrapModel 17 (pbGraph name
      #[pbVITyped "x" inDims onnxFloat16]
      outVIs
      #[]
      #[pbNode opType "pool0" #["x"] outs attrs])

  tasks := tasks.push (fun () => checkOk "v3 e2e m5c3: MaxPool positive (pePool 3x3s2p1 all-neg, -0.0 & NaN, asymmetric pads, SAME_UPPER/SAME_LOWER, nePool 6x6s2p1 all-neg, peReduceGlobal 7x7) 0-ULP on h16 & h17" (do
    -- 1a. MaxPool 3x3 s=2 p=1 [1,16,14,14]->[1,16,7,7] with strictly all-negative inputs (verifies border exclusion, NOT 0.0!)
    let rawMp33 := mkPoolOnnx "MaxPool" "mp33_s2_p1" #[1, 16, 14, 14] #[1, 16, 7, 7]
      #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[2, 2], pbAttrInts "pads" #[1, 1, 1, 1]]
    let xAllNeg := mkSurfaceFromPattern { c := 16, h := 14, w := 14 }
      #[0xc000, 0xbc00, 0xc200, 0xb800, 0xc400, 0xc600, 0xb400] -- all strictly negative (-2, -1, -3, -0.5, -4, -6, -0.25)
    checkOnnx0Ulp "maxpool_3x3_s2_p1_allneg" rawMp33 #[xAllNeg] { c := 16, h := 7, w := 7 }
      (expectNonNaN := some false)
      (checkSummary := fun s => do
        if s.pePool != 1 || s.total != 1 then throw s!"maxpool_3x3_s2_p1_allneg: expected 1 pePool, got {repr s}")
    -- Explicitly assert border output cells (0,0) and (6,6) are strictly negative (not 0.0 from padding!)
    let wantAllNeg ← evalOnnxBytes rawMp33 { target := .h17 } #[xAllNeg]
    let corners : Array (Fin 7 × Fin 7) := #[
      (⟨0, by decide⟩, ⟨0, by decide⟩),
      (⟨0, by decide⟩, ⟨6, by decide⟩),
      (⟨6, by decide⟩, ⟨0, by decide⟩),
      (⟨6, by decide⟩, ⟨6, by decide⟩)
    ]
    for (r, col) in corners do
      let v := (elem { c := 16, h := 7, w := 7 } wantAllNeg[0]! ⟨0, by decide⟩ r col).getD 0
      if (v &&& 0x8000) == 0 || (v &&& 0x7fff) == 0 then
        throw s!"maxpool_3x3_s2_p1_allneg: expected strictly negative border output at ({r.val},{col.val}), got {repr v}"

    -- 1b. MaxPool 3x3 s=2 p=1 [1,16,14,14]->[1,16,7,7] with all-negative + -0.0 values (canonicalizes -0.0 -> +0.0)
    let xNegAndNegZero := mkSurfaceFromPattern { c := 16, h := 14, w := 14 }
      #[0x8000, 0xc000, 0xbc00, 0xc200, 0xb800, 0x8000, 0xc400]
    checkOnnx0Ulp "maxpool_3x3_s2_p1_negzero" rawMp33 #[xNegAndNegZero] { c := 16, h := 7, w := 7 }
      (expectNonNaN := some false)
      (checkSummary := fun s => do
        if s.pePool != 1 || s.total != 1 then throw s!"maxpool_3x3_s2_p1_negzero: expected 1 pePool, got {repr s}")
    let wantNegZero ← evalOnnxBytes rawMp33 { target := .h17 } #[xNegAndNegZero]
    let corner00 := (elem { c := 16, h := 7, w := 7 } wantNegZero[0]! ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩).getD 0xffff
    if corner00 != 0x0000 then
      throw s!"maxpool_3x3_s2_p1_negzero: expected -0.0 -> +0.0 (0x0000) at (0,0,0), got {repr corner00}"

    -- 2a. Asymmetric pads = [1, 0, 0, 1] (pt=1, pl=0, pb=0, pr=1 -> PoolPad.custom 1 0 0 1) on [1, 8, 5, 6] -> [1, 8, 4, 5]
    let rawMpAsym := mkPoolOnnx "MaxPool" "mp33_asym_pads" #[1, 8, 5, 6] #[1, 8, 4, 5]
      #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[1, 1], pbAttrInts "pads" #[1, 0, 0, 1]]
    let xAsym := mkSurfaceFromPattern { c := 8, h := 5, w := 6 }
      #[0xc200, 0x3c00, 0xbc00, 0x4000, 0x8000, 0x3800, 0xc000, 0x4200, 0xb800]
    checkOnnx0Ulp "maxpool_3x3_asym_pads_1_0_0_1" rawMpAsym #[xAsym] { c := 8, h := 4, w := 5 }
      (expectNonNaN := some false)
      (checkSummary := fun s => do
        if s.pePool != 1 || s.total != 1 then throw s!"maxpool_3x3_asym_pads: expected 1 pePool, got {repr s}")

    -- 2b. auto_pad = "SAME_UPPER" & "SAME_LOWER" on [1, 8, 6, 7] with 3x3 s=2 -> [1, 8, 3, 4]
    let xSame := mkSurfaceFromPattern { c := 8, h := 6, w := 7 }
      #[0xc400, 0xbc00, 0x3800, 0xc000, 0x4000, 0x8000, 0x3c00, 0xc200, 0x4200, 0xb400, 0x3400]
    let rawMpSameUpper := mkPoolOnnx "MaxPool" "mp33_same_upper" #[1, 8, 6, 7] #[1, 8, 3, 4]
      #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[2, 2], pbAttrString "auto_pad" "SAME_UPPER"]
    let rawMpSameLower := mkPoolOnnx "MaxPool" "mp33_same_lower" #[1, 8, 6, 7] #[1, 8, 3, 4]
      #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[2, 2], pbAttrString "auto_pad" "SAME_LOWER"]
    checkOnnx0Ulp "maxpool_3x3_s2_same_upper" rawMpSameUpper #[xSame] { c := 8, h := 3, w := 4 }
      (expectNonNaN := some false)
      (checkSummary := fun s => do
        if s.pePool != 1 || s.total != 1 then throw s!"maxpool_3x3_s2_same_upper: expected 1 pePool, got {repr s}")
    checkOnnx0Ulp "maxpool_3x3_s2_same_lower" rawMpSameLower #[xSame] { c := 8, h := 3, w := 4 }
      (expectNonNaN := some false)
      (checkSummary := fun s => do
        if s.pePool != 1 || s.total != 1 then throw s!"maxpool_3x3_s2_same_lower: expected 1 pePool, got {repr s}")

    -- 3. NE-backed MaxPool 6x6 s=2 p=1 [1, 8, 12, 12] -> [1, 8, 5, 5] with all-negative inputs (requires_non_nan_inputs = true)
    let rawMp66 := mkPoolOnnx "MaxPool" "mp66_s2_p1" #[1, 8, 12, 12] #[1, 8, 5, 5]
      #[pbAttrInts "kernel_shape" #[6, 6], pbAttrInts "strides" #[2, 2], pbAttrInts "pads" #[1, 1, 1, 1]]
    let xNeNeg := mkSurfaceFromPattern { c := 8, h := 12, w := 12 }
      #[0xc000, 0xbc00, 0xc200, 0xb800, 0xc400, 0xb400, 0xc600]
    checkOnnx0Ulp "maxpool_6x6_s2_p1_ne_allneg" rawMp66 #[xNeNeg] { c := 8, h := 5, w := 5 }
      (expectNonNaN := some true)
      (checkSummary := fun s => do
        if s.nePool != 1 || s.total != 1 then throw s!"maxpool_6x6_s2_p1_ne_allneg: expected 1 nePool, got {repr s}")

    -- 4. Global-sized MaxPool 7x7 valid [1, 8, 7, 7] -> [1, 8, 1, 1] (.peReduceGlobal path, requires_non_nan_inputs = false)
    let rawMp77Global := mkPoolOnnx "MaxPool" "mp77_global" #[1, 8, 7, 7] #[1, 8, 1, 1]
      #[pbAttrInts "kernel_shape" #[7, 7], pbAttrInts "strides" #[1, 1], pbAttrInts "pads" #[0, 0, 0, 0]]
    let x77 := mkSurfaceFromPattern { c := 8, h := 7, w := 7 }
      #[0xc000, 0xbc00, 0x8000, 0x3800, 0xc200, 0x3c00, 0xb800]
    checkOnnx0Ulp "maxpool_7x7_global_pereduce" rawMp77Global #[x77] { c := 8, h := 1, w := 1 }
      (expectNonNaN := some false)
      (checkSummary := fun s => do
        if s.peReduce != 1 || s.total != 1 then throw s!"maxpool_7x7_global_pereduce: expected 1 peReduce, got {repr s}")

    -- 5. Pure-PE MaxPool 3x3 s=2 p=1 with NaN input (0x7e00), empirically verifying NaN-preserving pure-PE path
    let xNan := mkSurfaceFromPattern { c := 16, h := 14, w := 14 }
      #[0x7e00, 0xc000, 0x3c00, 0xbc00, 0x4000, 0x8000, 0x3800]
    checkOnnx0Ulp "maxpool_3x3_s2_p1_nan" rawMp33 #[xNan] { c := 16, h := 7, w := 7 }
      (expectNonNaN := some false)
      (checkSummary := fun s => do
        if s.pePool != 1 || s.total != 1 then throw s!"maxpool_3x3_s2_p1_nan: expected 1 pePool, got {repr s}")
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e m5c3: AveragePool positive (pePool 3x3s2p1 count_include_pad=0 & 1, nePool 6x6s2p1 count_include_pad=1, peReduceGlobal 7x7) 0-ULP on h16 & h17" (do
    let xAvg := mkSurfaceFromPattern { c := 16, h := 14, w := 14 }
      #[0x3c00, 0x4000, 0xbc00, 0x3800, 0x4200, 0x8000, 0xb800]
    -- 1a. AveragePool 3x3 s=2 p=1 count_include_pad = 0 (default)
    let rawAp33Excl := mkPoolOnnx "AveragePool" "ap33_s2_p1_excl" #[1, 16, 14, 14] #[1, 16, 7, 7]
      #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[2, 2],
        pbAttrInts "pads" #[1, 1, 1, 1], pbAttrInt "count_include_pad" 0]
    checkOnnx0Ulp "avgpool_3x3_s2_p1_excl" rawAp33Excl #[xAvg] { c := 16, h := 7, w := 7 }
      (expectNonNaN := some false)
      (checkSummary := fun s => do
        if s.pePool != 1 || s.total != 1 then throw s!"avgpool_3x3_s2_p1_excl: expected 1 pePool, got {repr s}")

    -- 1b. AveragePool 3x3 s=2 p=1 count_include_pad = 1
    let rawAp33Incl := mkPoolOnnx "AveragePool" "ap33_s2_p1_incl" #[1, 16, 14, 14] #[1, 16, 7, 7]
      #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[2, 2],
        pbAttrInts "pads" #[1, 1, 1, 1], pbAttrInt "count_include_pad" 1]
    checkOnnx0Ulp "avgpool_3x3_s2_p1_incl" rawAp33Incl #[xAvg] { c := 16, h := 7, w := 7 }
      (expectNonNaN := some false)
      (checkSummary := fun s => do
        if s.pePool != 1 || s.total != 1 then throw s!"avgpool_3x3_s2_p1_incl: expected 1 pePool, got {repr s}")

    -- Confirm corner pixel (0,0,0) actually differs between count_include_pad=0 and count_include_pad=1
    let wExcl ← evalOnnxBytes rawAp33Excl { target := .h17 } #[xAvg]
    let wIncl ← evalOnnxBytes rawAp33Incl { target := .h17 } #[xAvg]
    let cExcl := elem { c := 16, h := 7, w := 7 } wExcl[0]! ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
    let cIncl := elem { c := 16, h := 7, w := 7 } wIncl[0]! ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
    if cExcl == cIncl then
      throw s!"avgpool_3x3_s2_p1: expected corner (0,0,0) to differ between count_include_pad=0 and 1, both={repr cExcl}"

    -- 2. NE-backed AveragePool 6x6 s=2 p=1 [1, 8, 12, 12] -> [1, 8, 5, 5] with count_include_pad = 1
    let xNeAvg := mkSurfaceFromPattern { c := 8, h := 12, w := 12 }
      #[0x3c00, 0x3800, 0x4000, 0xbc00, 0x3400, 0x4200, 0xb800]
    let rawAp66Incl := mkPoolOnnx "AveragePool" "ap66_s2_p1_incl" #[1, 8, 12, 12] #[1, 8, 5, 5]
      #[pbAttrInts "kernel_shape" #[6, 6], pbAttrInts "strides" #[2, 2],
        pbAttrInts "pads" #[1, 1, 1, 1], pbAttrInt "count_include_pad" 1]
    checkOnnx0Ulp "avgpool_6x6_s2_p1_ne_incl" rawAp66Incl #[xNeAvg] { c := 8, h := 5, w := 5 }
      (expectNonNaN := some true)
      (checkSummary := fun s => do
        if s.nePool != 1 || s.total != 1 then throw s!"avgpool_6x6_s2_p1_ne_incl: expected 1 nePool, got {repr s}")

    -- 3. Global-sized AveragePool 7x7 valid [1, 8, 7, 7] -> [1, 8, 1, 1] (.peReduceGlobal path, requires_non_nan_inputs = false)
    let rawAp77Global := mkPoolOnnx "AveragePool" "ap77_global" #[1, 8, 7, 7] #[1, 8, 1, 1]
      #[pbAttrInts "kernel_shape" #[7, 7], pbAttrInts "strides" #[1, 1], pbAttrInts "pads" #[0, 0, 0, 0]]
    let xAp77 := mkSurfaceFromPattern { c := 8, h := 7, w := 7 }
      #[0x3c00, 0x3800, 0xbc00, 0x4000, 0x8000, 0x3400, 0xb800]
    checkOnnx0Ulp "avgpool_7x7_global_pereduce" rawAp77Global #[xAp77] { c := 8, h := 1, w := 1 }
      (expectNonNaN := some false)
      (checkSummary := fun s => do
        if s.peReduce != 1 || s.total != 1 then throw s!"avgpool_7x7_global_pereduce: expected 1 peReduce, got {repr s}")
  ))

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2a neg: MaxPool ceil_mode=2 fails closed" (do
    let raw := mkPoolOnnx "MaxPool" "mp_ceil2" #[1, 4, 4, 4] #[1, 4, 2, 2]
      #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[2, 2], pbAttrInt "ceil_mode" 2]
    compileOnnxBytes raw { target := .h17 }
  ) "ceil_mode")

  tasks := tasks.push (fun () => checkErr "v3 e2e m5c3 neg: MaxPool dilations=[2,2] fails closed" (do
    let raw := mkPoolOnnx "MaxPool" "mp_dil" #[1, 8, 8, 8] #[1, 8, 4, 4]
      #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[1, 1], pbAttrInts "dilations" #[2, 2]]
    compileOnnxBytes raw { target := .h17 }
  ) "dilations")

  tasks := tasks.push (fun () => checkErr "v3 e2e m5c3 neg: 2-output MaxPool (Indices) fails closed" (do
    let raw := mkPoolOnnx "MaxPool" "mp_indices" #[1, 8, 8, 8] #[1, 8, 4, 4]
      #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[2, 2], pbAttrInts "pads" #[1, 1, 1, 1]]
      (outs := #["y", "indices"])
    compileOnnxBytes raw { target := .h17 }
  ) "1 input and 1 output")

  tasks := tasks.push (fun () => checkErr "v3 e2e m5c3 neg: MaxPool kw=9 exceeds bounds fails closed" (do
    let raw := mkPoolOnnx "MaxPool" "mp_kw9" #[1, 8, 12, 12] #[1, 8, 10, 4]
      #[pbAttrInts "kernel_shape" #[3, 9], pbAttrInts "strides" #[1, 1]]
    compileOnnxBytes raw { target := .h17 }
  ) "kernel_shape")

  tasks := tasks.push (fun () => checkErr "v3 e2e m5c3 neg: MaxPool strides=[3,3] fails closed" (do
    let raw := mkPoolOnnx "MaxPool" "mp_s3" #[1, 8, 12, 12] #[1, 8, 4, 4]
      #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[3, 3]]
    compileOnnxBytes raw { target := .h17 }
  ) "strides")

  tasks := tasks.push (fun () => checkErr "v3 e2e m5c3 neg: AveragePool 6x6 padded with count_include_pad=0 fails closed" (do
    let raw := mkPoolOnnx "AveragePool" "ap66_excl_pad" #[1, 8, 12, 12] #[1, 8, 5, 5]
      #[pbAttrInts "kernel_shape" #[6, 6], pbAttrInts "strides" #[2, 2],
        pbAttrInts "pads" #[1, 1, 1, 1], pbAttrInt "count_include_pad" 0]
    compileOnnxBytes raw { target := .h17 }
  ) "exclude_pad=true")

  tasks := tasks.push (fun () => checkErr "v3 e2e m5c3 neg: MaxPool storage_order=1 fails closed" (do
    let raw := mkPoolOnnx "MaxPool" "mp_storage" #[1, 8, 8, 8] #[1, 8, 4, 4]
      #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[2, 2], pbAttrInt "storage_order" 1]
    compileOnnxBytes raw { target := .h17 }
  ) "storage_order")

  tasks := tasks.push (fun () => checkErr "v3 e2e m5c3 neg: MaxPool unknown attribute fails closed" (do
    let raw := mkPoolOnnx "MaxPool" "mp_unknown" #[1, 8, 8, 8] #[1, 8, 4, 4]
      #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInt "bogus_attr" 1]
    compileOnnxBytes raw { target := .h17 }
  ) "unsupported attribute")

  let mkCompactResNetOnnx (name : String) (hw c fc : Nat) : ByteArray :=
    let mkW (n : Nat) (seed : Nat) : Array UInt16 := Array.ofFn (n := n) fun i =>
      match (i.val + seed) % 6 with
      | 0 => 0x2c00 -- +0.0625
      | 1 => 0xac00 -- -0.0625
      | 2 => 0x3000 -- +0.125
      | 3 => 0xb000 -- -0.125
      | 4 => 0x2800 -- +0.03125
      | _ => 0xa800 -- -0.03125
    let mkB (n : Nat) (seed : Nat) : Array UInt16 := Array.ofFn (n := n) fun i =>
      if (i.val + seed) % 2 == 0 then 0x2800 else 0xa800
    let ci : Int := Int.ofNat c
    let fci : Int := Int.ofNat fc
    let hwi : Int := Int.ofNat hw
    let inits : Array ProtoBuilder := #[
      pbTensorFp16Raw "w_stem" #[ci, 3, 7, 7] (mkW (c * 3 * 49) 1),
      pbTensorFp16Raw "b_stem" #[ci] (mkB c 2),
      pbTensorFp16Raw "w_c1" #[ci, ci, 3, 3] (mkW (c * c * 9) 3),
      pbTensorFp16Raw "b_c1" #[ci] (mkB c 4),
      pbTensorFp16Raw "w_c2" #[ci, ci, 3, 3] (mkW (c * c * 9) 5),
      pbTensorFp16Raw "b_c2" #[ci] (mkB c 6),
      pbTensorFp16Raw "w_fc" #[fci, ci] (mkW (fc * c) 7),
      pbTensorFp16Raw "b_fc" #[fci] (mkB fc 8)
    ]
    let nodes : Array ProtoBuilder := #[
      -- Stem: 7x7 s=2 p=3 Conv + Relu ([1,3,hw,hw] -> [1,c,hw/2,hw/2])
      pbNode "Conv" "stem_conv" #["x", "w_stem", "b_stem"] #["stem_c"]
        #[pbAttrInts "kernel_shape" #[7, 7], pbAttrInts "strides" #[2, 2], pbAttrInts "pads" #[3, 3, 3, 3]],
      pbNode "Relu" "stem_relu" #["stem_c"] #["stem_r"] #[],
      -- Stem MaxPool: 3x3 s=2 p=1 ([1,c,hw/2,hw/2] -> [1,c,hw/4,hw/4])
      pbNode "MaxPool" "stem_pool" #["stem_r"] #["p0"]
        #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[2, 2], pbAttrInts "pads" #[1, 1, 1, 1]],
      -- BasicBlock: Conv3x3+Relu -> Conv3x3 -> Add(skip) -> Relu ([1,c,hw/4,hw/4] -> [1,c,hw/4,hw/4])
      pbNode "Conv" "bb_conv1" #["p0", "w_c1", "b_c1"] #["bb_c1"]
        #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[1, 1], pbAttrInts "pads" #[1, 1, 1, 1]],
      pbNode "Relu" "bb_relu1" #["bb_c1"] #["bb_r1"] #[],
      pbNode "Conv" "bb_conv2" #["bb_r1", "w_c2", "b_c2"] #["bb_c2"]
        #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[1, 1], pbAttrInts "pads" #[1, 1, 1, 1]],
      pbNode "Add" "bb_add" #["bb_c2", "p0"] #["bb_a"] #[],
      pbNode "Relu" "bb_relu2" #["bb_a"] #["bb_out"] #[],
      -- Head: GAP -> Flatten -> Gemm ([1,c,hw/4,hw/4] -> [1,c,1,1] -> [1,c] -> [1,fc])
      pbNode "GlobalAveragePool" "gap" #["bb_out"] #["gap_out"] #[],
      pbNode "Flatten" "flat" #["gap_out"] #["flat_out"] #[pbAttrInt "axis" 1],
      pbNode "Gemm" "fc" #["flat_out", "w_fc", "b_fc"] #["logits"] #[pbAttrInt "transB" 1]
    ]
    pbWrapModel 17 (pbGraph name
      #[pbVITyped "x" #[1, 3, hwi, hwi] onnxFloat16]
      #[pbVITyped "logits" #[1, fci] onnxFloat16]
      inits nodes)

  tasks := tasks.push (fun () => checkOk "v3 e2e m5c3: compact ResNet stem+block chain (7x7s2p3 Conv+Relu -> 3x3s2p1 MaxPool -> BasicBlock -> GAP -> Flatten -> Gemm) 0-ULP on h16 & h17" (do
    let rawResNet := mkCompactResNetOnnx "compact_resnet_stem_block" 8 2 4
    let xImg := mkSurfaceFromPattern { c := 3, h := 8, w := 8 }
      #[0x3c00, 0xbc00, 0x3800, 0xb800, 0x4000, 0xc000, 0x3400, 0xb400, 0x0000]
    checkOnnx0Ulp "compact_resnet_stem_block" rawResNet #[xImg] { c := 4, h := 1, w := 1 }
      (expectNonNaN := some true)
      (checkSummary := fun s => do
        if s.pePool != 1 || s.peReduce != 1 || s.neConv != 4 || s.peOp != 1 || s.neAct != 1 || s.neView != 0 then
          throw s!"compact_resnet_stem_block: unexpected summary {repr s}")
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e m5c3: compact ResNet stem+block chain 16x16 (c=8, fc=10) cross-target h16 == h17" (do
    let rawResNet := mkCompactResNetOnnx "compact_resnet_stem_block_16x16" 16 8 10
    let xImg := mkSurfaceFromPattern { c := 3, h := 16, w := 16 }
      #[0x3c00, 0xbc00, 0x3800, 0xb800, 0x4000, 0xc000, 0x3400, 0xb400, 0x0000]
    let outD : TensorDims := { c := 10, h := 1, w := 1 }
    checkOnnxCrossTarget "compact_resnet_stem_block_16x16" rawResNet #[xImg] outD
      (expectNonNaN := some true)
      (checkSummary := fun tgt s => do
        if s.pePool != 1 || s.peReduce != 1 || s.neConv != 4 || s.peOp != 1 || s.neAct != 1 || s.neView != 0 then
          throw s!"compact_resnet_stem_block_16x16/{tgt.name}: unexpected summary {repr s}")
      (checkOutput := fun outSurf => do
        let mut nz : Nat := 0
        for hCh : ch in [:outD.c] do
          if let some v := elem outD outSurf ⟨ch, hCh.2.1⟩ ⟨0, by decide⟩ ⟨0, by decide⟩ then
            if (v &&& 0x7fff) != 0 then nz := nz + 1
        if nz == 0 then
          throw "compact_resnet_stem_block_16x16: expected non-zero output")
  ))

  -- ==========================================================================
  -- M6 Commit C2a: Mul, Concat(axis ∈ {1, -3}), and Pool ceil_mode ∈ {0, 1}
  -- ==========================================================================

  tasks := tasks.push (fun () => checkOk "v3 e2e m6c2a: Mul (4D elemwise, 4D SE broadcast both directions, 2D [1,C]) 0-ULP on h16 & h17" (do
    let mkMulOnnx (name : String) (aDims bDims yDims : Array Int)
        (attrs : Array ProtoBuilder := #[]) : ByteArray :=
      pbWrapModel 17 (pbGraph name
        #[pbVITyped "a" aDims onnxFloat16, pbVITyped "b" bDims onnxFloat16]
        #[pbVITyped "y" yDims onnxFloat16] #[]
        #[pbNode "Mul" "mul0" #["a", "b"] #["y"] attrs])
    let patA : Array UInt16 := #[0x3c00, 0xbc00, 0x4000, 0x3800, 0x0000, 0x8000, 0x4200, 0xb800, 0x0001]
    let patB : Array UInt16 := #[0x3800, 0x4000, 0xbc00, 0x3400, 0x4200, 0xc000, 0x0400, 0x3c00, 0x8000]
    let checkPeMulSummary : TaskVerifySummary → Except String Unit := fun s => do
      if s.peOp != 1 || s.total != 1 then throw s!"mul: expected 1 peOp, got {repr s}"

    -- 1. 4D elementwise [1, 4, 4, 4] * [1, 4, 4, 4]
    let a4 := mkSurfaceFromPattern { c := 4, h := 4, w := 4 } patA
    let b4 := mkSurfaceFromPattern { c := 4, h := 4, w := 4 } patB
    checkOnnx0Ulp "mul_4d_elemwise" (mkMulOnnx "mul_4d" #[1, 4, 4, 4] #[1, 4, 4, 4] #[1, 4, 4, 4])
      #[a4, b4] { c := 4, h := 4, w := 4 } (expectNonNaN := some false) (checkSummary := checkPeMulSummary)

    -- 2. 4D SE broadcast [1, 4, 1, 1] * [1, 4, 4, 4]
    let scale := mkSurfaceFromPattern { c := 4, h := 1, w := 1 } #[0x3800, 0x4000, 0xbc00, 0x3400]
    checkOnnx0Ulp "mul_4d_bcast_1c11_lhs" (mkMulOnnx "mul_bcast_l" #[1, 4, 1, 1] #[1, 4, 4, 4] #[1, 4, 4, 4])
      #[scale, b4] { c := 4, h := 4, w := 4 } (expectNonNaN := some false) (checkSummary := checkPeMulSummary)

    -- 3. 4D reverse SE broadcast [1, 4, 4, 4] * [1, 4, 1, 1]
    checkOnnx0Ulp "mul_4d_bcast_1c11_rhs" (mkMulOnnx "mul_bcast_r" #[1, 4, 4, 4] #[1, 4, 1, 1] #[1, 4, 4, 4])
      #[a4, scale] { c := 4, h := 4, w := 4 } (expectNonNaN := some false) (checkSummary := checkPeMulSummary)

    -- 4. 2D elementwise [1, 8] * [1, 8]
    let a2 := mkSurfaceFromPattern { c := 8, h := 1, w := 1 } patA
    let b2 := mkSurfaceFromPattern { c := 8, h := 1, w := 1 } patB
    checkOnnx0Ulp "mul_2d_1c" (mkMulOnnx "mul_2d" #[1, 8] #[1, 8] #[1, 8])
      #[a2, b2] { c := 8, h := 1, w := 1 } (expectNonNaN := some false) (checkSummary := checkPeMulSummary)
  ))

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2a neg: Mul unknown attribute fails closed" (do
    let raw := pbWrapModel 17 (pbGraph "mul_attr"
      #[pbVITyped "a" #[1, 4, 2, 2] onnxFloat16, pbVITyped "b" #[1, 4, 2, 2] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 2, 2] onnxFloat16] #[]
      #[pbNode "Mul" "mul0" #["a", "b"] #["y"] #[pbAttrInt "bogus" 1]])
    compileOnnxBytes raw { target := .h17 }
  ) "expects 0 attributes")

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2a neg: Mul on two constant initializers fails closed" (do
    let raw := pbWrapModel 17 (pbGraph "mul_init"
      #[pbVITyped "a" #[1, 4, 2, 2] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 2, 2] onnxFloat16]
      #[pbTensorFp16Raw "k1" #[1, 4, 1, 1] #[0x3c00, 0x3c00, 0x3c00, 0x3c00],
        pbTensorFp16Raw "k2" #[1, 4, 1, 1] #[0x4000, 0x4000, 0x4000, 0x4000]]
      #[pbNode "Mul" "mul0" #["k1", "k2"] #["y"] #[]])
    compileOnnxBytes raw { target := .h17 }
  ) "two constant initializers")

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2a neg: Mul invalid broadcast fails closed" (do
    let raw := pbWrapModel 17 (pbGraph "mul_bad_bcast"
      #[pbVITyped "a" #[1, 4, 3, 2] onnxFloat16, pbVITyped "b" #[1, 4, 2, 2] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 3, 2] onnxFloat16] #[]
      #[pbNode "Mul" "mul0" #["a", "b"] #["y"] #[]])
    compileOnnxBytes raw { target := .h17 }
  ) "incompatible broadcast shapes")

  tasks := tasks.push (fun () => checkOk "v3 e2e m6c2a: Concat (2-way axis=1, 4-way Inception-style axis=1, negative axis=-3) 0-ULP on h16 & h17" (do
    -- 1. 2-way Concat (axis=1) feeding Relu (uses materialized neView because inputs are direct graph
    --    inputs; concat_4way_inception below exercises zero-copy aliasing)
    let rawCat2 := pbWrapModel 17 (pbGraph "concat_2way_ax1"
      #[pbVITyped "a" #[1, 2, 4, 4] onnxFloat16, pbVITyped "b" #[1, 3, 4, 4] onnxFloat16]
      #[pbVITyped "y" #[1, 5, 4, 4] onnxFloat16] #[]
      #[pbNode "Concat" "cat0" #["a", "b"] #["c"] #[pbAttrInt "axis" 1],
        pbNode "Relu" "r0" #["c"] #["y"] #[]])
    let xA := mkSurfaceFromPattern { c := 2, h := 4, w := 4 } #[0x3c00, 0xbc00, 0x4000, 0x3800, 0x0000]
    let xB := mkSurfaceFromPattern { c := 3, h := 4, w := 4 } #[0x4200, 0xb800, 0x3400, 0xc000, 0x3c00]
    checkOnnx0Ulp "concat_2way_ax1_relu" rawCat2 #[xA, xB] { c := 5, h := 4, w := 4 }
      (expectNonNaN := some true)
      (checkSummary := fun s => do
        if s.neAct != 1 then throw s!"concat_2way_ax1_relu: expected 1 neAct, got {repr s}")

    -- 2. 4-way GoogLeNet Inception-style Concat (axis=1) from 4 branches of a single input
    --    (exercises zero-copy cConcat with 4 distinct channel widths: 2 + 3 + 2 + 1 = 8)
    let mkW (n : Nat) (seed : Nat) : Array UInt16 := Array.ofFn (n := n) fun i =>
      match (i.val + seed) % 4 with
      | 0 => 0x3400 | 1 => 0xb400 | 2 => 0x3000 | _ => 0xb000
    let rawIncep := pbWrapModel 17 (pbGraph "concat_4way_inception"
      #[pbVITyped "x" #[1, 4, 4, 4] onnxFloat16]
      #[pbVITyped "y" #[1, 8, 4, 4] onnxFloat16]
      #[pbTensorFp16Raw "w1" #[2, 4, 1, 1] (mkW 8 1),
        pbTensorFp16Raw "w2" #[3, 4, 1, 1] (mkW 12 2),
        pbTensorFp16Raw "w3" #[2, 4, 1, 1] (mkW 8 3),
        pbTensorFp16Raw "w4" #[1, 4, 1, 1] (mkW 4 4)]
      #[pbNode "Conv" "b1" #["x", "w1"] #["o1"] #[pbAttrInts "kernel_shape" #[1, 1]],
        pbNode "Conv" "b2" #["x", "w2"] #["o2"] #[pbAttrInts "kernel_shape" #[1, 1]],
        pbNode "Conv" "b3" #["x", "w3"] #["o3"] #[pbAttrInts "kernel_shape" #[1, 1]],
        pbNode "Conv" "b4" #["x", "w4"] #["o4"] #[pbAttrInts "kernel_shape" #[1, 1]],
        pbNode "Concat" "cat4" #["o1", "o2", "o3", "o4"] #["y"] #[pbAttrInt "axis" 1]])
    let xIncep := mkSurfaceFromPattern { c := 4, h := 4, w := 4 } #[0x3c00, 0xbc00, 0x3800, 0x4000, 0xb800]
    checkOnnx0Ulp "concat_4way_inception" rawIncep #[xIncep] { c := 8, h := 4, w := 4 }
      (expectNonNaN := some true)
      (checkSummary := fun s => do
        if s.neConv != 4 || s.neView != 0 || s.total != 4 then
          throw s!"concat_4way_inception: expected 4 zero-copy neConv (neView=0, total=4), got {repr s}")

    -- 3. Negative axis = -3 (equivalent to channel axis 1 on 4D tensors)
    let rawCatNeg := pbWrapModel 17 (pbGraph "concat_neg3"
      #[pbVITyped "a" #[1, 2, 3, 3] onnxFloat16, pbVITyped "b" #[1, 2, 3, 3] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 3, 3] onnxFloat16] #[]
      #[pbNode "Concat" "cat_neg" #["a", "b"] #["y"] #[pbAttrInt "axis" (-3)]])
    let xN1 := mkSurfaceFromPattern { c := 2, h := 3, w := 3 } #[0x3c00, 0x4000, 0xbc00, 0x3800]
    let xN2 := mkSurfaceFromPattern { c := 2, h := 3, w := 3 } #[0x4200, 0xb800, 0x3400, 0x0000]
    checkOnnx0Ulp "concat_axis_neg3" rawCatNeg #[xN1, xN2] { c := 4, h := 3, w := 3 }
      (expectNonNaN := some true)
  ))

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2a neg: Concat missing axis fails closed" (do
    let raw := pbWrapModel 17 (pbGraph "cat_no_axis"
      #[pbVITyped "a" #[1, 2, 2, 2] onnxFloat16, pbVITyped "b" #[1, 2, 2, 2] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 2, 2] onnxFloat16] #[]
      #[pbNode "Concat" "cat0" #["a", "b"] #["y"] #[]])
    compileOnnxBytes raw { target := .h17 }
  ) "missing required 'axis'")

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2a neg: Concat axis=0 non-unit batch fails closed" (do
    let raw := pbWrapModel 17 (pbGraph "cat_ax0"
      #[pbVITyped "a" #[1, 2, 2, 2] onnxFloat16, pbVITyped "b" #[1, 2, 2, 2] onnxFloat16]
      #[pbVITyped "y" #[2, 2, 2, 2] onnxFloat16] #[]
      #[pbNode "Concat" "cat0" #["a", "b"] #["y"] #[pbAttrInt "axis" 0]])
    compileOnnxBytes raw { target := .h17 }
  ) "unsupported output shape")

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2a neg: Concat axis=4 out of range fails closed" (do
    let raw := pbWrapModel 17 (pbGraph "cat_ax4"
      #[pbVITyped "a" #[1, 2, 2, 2] onnxFloat16, pbVITyped "b" #[1, 2, 2, 2] onnxFloat16]
      #[pbVITyped "y" #[1, 2, 4, 2] onnxFloat16] #[]
      #[pbNode "Concat" "cat0" #["a", "b"] #["y"] #[pbAttrInt "axis" 4]])
    compileOnnxBytes raw { target := .h17 }
  ) "out of range")

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2a neg: Concat axis=-1 unaligned W fails closed" (do
    let raw := pbWrapModel 17 (pbGraph "cat_axm1"
      #[pbVITyped "a" #[1, 2, 2, 2] onnxFloat16, pbVITyped "b" #[1, 2, 2, 2] onnxFloat16]
      #[pbVITyped "y" #[1, 2, 2, 4] onnxFloat16] #[]
      #[pbNode "Concat" "cat0" #["a", "b"] #["y"] #[pbAttrInt "axis" (-1)]])
    compileOnnxBytes raw { target := .h17 }
  ) "not a multiple of 32")

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2a neg: Concat 0 inputs fails closed" (do
    let raw := pbWrapModel 17 (pbGraph "cat_0in"
      #[pbVITyped "a" #[1, 2, 2, 2] onnxFloat16]
      #[pbVITyped "y" #[1, 2, 2, 2] onnxFloat16] #[]
      #[pbNode "Concat" "cat0" #[] #["y"] #[pbAttrInt "axis" 1]])
    compileOnnxBytes raw { target := .h17 }
  ) ">= 1 input")

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2a neg: Concat H/W mismatch fails closed" (do
    let raw := pbWrapModel 17 (pbGraph "cat_hw_mismatch"
      #[pbVITyped "a" #[1, 2, 2, 2] onnxFloat16, pbVITyped "b" #[1, 2, 3, 2] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 2, 2] onnxFloat16] #[]
      #[pbNode "Concat" "cat0" #["a", "b"] #["y"] #[pbAttrInt "axis" 1]])
    compileOnnxBytes raw { target := .h17 }
  ) "incompatible input shapes")

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2a neg: Concat unknown attribute fails closed" (do
    let raw := pbWrapModel 17 (pbGraph "cat_bad_attr"
      #[pbVITyped "a" #[1, 2, 2, 2] onnxFloat16, pbVITyped "b" #[1, 2, 2, 2] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 2, 2] onnxFloat16] #[]
      #[pbNode "Concat" "cat0" #["a", "b"] #["y"] #[pbAttrInt "axis" 1, pbAttrInt "bogus" 0]])
    compileOnnxBytes raw { target := .h17 }
  ) "unsupported attribute")

  tasks := tasks.push (fun () => checkOk "v3 e2e m6c2a: MaxPool & AveragePool ceil_mode=1 (even dim ceil!=floor, trailing-window clamp, AveragePool count_include_pad=0) 0-ULP on h16 & h17" (do
    let poolPat : Array UInt16 := #[0x3c00, 0xbc00, 0x4000, 0x3800, 0x4400, 0xb800, 0x4200, 0x0000, 0xc000]
    let checkPePoolSummary : TaskVerifySummary → Except String Unit := fun s => do
      if s.pePool != 1 || s.total != 1 then throw s!"pool_ceil: expected 1 pePool, got {repr s}"

    -- 1. MaxPool k=3, s=2, p=0, ceil_mode=1 on 4x4 -> 2x2 (floor would give 1x1!)
    let x44 := mkSurfaceFromPattern { c := 4, h := 4, w := 4 } poolPat
    let rawMpCeil44 := mkPoolOnnx "MaxPool" "mp_ceil_4x4" #[1, 4, 4, 4] #[1, 4, 2, 2]
      #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[2, 2],
        pbAttrInts "pads" #[0, 0, 0, 0], pbAttrInt "ceil_mode" 1]
    checkOnnx0Ulp "maxpool_ceil1_4x4_to_2x2" rawMpCeil44 #[x44] { c := 4, h := 2, w := 2 }
      (expectNonNaN := some false) (checkSummary := checkPePoolSummary)

    -- 2. MaxPool trailing-window clamp: inp=2, k=3, s=2, p=[0,0,2,2], ceil_mode=1 -> clamped to 1x1
    --    (oRaw = ceil((2+0+2-3)/2)+1 = 2, but (2-1)*2 = 2 >= inp+pBefore = 2, so ONNX clamps o=1!)
    let x22 := mkSurfaceFromPattern { c := 4, h := 2, w := 2 } poolPat
    let rawMpClamp := mkPoolOnnx "MaxPool" "mp_ceil_clamp" #[1, 4, 2, 2] #[1, 4, 1, 1]
      #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[2, 2],
        pbAttrInts "pads" #[0, 0, 2, 2], pbAttrInt "ceil_mode" 1]
    checkOnnx0Ulp "maxpool_ceil1_clamp_2x2_to_1x1" rawMpClamp #[x22] { c := 4, h := 1, w := 1 }
      (expectNonNaN := some false) (checkSummary := checkPePoolSummary)

    -- 3. AveragePool k=3, s=2, p=0, ceil_mode=1, count_include_pad=0 on 4x4 -> 2x2 (pePool, 0 ULP)
    let rawApCeil44 := mkPoolOnnx "AveragePool" "ap_ceil_4x4" #[1, 4, 4, 4] #[1, 4, 2, 2]
      #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[2, 2],
        pbAttrInts "pads" #[0, 0, 0, 0], pbAttrInt "ceil_mode" 1, pbAttrInt "count_include_pad" 0]
    checkOnnx0Ulp "avgpool_ceil1_excl_4x4_to_2x2" rawApCeil44 #[x44] { c := 4, h := 2, w := 2 }
      (expectNonNaN := some false) (checkSummary := checkPePoolSummary)
  ))

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2a neg: MaxPool ceil_mode=1 + auto_pad=SAME_UPPER fails closed" (do
    let raw := mkPoolOnnx "MaxPool" "mp_ceil_same" #[1, 4, 4, 4] #[1, 4, 2, 2]
      #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[2, 2],
        pbAttrString "auto_pad" "SAME_UPPER", pbAttrInt "ceil_mode" 1]
    compileOnnxBytes raw { target := .h17 }
  ) "cannot be combined with auto_pad")

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2a neg: AveragePool ceil_mode=1 + count_include_pad=1 with extra trailing pad fails closed" (do
    let raw := mkPoolOnnx "AveragePool" "ap_ceil_incl" #[1, 4, 4, 4] #[1, 4, 2, 2]
      #[pbAttrInts "kernel_shape" #[3, 3], pbAttrInts "strides" #[2, 2],
        pbAttrInts "pads" #[0, 0, 0, 0], pbAttrInt "ceil_mode" 1, pbAttrInt "count_include_pad" 1]
    compileOnnxBytes raw { target := .h17 }
  ) "requires count_include_pad=0")

  -- ── M6 C2b: Concat hardening ────────────────────────────────────────────────
  tasks := tasks.push (fun () => checkOk "v3 e2e m6c2b: Concat(x, x) duplicate input 0-ULP on h16 & h17" (do
    let raw := pbWrapModel 17 (pbGraph "concat_dup_input"
      #[pbVITyped "x" #[1, 2, 3, 3] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 3, 3] onnxFloat16] #[]
      #[pbNode "Concat" "cat_dup" #["x", "x"] #["y"] #[pbAttrInt "axis" 1]])
    let x := mkSurfaceFromPattern { c := 2, h := 3, w := 3 } #[0x3c00, 0xbc00, 0x4000, 0x3800, 0x0000]
    checkOnnx0Ulp "concat_dup_input" raw #[x] { c := 4, h := 3, w := 3 }
      (expectNonNaN := some true)
  ))

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2b neg: Concat on NaN constant initializer fails closed" (do
    let cInit := pbTensorFp16Raw "c" #[1, 2, 2, 2] (Array.replicate 8 0x7e00)
    let raw := pbWrapModel 17 (pbGraph "concat_const_in"
      #[pbVITyped "a" #[1, 2, 2, 2] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 2, 2] onnxFloat16] #[cInit]
      #[pbNode "Concat" "cat0" #["a", "c"] #["y"] #[pbAttrInt "axis" 1]])
    compileOnnxBytes raw { target := .h17 }
  ) "contains NaN")

  -- ── M6 C2b: Sigmoid (4D, 2D, fused Conv+Sigmoid, negatives) ────────────────
  tasks := tasks.push (fun () => checkOk "v3 e2e m6c2b: Sigmoid (4D, 2D [1,8], fused Conv+Sigmoid) 0-ULP on h16 & h17" (do
    -- 1. Standalone 4D Sigmoid (covers normal, subnormal, +-0, +-max, +-Inf)
    let rawSig4D := mkReluTestOnnx #[1, 4, 2, 4] "Sigmoid"
    let x4D := mkSurfaceFromPattern { c := 4, h := 2, w := 4 } testFp16Values
    checkOnnx0Ulp "sigmoid_4d" rawSig4D #[x4D] { c := 4, h := 2, w := 4 }
      (expectNonNaN := some true)
      (checkSummary := fun s => do
        if s.neAct != 1 || s.total != 1 then throw s!"sigmoid_4d: expected 1 neAct, got {repr s}")

    -- 2. Standalone 2D [1, 8] Sigmoid
    let rawSig2D := mkReluTestOnnx #[1, 8] "Sigmoid"
    let x2D := mkSurfaceFromPattern { c := 8, h := 1, w := 1 } testFp16Values
    checkOnnx0Ulp "sigmoid_2d" rawSig2D #[x2D] { c := 8, h := 1, w := 1 }
      (expectNonNaN := some true)
      (checkSummary := fun s => do
        if s.neAct != 1 || s.total != 1 then throw s!"sigmoid_2d: expected 1 neAct, got {repr s}")

    -- 3. Fused Conv + Sigmoid (isBitExactConvAct = true -> single neConv task!)
    let wWords : Array UInt16 := Array.ofFn (n := 4 * 4) fun i =>
      match i.val % 4 with | 0 => 0x3800 | 1 => 0xb800 | 2 => 0x3400 | _ => 0xb400
    let bWords : Array UInt16 := #[0x3800, 0xb800, 0x0000, 0x3400]
    let rawConvSig := pbWrapModel 17 (pbGraph "conv_sigmoid_fused"
      #[pbVITyped "x" #[1, 4, 3, 3] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 3, 3] onnxFloat16]
      #[pbTensorFp16Raw "w" #[4, 4, 1, 1] wWords, pbTensorFp16Raw "b" #[4] bWords]
      #[pbNode "Conv" "c0" #["x", "w", "b"] #["h"] #[pbAttrInts "kernel_shape" #[1, 1]],
        pbNode "Sigmoid" "s0" #["h"] #["y"] #[]])
    let xConv := mkSurfaceFromPattern { c := 4, h := 3, w := 3 } #[0x3c00, 0xbc00, 0x4000, 0x3800, 0xc000, 0x0000]
    checkOnnx0Ulp "conv_sigmoid_fused" rawConvSig #[xConv] { c := 4, h := 3, w := 3 }
      (expectNonNaN := some true)
      (checkSummary := fun s => do
        if s.neConv != 1 || s.neAct != 0 || s.total != 1 then
          throw s!"conv_sigmoid_fused: expected fused 1 neConv (neAct=0, total=1), got {repr s}")
  ))

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2b neg: Sigmoid unknown attribute fails closed" (do
    let raw := mkReluTestOnnx #[1, 4, 2, 2] "Sigmoid" #[pbAttrInt "bogus" 1]
    compileOnnxBytes raw { target := .h17 }
  ) "expects 0 attributes")

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2b neg: Sigmoid 3D input fails closed" (do
    let raw := mkReluTestOnnx #[1, 4, 4] "Sigmoid"
    compileOnnxBytes raw { target := .h17 }
  ) "expected 4D [1, C, H, W] or 2D [1, C]")

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2b neg: Sigmoid on constant initializer fails closed" (do
    let cInit := pbTensorFp16Raw "c" #[1, 4, 2, 2] (Array.replicate 16 0x3c00)
    let raw := pbWrapModel 17 (pbGraph "sig_const"
      #[pbVITyped "x" #[1, 4, 2, 2] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 2, 2] onnxFloat16] #[cInit]
      #[pbNode "Sigmoid" "s0" #["c"] #["y"] #[]])
    compileOnnxBytes raw { target := .h17 }
  ) "on constant initializer")

  -- ── M6 C2b: HardSigmoid (4D default, 4D alpha=1/6, 2D, fused vs unfused Conv+HSig, negatives) ─
  tasks := tasks.push (fun () => checkOk "v3 e2e m6c2b: HardSigmoid (4D default, 4D MobileNetV3 1/6, 2D, fused Conv+HSig(0.2), unfused Conv+HSig(1/6)) 0-ULP on h16 & h17" (do
    let x4D := mkSurfaceFromPattern { c := 4, h := 2, w := 4 } testFp16Values
    let x2D := mkSurfaceFromPattern { c := 8, h := 1, w := 1 } testFp16Values

    -- 1. 4D default (alpha=0.2, beta=0.5 omitted)
    let rawHsDef := mkReluTestOnnx #[1, 4, 2, 4] "HardSigmoid"
    checkOnnx0Ulp "hardsigmoid_4d_default" rawHsDef #[x4D] { c := 4, h := 2, w := 4 }
      (expectNonNaN := some true)
      (checkSummary := fun s => do
        if s.neAct != 1 || s.total != 1 then throw s!"hardsigmoid_4d_default: expected 1 neAct, got {repr s}")

    -- 2. 4D MobileNetV3 (alpha=1/6, beta omitted -> defaults to 0.5)
    let rawHsM3 := mkReluTestOnnx #[1, 4, 2, 4] "HardSigmoid" #[pbAttrFloat "alpha" (1.0 / 6.0)]
    checkOnnx0Ulp "hardsigmoid_4d_mbv3" rawHsM3 #[x4D] { c := 4, h := 2, w := 4 }
      (expectNonNaN := some true)
      (checkSummary := fun s => do
        if s.neAct != 1 || s.total != 1 then throw s!"hardsigmoid_4d_mbv3: expected 1 neAct, got {repr s}")

    -- 3. 2D [1, 8] HardSigmoid
    let rawHs2D := mkReluTestOnnx #[1, 8] "HardSigmoid" #[pbAttrFloat "alpha" 0.2, pbAttrFloat "beta" 0.5]
    checkOnnx0Ulp "hardsigmoid_2d" rawHs2D #[x2D] { c := 8, h := 1, w := 1 }
      (expectNonNaN := some true)
      (checkSummary := fun s => do
        if s.neAct != 1 || s.total != 1 then throw s!"hardsigmoid_2d: expected 1 neAct, got {repr s}")

    let wWords : Array UInt16 := Array.ofFn (n := 4 * 4) fun i =>
      match i.val % 4 with | 0 => 0x3800 | 1 => 0xb800 | 2 => 0x3400 | _ => 0xb400
    let bWords : Array UInt16 := #[0x3800, 0xb800, 0x0000, 0x3400]
    let xConv := mkSurfaceFromPattern { c := 4, h := 3, w := 3 } #[0x3c00, 0xbc00, 0x4000, 0x3800, 0xc000, 0x0000]

    -- 4. Fused Conv + HardSigmoid(0.2, 0.5) (preScale = 1.0 >= 1.0 -> isBitExactConvAct = true -> fused!)
    let rawConvHsFused := pbWrapModel 17 (pbGraph "conv_hsig_02_fused"
      #[pbVITyped "x" #[1, 4, 3, 3] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 3, 3] onnxFloat16]
      #[pbTensorFp16Raw "w" #[4, 4, 1, 1] wWords, pbTensorFp16Raw "b" #[4] bWords]
      #[pbNode "Conv" "c0" #["x", "w", "b"] #["h"] #[pbAttrInts "kernel_shape" #[1, 1]],
        pbNode "HardSigmoid" "hs0" #["h"] #["y"] #[pbAttrFloat "alpha" 0.2, pbAttrFloat "beta" 0.5]])
    checkOnnx0Ulp "conv_hsig_02_fused" rawConvHsFused #[xConv] { c := 4, h := 3, w := 3 }
      (expectNonNaN := some true)
      (checkSummary := fun s => do
        if s.neConv != 1 || s.neAct != 0 || s.total != 1 then
          throw s!"conv_hsig_02_fused: expected fused 1 neConv (neAct=0, total=1), got {repr s}")

    -- 5. Unfused Conv + HardSigmoid(1/6, 0.5) (preScale = f16(5/6) = 0x3aab < 1.0 -> isBitExactConvAct = false -> unfused & 0 ULP!)
    let rawConvHsUnfused := pbWrapModel 17 (pbGraph "conv_hsig_1_6_unfused"
      #[pbVITyped "x" #[1, 4, 3, 3] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 3, 3] onnxFloat16]
      #[pbTensorFp16Raw "w" #[4, 4, 1, 1] wWords, pbTensorFp16Raw "b" #[4] bWords]
      #[pbNode "Conv" "c0" #["x", "w", "b"] #["h"] #[pbAttrInts "kernel_shape" #[1, 1]],
        pbNode "HardSigmoid" "hs0" #["h"] #["y"] #[pbAttrFloat "alpha" (1.0 / 6.0), pbAttrFloat "beta" 0.5]])
    checkOnnx0Ulp "conv_hsig_1_6_unfused" rawConvHsUnfused #[xConv] { c := 4, h := 3, w := 3 }
      (expectNonNaN := some true)
      (checkSummary := fun s => do
        if s.neConv != 1 || s.neAct != 1 || s.total != 2 then
          throw s!"conv_hsig_1_6_unfused: expected unfused 1 neConv + 1 neAct (total=2), got {repr s}")
  ))

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2b neg: HardSigmoid beta != 0.5 fails closed" (do
    let raw := mkReluTestOnnx #[1, 4, 2, 2] "HardSigmoid" #[pbAttrFloat "alpha" 0.2, pbAttrFloat "beta" 0.25]
    compileOnnxBytes raw { target := .h17 }
  ) "unsupported beta")

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2b neg: HardSigmoid alpha <= 0 fails closed" (do
    let raw := mkReluTestOnnx #[1, 4, 2, 2] "HardSigmoid" #[pbAttrFloat "alpha" (-0.2)]
    compileOnnxBytes raw { target := .h17 }
  ) "must be finite and > 0")

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2b neg: HardSigmoid alpha = NaN fails closed" (do
    let raw := mkReluTestOnnx #[1, 4, 2, 2] "HardSigmoid" #[pbAttrFloat "alpha" (0.0 / 0.0)]
    compileOnnxBytes raw { target := .h17 }
  ) "must be finite and > 0")

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2b neg: HardSigmoid unknown attribute fails closed" (do
    let raw := mkReluTestOnnx #[1, 4, 2, 2] "HardSigmoid" #[pbAttrInt "bogus" 1]
    compileOnnxBytes raw { target := .h17 }
  ) "unsupported attribute")

  -- ── M6 C2b: HardSwish (4D, 2D, Conv+HardSwish, compact MobileNetV3 SE block, negatives) ───
  tasks := tasks.push (fun () => checkOk "v3 e2e m6c2b: HardSwish (4D, 2D [1,8], Conv+HardSwish, MobileNetV3 SE block) 0-ULP on h16 & h17" (do
    let x4D := mkSurfaceFromPattern { c := 4, h := 2, w := 4 } testFp16Values
    let x2D := mkSurfaceFromPattern { c := 8, h := 1, w := 1 } testFp16Values

    -- 1. Standalone 4D HardSwish (neAct + peOp)
    let rawHsw4D := mkReluTestOnnx #[1, 4, 2, 4] "HardSwish"
    checkOnnx0Ulp "hardswish_4d" rawHsw4D #[x4D] { c := 4, h := 2, w := 4 }
      (expectNonNaN := some true)
      (checkSummary := fun s => do
        if s.neAct != 1 || s.peOp != 1 || s.total != 2 then
          throw s!"hardswish_4d: expected 1 neAct + 1 peOp (total=2), got {repr s}")

    -- 2. Standalone 2D [1, 8] HardSwish
    let rawHsw2D := mkReluTestOnnx #[1, 8] "HardSwish"
    checkOnnx0Ulp "hardswish_2d" rawHsw2D #[x2D] { c := 8, h := 1, w := 1 }
      (expectNonNaN := some true)
      (checkSummary := fun s => do
        if s.neAct != 1 || s.peOp != 1 || s.total != 2 then
          throw s!"hardswish_2d: expected 1 neAct + 1 peOp (total=2), got {repr s}")

    -- 3. Conv + HardSwish (neConv + neAct + peOp = 3)
    let mkW (n : Nat) (seed : Nat) : Array UInt16 := Array.ofFn (n := n) fun i =>
      match (i.val + seed) % 4 with
      | 0 => 0x3800 | 1 => 0xb800 | 2 => 0x3400 | _ => 0xb400
    let b4 : Array UInt16 := #[0x3400, 0xb400, 0x0000, 0x3800]
    let rawConvHsw := pbWrapModel 17 (pbGraph "conv_hardswish"
      #[pbVITyped "x" #[1, 4, 3, 3] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 3, 3] onnxFloat16]
      #[pbTensorFp16Raw "w" #[4, 4, 1, 1] (mkW 16 1), pbTensorFp16Raw "b" #[4] b4]
      #[pbNode "Conv" "c0" #["x", "w", "b"] #["h"] #[pbAttrInts "kernel_shape" #[1, 1]],
        pbNode "HardSwish" "hs0" #["h"] #["y"] #[]])
    let xConv := mkSurfaceFromPattern { c := 4, h := 3, w := 3 } #[0x3c00, 0xbc00, 0x4000, 0x3800, 0xc000, 0x0000]
    checkOnnx0Ulp "conv_hardswish" rawConvHsw #[xConv] { c := 4, h := 3, w := 3 }
      (expectNonNaN := some true)
      (checkSummary := fun s => do
        if s.neConv != 1 || s.neAct != 1 || s.peOp != 1 || s.total != 3 then
          throw s!"conv_hardswish: expected 1 neConv + 1 neAct + 1 peOp (total=3), got {repr s}")

    -- 4. Compact MobileNetV3 SE block on [1, 4, 4, 4]:
    --    GAP -> Conv1x1+Relu (fused!) -> Conv1x1+HardSigmoid(1/6) (unfused!) -> Mul([1,4,1,1]*[1,4,4,4]) -> HardSwish
    let rawSe := pbWrapModel 17 (pbGraph "mbv3_se_block"
      #[pbVITyped "x" #[1, 4, 4, 4] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 4, 4] onnxFloat16]
      #[pbTensorFp16Raw "w1" #[2, 4, 1, 1] (mkW 8 1),
        pbTensorFp16Raw "b1" #[2] #[0x3400, 0xb400],
        pbTensorFp16Raw "w2" #[4, 2, 1, 1] (mkW 8 3),
        pbTensorFp16Raw "b2" #[4] b4]
      #[pbNode "GlobalAveragePool" "gap" #["x"] #["g"] #[],
        pbNode "Conv" "se1" #["g", "w1", "b1"] #["s1"] #[pbAttrInts "kernel_shape" #[1, 1]],
        pbNode "Relu" "se_relu" #["s1"] #["r1"] #[],
        pbNode "Conv" "se2" #["r1", "w2", "b2"] #["s2"] #[pbAttrInts "kernel_shape" #[1, 1]],
        pbNode "HardSigmoid" "se_hsig" #["s2"] #["gate"] #[pbAttrFloat "alpha" (1.0 / 6.0)],
        pbNode "Mul" "se_scale" #["x", "gate"] #["scaled"] #[],
        pbNode "HardSwish" "out_hsw" #["scaled"] #["y"] #[]])
    let xSe := mkSurfaceFromPattern { c := 4, h := 4, w := 4 } #[0x3c00, 0xbc00, 0x4000, 0x3800, 0xb800, 0x4200, 0x0000]
    checkOnnx0Ulp "mbv3_se_block" rawSe #[xSe] { c := 4, h := 4, w := 4 }
      (expectNonNaN := some true)
      (checkSummary := fun s => do
        if s.peReduce != 1 || s.neConv != 2 || s.neAct != 2 || s.peOp != 2 || s.total != 7 then
          throw s!"mbv3_se_block: expected 1 peReduce + 2 neConv + 2 neAct + 2 peOp (total=7), got {repr s}")
  ))

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2b neg: HardSwish unknown attribute fails closed" (do
    let raw := mkReluTestOnnx #[1, 4, 2, 2] "HardSwish" #[pbAttrInt "bogus" 1]
    compileOnnxBytes raw { target := .h17 }
  ) "expects 0 attributes")

  tasks := tasks.push (fun () => checkErr "v3 e2e m6c2b neg: HardSwish 3D input fails closed" (do
    let raw := mkReluTestOnnx #[1, 4, 4] "HardSwish"
    compileOnnxBytes raw { target := .h17 }
  ) "expected 4D [1, C, H, W] or 2D [1, C]")

  -- ── Dynamic 2D Gemm -> CoreOp.matmul (0-ULP positive, courtyard compile/validate, negatives) ─
  let mkDynGemmOnnx (m k n : Nat) (attrs : Array ProtoBuilder := #[])
      (extraInputs : Array ProtoBuilder := #[])
      (nodeInputs : Array String := #["a", "b"])
      (inits : Array ProtoBuilder := #[])
      (outName : String := "y") : ByteArray :=
    let ins := #[pbVITyped "a" #[Int.ofNat m, Int.ofNat k] onnxFloat16,
                 pbVITyped "b" #[Int.ofNat k, Int.ofNat n] onnxFloat16] ++ extraInputs
    let outs := #[pbVITyped outName #[Int.ofNat m, Int.ofNat n] onnxFloat16]
    let nd := pbNode "Gemm" "gemm0" nodeInputs #[outName] attrs
    pbWrapModel 13 (pbGraph "dyn_gemm" ins outs inits #[nd])

  tasks := tasks.push (fun () => checkOk "v3 e2e dyn-gemm: 2D dynamic Gemm (single-slice, multi-slice M>16, Gemm->Relu, N=1) 0-ULP on h16 & h17" (do
    let valsA : Array UInt16 := #[0x3800, 0xb800, 0x3400, 0xb400, 0x3c00, 0xbc00, 0x0000, 0x8000, 0x3000, 0xb000, 0x3a00, 0xba00]
    let valsB : Array UInt16 := #[0x3400, 0x3800, 0xb400, 0x3c00, 0xb800, 0x0000, 0x3000, 0xbc00, 0x3600, 0xb600, 0x8000]

    -- 1a. [4, 8] @ [8, 16] with alpha = 1.0
    let a48 := mkSurfaceFromPattern { c := 4, h := 1, w := 8 } valsA
    let b816 := mkSurfaceFromPattern { c := 8, h := 1, w := 16 } valsB
    let raw48_1 := mkDynGemmOnnx 4 8 16 #[pbAttrFloat "alpha" 1.0, pbAttrInt "transA" 0, pbAttrInt "transB" 0]
    checkOnnx0Ulp "dyn_gemm_4x8x16_a1" raw48_1 #[a48, b816] { c := 4, h := 1, w := 16 }
      (checkSummary := fun s => do
        if s.neMatmul != 1 || s.total != 1 then
          throw s!"dyn_gemm_4x8x16_a1: expected 1 neMatmul (total=1), got {repr s}")

    -- 1b. [4, 8] @ [8, 16] with alpha = 0.03125
    let raw48_s := mkDynGemmOnnx 4 8 16 #[pbAttrFloat "alpha" 0.03125, pbAttrInt "transA" 0, pbAttrInt "transB" 0]
    checkOnnx0Ulp "dyn_gemm_4x8x16_a003125" raw48_s #[a48, b816] { c := 4, h := 1, w := 16 }
      (checkSummary := fun s => do
        if s.neMatmul != 1 || s.total != 1 then
          throw s!"dyn_gemm_4x8x16_a003125: expected 1 neMatmul (total=1), got {repr s}")

    -- 2. [20, 8] @ [8, 16] with alpha = 0.5 (multi-slice M > 16: 16 + 4)
    let a208 := mkSurfaceFromPattern { c := 20, h := 1, w := 8 } valsA
    let raw208 := mkDynGemmOnnx 20 8 16 #[pbAttrFloat "alpha" 0.5, pbAttrInt "transA" 0, pbAttrInt "transB" 0]
    checkOnnx0Ulp "dyn_gemm_20x8x16_a05" raw208 #[a208, b816] { c := 20, h := 1, w := 16 }
      (checkSummary := fun s => do
        if s.neMatmul != 2 || s.total != 2 then
          throw s!"dyn_gemm_20x8x16_a05: expected 2 neMatmul (total=2), got {repr s}")

    -- 3. [4, 8] @ [8, 16] -> Relu (Gemm -> Relu)
    let rawGemmRelu := pbWrapModel 13 (pbGraph "dyn_gemm_relu"
      #[pbVITyped "a" #[4, 8] onnxFloat16, pbVITyped "b" #[8, 16] onnxFloat16]
      #[pbVITyped "y" #[4, 16] onnxFloat16]
      #[]
      #[pbNode "Gemm" "g0" #["a", "b"] #["h"] #[pbAttrFloat "alpha" 0.03125, pbAttrInt "transA" 0, pbAttrInt "transB" 0],
        pbNode "Relu" "r0" #["h"] #["y"] #[]])
    checkOnnx0Ulp "dyn_gemm_4x8x16_relu" rawGemmRelu #[a48, b816] { c := 4, h := 1, w := 16 }
      (checkSummary := fun s => do
        if s.neMatmul != 1 || s.neAct != 1 || s.total != 2 then
          throw s!"dyn_gemm_4x8x16_relu: expected 1 neMatmul + 1 neAct (total=2), got {repr s}")

    -- 4. [3, 4] @ [4, 1] with alpha = 1.0 (N = 1 edge case)
    let a34 := mkSurfaceFromPattern { c := 3, h := 1, w := 4 } valsA
    let b41 := mkSurfaceFromPattern { c := 4, h := 1, w := 1 } valsB
    let raw341 := mkDynGemmOnnx 3 4 1 #[pbAttrFloat "alpha" 1.0, pbAttrInt "transA" 0, pbAttrInt "transB" 0]
    checkOnnx0Ulp "dyn_gemm_3x4x1_a1" raw341 #[a34, b41] { c := 3, h := 1, w := 1 }
      (checkSummary := fun s => do
        if s.neMatmul != 1 || s.total != 1 then
          throw s!"dyn_gemm_3x4x1_a1: expected 1 neMatmul (total=1), got {repr s}")
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e dyn-gemm: courtyard [12,96]@[96,4096] alpha=0.03125 compiles & validates on h17" (do
    let rawCourtyard := mkDynGemmOnnx 12 96 4096
      #[pbAttrFloat "alpha" 0.03125, pbAttrInt "transA" 0, pbAttrInt "transB" 0]
      (outName := "matmul")
    let chain ← compileOnnxBytes rawCourtyard { target := .h17 }
    if chain.stageHwx.size != 1 then
      throw s!"courtyard: expected 1 stage HWX, got {chain.stageHwx.size}"
    let some vh := chain.stageHwx[0]?
      | throw "courtyard: missing stageHwx[0]"
    let summ ← verifyHwxTasksSummary vh.hwx vh.info (requireKnownTask := true)
    if summ.neMatmul != 1 || summ.total != 1 then
      throw s!"courtyard: expected 1 neMatmul task (total=1), got {repr summ}"
    let surfs := vh.info.surfaces
    if surfs.size != 3 then
      throw s!"courtyard: expected 3 surfaces, got {surfs.size}"
    let sizes := surfs.map (fun s => s.sect.size)
    let dirs := surfs.map (fun s => s.direction)
    if sizes != #[2304, 786432, 98304] then
      throw s!"courtyard: expected surface sizes #[2304, 786432, 98304], got {repr sizes}"
    if dirs != #[.input, .input, .output] then
      throw s!"courtyard: expected surface dirs #[input, input, output], got {repr dirs}"
  ))

  tasks := tasks.push (fun () => checkErr "v3 e2e dyn-gemm neg: M=1 fails closed" (do
    let raw := mkDynGemmOnnx 1 8 16 #[pbAttrFloat "alpha" 1.0, pbAttrInt "transB" 0]
    compileOnnxBytes raw { target := .h17 }
  ) "unsupported dims")

  tasks := tasks.push (fun () => checkErr "v3 e2e dyn-gemm neg: K=1 fails closed" (do
    let raw := mkDynGemmOnnx 4 1 16 #[pbAttrFloat "alpha" 1.0, pbAttrInt "transB" 0]
    compileOnnxBytes raw { target := .h17 }
  ) "unsupported dims")

  tasks := tasks.push (fun () => checkErr "v3 e2e dyn-gemm neg: alpha=0.0 fails closed" (do
    let raw := mkDynGemmOnnx 4 8 16 #[pbAttrFloat "alpha" 0.0, pbAttrInt "transB" 0]
    compileOnnxBytes raw { target := .h17 }
  ) "unsupported alpha")

  tasks := tasks.push (fun () => checkErr "v3 e2e dyn-gemm neg: alpha=-0.0 fails closed" (do
    let raw := mkDynGemmOnnx 4 8 16 #[pbAttrFloat "alpha" (-0.0), pbAttrInt "transB" 0]
    compileOnnxBytes raw { target := .h17 }
  ) "unsupported alpha")

  tasks := tasks.push (fun () => checkErr "v3 e2e dyn-gemm neg: non-FP16-exact alpha=0.1 fails closed" (do
    let raw := mkDynGemmOnnx 4 8 16 #[pbAttrFloat "alpha" 0.1, pbAttrInt "transB" 0]
    compileOnnxBytes raw { target := .h17 }
  ) "unsupported alpha")

  tasks := tasks.push (fun () => checkErr "v3 e2e dyn-gemm neg: transA=1 fails closed" (do
    let raw := mkDynGemmOnnx 4 8 16 #[pbAttrFloat "alpha" 1.0, pbAttrInt "transA" 1, pbAttrInt "transB" 0]
    compileOnnxBytes raw { target := .h17 }
  ) "unsupported transA")

  tasks := tasks.push (fun () => checkErr "v3 e2e dyn-gemm neg: transB=1 with dynamic B fails closed" (do
    let raw := mkDynGemmOnnx 4 8 16 #[pbAttrFloat "alpha" 1.0, pbAttrInt "transB" 1]
    compileOnnxBytes raw { target := .h17 }
  ) "must be a static FP16 initializer")

  tasks := tasks.push (fun () => checkErr "v3 e2e dyn-gemm neg: beta=0.0 fails closed" (do
    let raw := mkDynGemmOnnx 4 8 16 #[pbAttrFloat "alpha" 1.0, pbAttrFloat "beta" 0.0, pbAttrInt "transB" 0]
    compileOnnxBytes raw { target := .h17 }
  ) "unsupported beta")

  tasks := tasks.push (fun () => checkErr "v3 e2e dyn-gemm neg: bias C present fails closed" (do
    let raw := mkDynGemmOnnx 4 8 16 #[pbAttrFloat "alpha" 1.0, pbAttrInt "transB" 0]
      (extraInputs := #[pbVITyped "c" #[4, 16] onnxFloat16])
      (nodeInputs := #["a", "b", "c"])
    compileOnnxBytes raw { target := .h17 }
  ) "does not support bias input C")

  tasks := tasks.push (fun () => checkErr "v3 e2e dyn-gemm neg: M=2049 fails closed" (do
    let raw := mkDynGemmOnnx 2049 8 16 #[pbAttrFloat "alpha" 1.0, pbAttrInt "transB" 0]
    compileOnnxBytes raw { target := .h17 }
  ) "unsupported dims")

  tasks := tasks.push (fun () => checkErr "v3 e2e dyn-gemm neg: K=32769 fails closed" (do
    let raw := mkDynGemmOnnx 4 32769 4 #[pbAttrFloat "alpha" 1.0, pbAttrInt "transB" 0]
    compileOnnxBytes raw { target := .h17 }
  ) "unsupported dims")

  runTasks parallel tasks

end E2ETests
