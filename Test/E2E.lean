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

Commit 1 anti-vacuity and numerical parity tests for `compileOnnxBytes` and `evalOnnxBytes`:
1. Real pinned `tests/models/relu_fp16.onnx` compiles cleanly on both `h16` and `h17`
   (including `--strip-height auto`, `--partition auto`, `--spatial-tile 2x2`).
2. `evalOnnxBytes` agrees bit-for-bit (`0 ULP`) with `runProgram` (`sim-hwx`) across all
   non-NaN FP16 edge values (negative, `-0.0`, `+0.0`, positive, subnormals, `-Inf`, `+Inf`),
   and `onnxFp16Relu` honestly preserves IEEE-754 `NaN`.
3. Fail-closed negative checks: unsupported ops (`Sigmoid`), subgraph attributes
   (`AttributeProto.g`), initializers, non-FP16 inputs, and empty protobufs are rejected.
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

private def checkReluModelBytes (label : String) (rawOnnx : ByteArray)
    (d : TensorDims) : Except String Unit := do
  let inSurf := mkSurfaceFromPattern d testFp16Values
  let inSurfs := #[inSurf]
  for tgt in #[Target.h16, Target.h17] do
    let opts : CompileOnnxOpts := { target := tgt }
    let chain ← compileOnnxBytes rawOnnx opts
    if !unifiedChainRequiresNonNaNInputs chain then
      throw s!"{label}/{tgt.name}: expected requires_non_nan_inputs=true for Relu"
    let some vh := chain.stageHwx[0]?
      | throw s!"{label}/{tgt.name}: expected stageHwx[0]"
    if chain.stageHwx.size != 1 then
      throw s!"{label}/{tgt.name}: expected 1 stage HWX, got {chain.stageHwx.size}"
    let _ ← verifyHwxTasksSummary vh.hwx vh.info (requireKnownTask := true)
    let wantSurfs ← evalOnnxBytes rawOnnx opts inSurfs
    if wantSurfs.size != 1 then
      throw s!"{label}/{tgt.name}: expected 1 output surface from evalOnnxBytes, got {wantSurfs.size}"
    let gotSurfs ← runProgram vh.hwx vh.info inSurfs
    if gotSurfs.size != 1 then
      throw s!"{label}/{tgt.name}: expected 1 output surface from runProgram, got {gotSurfs.size}"
    let want := wantSurfs[0]!
    let got := gotSurfs[0]!
    for hCh : ch in [:d.c] do
      for hR : r in [:d.h] do
        for hCol : col in [:d.w] do
          let wv := elem d want ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
          let gv := elem d got ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
          if gv != wv then
            throw s!"{label}/{tgt.name}: 0-ULP mismatch at ({ch},{r},{col}): got={repr gv} want={repr wv}"
          let inp := elem d inSurf ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
          match inp, wv with
          | some iv, some ov =>
            let expected := onnxFp16Relu iv
            if ov != expected then
              throw s!"{label}/{tgt.name}: evalOnnxBytes mismatch at ({ch},{r},{col}): in={repr iv} got={repr ov} want={repr expected}"
          | _, _ =>
            throw s!"{label}/{tgt.name}: missing active element at ({ch},{r},{col})"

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

  tasks := tasks.push (fun () => checkErr "v3 e2e neg: unsupported ONNX op (Sigmoid) fails closed" (do
    let raw := mkReluTestOnnx #[1, 16, 8, 8] "Sigmoid"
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
    let gSame := pbGraph "test_sub_same" #[pbVITyped "a" #[1, 8, 8, 8] onnxFloat16, pbVITyped "b" #[1, 8, 8, 8] onnxFloat16]
      #[pbVITyped "y" #[1, 8, 8, 8] onnxFloat16] #[] #[nd]
    let rawSame := pbWrapModel 17 gSame
    let gBcast := pbGraph "test_sub_bcast" #[pbVITyped "a" #[1, 8, 8, 8] onnxFloat16, pbVITyped "b" #[1, 8, 1, 1] onnxFloat16]
      #[pbVITyped "y" #[1, 8, 8, 8] onnxFloat16] #[] #[nd]
    let rawBcast := pbWrapModel 17 gBcast
    let valsWithNan := testFp16Values ++ #[0x7e00, 0xfe00]
    let sA := mkSurfaceFromPattern dA valsWithNan
    let sB := mkSurfaceFromPattern dA valsWithNan.reverse
    let sBcast := mkSurfaceFromPattern dB #[0x3c00, 0xbc00, 0x4000, 0x0000, 0x3800, 0xb800, 0x7e00, 0x4200]
    for tgt in #[Target.h16, Target.h17] do
      let opts : CompileOnnxOpts := { target := tgt }
      for (label, raw, ins) in #[("sub_same", rawSame, #[sA, sB]), ("sub_bcast", rawBcast, #[sA, sBcast])] do
        let chain ← compileOnnxBytes raw opts
        if unifiedChainRequiresNonNaNInputs chain then
          throw s!"{label}/{tgt.name}: expected requires_non_nan_inputs=false for pure Sub"
        let some vh := chain.stageHwx[0]? | throw s!"{label}/{tgt.name}: missing stageHwx[0]"
        let _ ← verifyHwxTasksSummary vh.hwx vh.info (requireKnownTask := true)
        let want ← evalOnnxBytes raw opts ins
        let got ← runProgram vh.hwx vh.info ins
        if got.size != 1 || want.size != 1 then
          throw s!"{label}/{tgt.name}: expected 1 output"
        for hCh : ch in [:dA.c] do
          for hR : r in [:dA.h] do
            for hCol : col in [:dA.w] do
              let wv := elem dA want[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
              let gv := elem dA got[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
              if gv != wv then
                throw s!"{label}/{tgt.name}: 0-ULP mismatch at ({ch},{r},{col}): got={repr gv} want={repr wv}"
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e: residual Relu+Sub (x - Relu(x)) compiles (h16/h17/strip/partition/tile) & matches evalOnnxBytes <-> runProgram (0 ULP)" (do
    let d : TensorDims := { c := 16, h := 8, w := 8 }
    let nRelu := pbNode "Relu" "relu0" #["x"] #["r"] #[]
    let nSub := pbNode "Sub" "sub0" #["x", "r"] #["y"] #[]
    let g := pbGraph "test_res_sub" #[pbVITyped "x" #[1, 16, 8, 8] onnxFloat16]
      #[pbVITyped "y" #[1, 16, 8, 8] onnxFloat16] #[] #[nRelu, nSub]
    let raw := pbWrapModel 17 g
    let sX := mkSurfaceFromPattern d testFp16Values
    for tgt in #[Target.h16, Target.h17] do
      let opts : CompileOnnxOpts := { target := tgt }
      let chain ← compileOnnxBytes raw opts
      if !unifiedChainRequiresNonNaNInputs chain then
        throw s!"res_sub/{tgt.name}: expected requires_non_nan_inputs=true when Relu is live"
      let some vh := chain.stageHwx[0]? | throw s!"res_sub/{tgt.name}: missing stageHwx[0]"
      let _ ← verifyHwxTasksSummary vh.hwx vh.info (requireKnownTask := true)
      let want ← evalOnnxBytes raw opts #[sX]
      let got ← runProgram vh.hwx vh.info #[sX]
      for hCh : ch in [:d.c] do
        for hR : r in [:d.h] do
          for hCol : col in [:d.w] do
            let wv := elem d want[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
            let gv := elem d got[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
            if gv != wv then
              throw s!"res_sub/{tgt.name}: 0-ULP mismatch at ({ch},{r},{col}): got={repr gv} want={repr wv}"
    let _ ← compileOnnxBytes raw { target := .h17, stripMode := .auto }
    let _ ← compileOnnxBytes raw { target := .h17, partitionMode := .auto }
    let _ ← compileOnnxBytes raw { target := .h17, spatialTileMode := .grid { gridH := 2, gridW := 2 } }
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e: Add (same-shape, broadcast, and residual Conv+Add) compiles & matches evalOnnxBytes <-> runProgram (0 ULP) on h16 & h17" (do
    let dA : TensorDims := { c := 4, h := 4, w := 8 }
    let dC : TensorDims := { c := 4, h := 1, w := 1 }
    let cases : Array (String × Array Int × TensorDims × Array UInt16 × Array UInt16) := #[
      ("same_shape", #[1, 4, 4, 8], dA, testFp16Values, testFp16Values.reverse),
      ("bcast_c",    #[1, 4, 1, 1], dC, testFp16Values, #[0x3c00, 0xbc00, 0x4000, 0x3800])
    ]
    for (label, bDims, dB, aPat, bPat) in cases do
      let nAdd := pbNode "Add" "add0" #["a", "b"] #["y"] #[]
      let g := pbGraph s!"test_add_{label}"
        #[pbVITyped "a" #[1, 4, 4, 8] onnxFloat16, pbVITyped "b" bDims onnxFloat16]
        #[pbVITyped "y" #[1, 4, 4, 8] onnxFloat16] #[] #[nAdd]
      let raw := pbWrapModel 17 g
      let ins := #[mkSurfaceFromPattern dA aPat, mkSurfaceFromPattern dB bPat]
      for tgt in #[Target.h16, Target.h17] do
        let opts : CompileOnnxOpts := { target := tgt }
        let chain ← compileOnnxBytes raw opts
        if unifiedChainRequiresNonNaNInputs chain then
          throw s!"add/{label}/{tgt.name}: expected requires_non_nan_inputs=false for pure Add"
        let some vh := chain.stageHwx[0]? | throw s!"add/{label}/{tgt.name}: missing stageHwx[0]"
        let _ ← verifyHwxTasksSummary vh.hwx vh.info (requireKnownTask := true)
        let want ← evalOnnxBytes raw opts ins
        let got ← runProgram vh.hwx vh.info ins
        for hCh : ch in [:dA.c] do
          for hR : r in [:dA.h] do
            for hCol : col in [:dA.w] do
              let wv := elem dA want[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
              let gv := elem dA got[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
              if gv != wv then
                throw s!"add/{label}/{tgt.name}: 0-ULP mismatch at ({ch},{r},{col}): got={repr gv} want={repr wv}"
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e: Clip (ReLU6 [0,6], general [-1.5,2.5], and fused Conv+ReLU6) compiles, fuses (0 neAct), & matches evalOnnxBytes <-> runProgram (0 ULP) on h16 & h17" (do
    let d : TensorDims := { c := 4, h := 4, w := 8 }
    let clipPat : Array UInt16 := #[0xc800, 0xbe00, 0xbc00, 0x8000, 0x0000, 0x3800, 0x3c00, 0x4200, 0x4600, 0x4800, 0x7bff, 0xfbff]
    let clipCases : Array (String × UInt16 × UInt16) := #[
      ("relu6",   0x0000, 0x4600),
      ("general", 0xbe00, 0x4100)
    ]
    for (label, loW, hiW) in clipCases do
      let tMin := pbTensorFp16Raw "c_min" #[] #[loW]
      let tMax := pbTensorFp16Raw "c_max" #[] #[hiW]
      let nClip := pbNode "Clip" "clip0" #["x", "c_min", "c_max"] #["y"] #[]
      let g := pbGraph s!"test_clip_{label}"
        #[pbVITyped "x" #[1, 4, 4, 8] onnxFloat16]
        #[pbVITyped "y" #[1, 4, 4, 8] onnxFloat16]
        #[tMin, tMax] #[nClip]
      let raw := pbWrapModel 17 g
      let sX := mkSurfaceFromPattern d clipPat
      for tgt in #[Target.h16, Target.h17] do
        let opts : CompileOnnxOpts := { target := tgt }
        let chain ← compileOnnxBytes raw opts
        if !unifiedChainRequiresNonNaNInputs chain then
          throw s!"clip/{label}/{tgt.name}: expected requires_non_nan_inputs=true"
        let some vh := chain.stageHwx[0]? | throw s!"clip/{label}/{tgt.name}: missing stageHwx[0]"
        let _ ← verifyHwxTasksSummary vh.hwx vh.info (requireKnownTask := true)
        let want ← evalOnnxBytes raw opts #[sX]
        let got ← runProgram vh.hwx vh.info #[sX]
        for hCh : ch in [:d.c] do
          for hR : r in [:d.h] do
            for hCol : col in [:d.w] do
              let wv := elem d want[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
              let gv := elem d got[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
              if gv != wv then
                throw s!"clip/{label}/{tgt.name}: 0-ULP mismatch at ({ch},{r},{col}): got={repr gv} want={repr wv}"
    -- Fused Conv 1x1 + Clip(0, 6) (ReLU6) must fold into 1 neConv and 0 neAct tasks
    let wWords : Array UInt16 := (List.range 16).toArray.map fun i => if i % 2 == 0 then 0x3800 else 0xb400
    let bWords : Array UInt16 := #[0x3c00, 0xbc00, 0x4400, 0x0000]
    let tW := pbTensorFp16Raw "w" #[4, 4, 1, 1] wWords
    let tB := pbTensorFp16Raw "b" #[4] bWords
    let tMin := pbTensorFp16Raw "c_min" #[] #[0x0000]
    let tMax := pbTensorFp16Raw "c_max" #[] #[0x4600]
    let nConv := pbNode "Conv" "conv0" #["x", "w", "b"] #["h"] #[pbAttrInts "kernel_shape" #[1, 1]]
    let nClip := pbNode "Clip" "relu6_0" #["h", "c_min", "c_max"] #["y"] #[]
    let gFused := pbGraph "test_conv_relu6"
      #[pbVITyped "x" #[1, 4, 4, 8] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 4, 8] onnxFloat16]
      #[tW, tB, tMin, tMax] #[nConv, nClip]
    let rawFused := pbWrapModel 17 gFused
    let sX := mkSurfaceFromPattern d #[0x3800, 0xb800, 0x4200, 0x4500, 0x0000, 0xbc00, 0x4000, 0x3400]
    for tgt in #[Target.h16, Target.h17] do
      let opts : CompileOnnxOpts := { target := tgt }
      let chain ← compileOnnxBytes rawFused opts
      let some vh := chain.stageHwx[0]? | throw s!"conv_relu6/{tgt.name}: missing stageHwx[0]"
      let summ ← verifyHwxTasksSummary vh.hwx vh.info (requireKnownTask := true)
      if summ.total != 1 || summ.neConv != 1 || summ.neAct != 0 then
        throw s!"conv_relu6/{tgt.name}: expected 1 fused neConv (0 neAct), got {repr summ}"
      let want ← evalOnnxBytes rawFused opts #[sX]
      let got ← runProgram vh.hwx vh.info #[sX]
      for hCh : ch in [:d.c] do
        for hR : r in [:d.h] do
          for hCol : col in [:d.w] do
            let wv := elem d want[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
            let gv := elem d got[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
            if gv != wv then
              throw s!"conv_relu6/{tgt.name}: 0-ULP mismatch at ({ch},{r},{col}): got={repr gv} want={repr wv}"
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e: dead Relu + live Sub compiles & matches evalOnnxBytes <-> runProgram (0 ULP) even on NaN inputs" (do
    let d : TensorDims := { c := 4, h := 4, w := 8 }
    let nDead := pbNode "Relu" "dead_relu" #["a"] #["unused"] #[]
    let nSub := pbNode "Sub" "sub0" #["a", "b"] #["y"] #[]
    let g := pbGraph "test_dead_relu_sub"
      #[pbVITyped "a" #[1, 4, 4, 8] onnxFloat16, pbVITyped "b" #[1, 4, 4, 8] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 4, 8] onnxFloat16] #[] #[nDead, nSub]
    let raw := pbWrapModel 17 g
    let sA := mkSurfaceFromPattern d (testFp16Values ++ #[0x7e00])
    let sB := mkSurfaceFromPattern d (testFp16Values.reverse ++ #[0xfe00])
    let opts : CompileOnnxOpts := { target := .h17 }
    let chain ← compileOnnxBytes raw opts
    let some vh := chain.stageHwx[0]? | throw "dead_relu_sub: missing stageHwx[0]"
    let want ← evalOnnxBytes raw opts #[sA, sB]
    let got ← runProgram vh.hwx vh.info #[sA, sB]
    for hCh : ch in [:d.c] do
      for hR : r in [:d.h] do
        for hCol : col in [:d.w] do
          let wv := elem d want[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
          let gv := elem d got[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
          if gv != wv then
            throw s!"dead_relu_sub: 0-ULP mismatch at ({ch},{r},{col}): got={repr gv} want={repr wv}"
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e spec: evalOnnxBytes supports FP16 initializers (raw_data & int32_data) and Conv (dense 3x3 + bias + SAME_UPPER + depthwise)" (do
    let dIn : TensorDims := { c := 2, h := 4, w := 4 }
    let dOut : TensorDims := { c := 2, h := 4, w := 4 }
    -- Weight [2, 2, 3, 3] with center taps = 1.0 (identity channels) and others = 0.0
    let mut wWords : Array UInt16 := Array.replicate (2 * 2 * 9) 0x0000
    wWords := wWords.set! ((0 * 2 + 0) * 9 + 4) 0x3c00
    wWords := wWords.set! ((1 * 2 + 1) * 9 + 4) 0x3c00
    let bWords : Array UInt16 := #[0x3c00, 0xbc00] -- +1.0, -1.0
    let wInit := ((((ProtoBuilder.empty.writeString 8 "w").writeInt64 2 onnxFloat16).writePackedInt64 1 #[2, 2, 3, 3]).writeBytes 9 (u16ArrayToBytes wWords))
    -- Encode bias using int32_data (field 5) to exercise the int32_data path too
    let bInit := ((((ProtoBuilder.empty.writeString 8 "b").writeInt64 2 onnxFloat16).writePackedInt64 1 #[2]).writePackedInt32 5 (bWords.map fun u => (u.toNat : Int)))
    let attrPads := pbAttrInts "pads" #[1, 1, 1, 1]
    let attrK := pbAttrInts "kernel_shape" #[3, 3]
    let attrS := pbAttrInts "strides" #[1, 1]
    let attrD := pbAttrInts "dilations" #[1, 1]
    let nd := pbNode "Conv" "conv0" #["x", "w", "b"] #["y"] #[attrPads, attrK, attrS, attrD]
    let g := pbGraph "test_conv_spec" #[pbVITyped "x" #[1, 2, 4, 4] onnxFloat16]
      #[pbVITyped "y" #[1, 2, 4, 4] onnxFloat16] #[wInit, bInit] #[nd]
    let raw := pbWrapModel 17 g
    let sX := mkSurfaceFromPattern dIn #[0x0000, 0x3c00, 0x4000, 0xbc00]
    let outs ← evalOnnxBytes raw { target := .h17 } #[sX]
    if outs.size != 1 then throw "expected 1 output for Conv spec"
    -- Identity 3x3 + bias [+1, -1]: check exact values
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
    let attrSame := pbAttrString "auto_pad" "SAME_UPPER"
    let ndSame := pbNode "Conv" "conv_same" #["x", "w", "b"] #["y"] #[attrSame]
    let gSame := pbGraph "test_conv_same" #[pbVITyped "x" #[1, 2, 4, 4] onnxFloat16]
      #[pbVITyped "y" #[1, 2, 4, 4] onnxFloat16] #[wInit, bInit] #[ndSame]
    let outsSame ← evalOnnxBytes (pbWrapModel 17 gSame) { target := .h17 } #[sX]
    if outsSame != outs then throw "Conv auto_pad=SAME_UPPER differed from pads=[1,1,1,1]"
    pure ()
  ))

  tasks := tasks.push (fun () => checkErr "v3 e2e neg: Conv with dilations=[2,2] fails closed in evalOnnxBytes" (do
    let wInit := ((((ProtoBuilder.empty.writeString 8 "w").writeInt64 2 onnxFloat16).writePackedInt64 1 #[2, 2, 3, 3]).writeBytes 9 (u16ArrayToBytes (Array.replicate 36 0x3c00)))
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
    let mut wDense : Array UInt16 := Array.mkEmpty (4 * 4 * 9)
    for idx in [:4 * 4 * 9] do
      wDense := wDense.push (wVals.getD ((idx * 7 + 3) % wVals.size) 0x0000)
    let bWords : Array UInt16 := #[0x3800, 0xb400, 0x3400, 0x0000]
    let wInit := ((((ProtoBuilder.empty.writeString 8 "w").writeInt64 2 onnxFloat16).writePackedInt64 1 #[4, 4, 3, 3]).writeBytes 9 (u16ArrayToBytes wDense))
    let bInit := ((((ProtoBuilder.empty.writeString 8 "b").writeInt64 2 onnxFloat16).writePackedInt64 1 #[4]).writeBytes 9 (u16ArrayToBytes bWords))
    let ndBias := pbNode "Conv" "conv_bias" #["x", "w", "b"] #["y"] #[pbAttrInts "pads" #[1, 1, 1, 1], pbAttrInts "kernel_shape" #[3, 3]]
    let rawBias := pbWrapModel 17 (pbGraph "test_conv_bias" #[pbVITyped "x" #[1, 4, 8, 8] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 8, 8] onnxFloat16] #[wInit, bInit] #[ndBias])
    let ndNoBias := pbNode "Conv" "conv_nobias" #["x", "w"] #["y"] #[pbAttrString "auto_pad" "SAME_UPPER"]
    let rawNoBias := pbWrapModel 17 (pbGraph "test_conv_nobias" #[pbVITyped "x" #[1, 4, 8, 8] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 8, 8] onnxFloat16] #[wInit] #[ndNoBias])
    -- Depthwise 3x3 (group = 4, W = [4, 1, 3, 3])
    let mut wDw : Array UInt16 := Array.mkEmpty (4 * 1 * 9)
    for idx in [:4 * 9] do
      wDw := wDw.push (wVals.getD ((idx * 5 + 1) % wVals.size) 0x0000)
    let wDwInit := ((((ProtoBuilder.empty.writeString 8 "wdw").writeInt64 2 onnxFloat16).writePackedInt64 1 #[4, 1, 3, 3]).writeBytes 9 (u16ArrayToBytes wDw))
    let ndDw := pbNode "Conv" "conv_dw" #["x", "wdw", "b"] #["y"] #[pbAttrInts "pads" #[1, 1, 1, 1], pbAttrInt "group" 4]
    let rawDw := pbWrapModel 17 (pbGraph "test_conv_dw" #[pbVITyped "x" #[1, 4, 8, 8] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 8, 8] onnxFloat16] #[wDwInit, bInit] #[ndDw])
    let sX := mkSurfaceFromPattern dIn #[0x0000, 0x3c00, 0xbc00, 0x3800, 0xb800, 0x4000, 0xc000, 0x3400]
    for tgt in #[Target.h16, Target.h17] do
      let opts : CompileOnnxOpts := { target := tgt }
      for (label, raw) in #[("conv_bias", rawBias), ("conv_nobias", rawNoBias), ("conv_dw", rawDw)] do
        let chain ← compileOnnxBytes raw opts
        if !unifiedChainRequiresNonNaNInputs chain then
          throw s!"{label}/{tgt.name}: expected requires_non_nan_inputs=true for Conv"
        let some vh := chain.stageHwx[0]? | throw s!"{label}/{tgt.name}: missing stageHwx[0]"
        let _ ← verifyHwxTasksSummary vh.hwx vh.info (requireKnownTask := true)
        let want ← evalOnnxBytes raw opts #[sX]
        let got ← runProgram vh.hwx vh.info #[sX]
        if got.size != 1 || want.size != 1 then
          throw s!"{label}/{tgt.name}: expected 1 output"
        for hCh : ch in [:dOut.c] do
          for hR : r in [:dOut.h] do
            for hCol : col in [:dOut.w] do
              let wv := elem dOut want[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
              let gv := elem dOut got[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
              if gv != wv then
                throw s!"{label}/{tgt.name}: 0-ULP mismatch at ({ch},{r},{col}): got={repr gv} want={repr wv}"
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e: mini-DnCNN residual block (Conv -> Relu -> Conv -> Sub) compiles (h16/h17/strip/partition/tile) & matches evalOnnxBytes <-> runProgram (0 ULP)" (do
    let d : TensorDims := { c := 4, h := 8, w := 8 }
    let wVals : Array UInt16 := #[0x3000, 0xb000, 0x3400, 0xb400, 0x2c00, 0xac00, 0x0000]
    let mut w1 : Array UInt16 := Array.mkEmpty (8 * 4 * 9)
    for idx in [:8 * 4 * 9] do w1 := w1.push (wVals.getD ((idx * 3 + 1) % wVals.size) 0x0000)
    let mut w2 : Array UInt16 := Array.mkEmpty (4 * 8 * 9)
    for idx in [:4 * 8 * 9] do w2 := w2.push (wVals.getD ((idx * 5 + 2) % wVals.size) 0x0000)
    let b1 : Array UInt16 := #[0x3000, 0xb000, 0x3400, 0x0000, 0x2c00, 0xac00, 0x3000, 0xb400]
    let b2 : Array UInt16 := #[0x2c00, 0xac00, 0x3000, 0x0000]
    let mkInit (nm : String) (sh : Array Int) (ws : Array UInt16) : ProtoBuilder :=
      ((((ProtoBuilder.empty.writeString 8 nm).writeInt64 2 onnxFloat16).writePackedInt64 1 sh).writeBytes 9 (u16ArrayToBytes ws))
    let inits := #[
      mkInit "w1" #[8, 4, 3, 3] w1,
      mkInit "b1" #[8] b1,
      mkInit "w2" #[4, 8, 3, 3] w2,
      mkInit "b2" #[4] b2
    ]
    let pad1 := #[pbAttrInts "pads" #[1, 1, 1, 1], pbAttrInts "kernel_shape" #[3, 3]]
    let n1 := pbNode "Conv" "conv1" #["x", "w1", "b1"] #["h1"] pad1
    let n2 := pbNode "Relu" "relu1" #["h1"] #["r1"] #[]
    let n3 := pbNode "Conv" "conv2" #["r1", "w2", "b2"] #["noise"] pad1
    let n4 := pbNode "Sub" "res_sub" #["x", "noise"] #["y"] #[]
    let g := pbGraph "mini_dncnn" #[pbVITyped "x" #[1, 4, 8, 8] onnxFloat16]
      #[pbVITyped "y" #[1, 4, 8, 8] onnxFloat16] inits #[n1, n2, n3, n4]
    let raw := pbWrapModel 17 g
    let sX := mkSurfaceFromPattern d #[0x3800, 0xb800, 0x3c00, 0xbc00, 0x3400, 0x0000, 0x4000]
    for tgt in #[Target.h16, Target.h17] do
      let opts : CompileOnnxOpts := { target := tgt }
      let chain ← compileOnnxBytes raw opts
      if !unifiedChainRequiresNonNaNInputs chain then
        throw s!"mini_dncnn/{tgt.name}: expected requires_non_nan_inputs=true"
      let some vh := chain.stageHwx[0]? | throw s!"mini_dncnn/{tgt.name}: missing stageHwx[0]"
      let _ ← verifyHwxTasksSummary vh.hwx vh.info (requireKnownTask := true)
      let want ← evalOnnxBytes raw opts #[sX]
      let got ← runProgram vh.hwx vh.info #[sX]
      for hCh : ch in [:d.c] do
        for hR : r in [:d.h] do
          for hCol : col in [:d.w] do
            let wv := elem d want[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
            let gv := elem d got[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
            if gv != wv then
              throw s!"mini_dncnn/{tgt.name}: 0-ULP mismatch at ({ch},{r},{col}): got={repr gv} want={repr wv}"
    let _ ← compileOnnxBytes raw { target := .h17, stripMode := .auto }
    let _ ← compileOnnxBytes raw { target := .h17, partitionMode := .auto }
    let _ ← compileOnnxBytes raw { target := .h17, spatialTileMode := .grid { gridH := 2, gridW := 2 } }
    pure ()
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e: pinned tests/models/dncnn20_fp16.onnx (20 Conv 3x3 + 19 Relu + Sub) compiles, verifies, and runs identically (0 ULP) on h16 & h17" (do
    let d : TensorDims := { c := 3, h := 32, w := 32 }
    let sX := mkSurfaceFromPattern d #[0x3800, 0xb800, 0x3c00, 0xbc00, 0x3400, 0x0000, 0x3600, 0xb400]
    let chain16 ← compileOnnxBytes dncnnBytes { target := .h16 }
    let chain17 ← compileOnnxBytes dncnnBytes { target := .h17 }
    if !unifiedChainRequiresNonNaNInputs chain16 || !unifiedChainRequiresNonNaNInputs chain17 then
      throw "dncnn20: expected requires_non_nan_inputs=true on h16 & h17"
    let some vh16 := chain16.stageHwx[0]? | throw "dncnn20/h16: missing stageHwx[0]"
    let some vh17 := chain17.stageHwx[0]? | throw "dncnn20/h17: missing stageHwx[0]"
    let s16 ← verifyHwxTasksSummary vh16.hwx vh16.info (requireKnownTask := true)
    let s17 ← verifyHwxTasksSummary vh17.hwx vh17.info (requireKnownTask := true)
    -- Conv+ReLU fusion collapses 20 Conv + 19 Relu + 1 Sub (40 tasks) into 20 Conv + 0 NeAct + 1 PE (21 tasks).
    if s16.total != 21 || s16.neConv != 20 || s16.neAct != 0 || s16.peOp != 1 then
      throw s!"dncnn20/h16: expected 21 fused tasks (20 neConv, 0 neAct, 1 peOp), got {repr s16}"
    if s17.total != 21 || s17.neConv != 20 || s17.neAct != 0 || s17.peOp != 1 then
      throw s!"dncnn20/h17: expected 21 fused tasks (20 neConv, 0 neAct, 1 peOp), got {repr s17}"
    let got16 ← runProgram vh16.hwx vh16.info #[sX]
    let got17 ← runProgram vh17.hwx vh17.info #[sX]
    if got16.size != 1 || got17.size != 1 then
      throw "dncnn20: expected 1 output from runProgram"
    -- Non-vacuity & cross-target bit-exact parity: residual branch alters >=1000 elements,
    -- all outputs are finite non-NaN, and h16/h17 sealed HWX agree 0-ULP everywhere.
    let mut changed : Nat := 0
    for hCh : ch in [:d.c] do
      for hR : r in [:d.h] do
        for hCol : col in [:d.w] do
          let g16 := elem d got16[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
          let g17 := elem d got17[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
          if g16 != g17 then
            throw s!"dncnn20: h16 vs h17 mismatch at ({ch},{r},{col}): h16={repr g16} h17={repr g17}"
          match g17 with
          | none => throw s!"dncnn20: missing output element at ({ch},{r},{col})"
          | some v =>
            if !f16IsFinite v then
              throw s!"dncnn20: non-finite output {repr v} at ({ch},{r},{col})"
            if g17 != elem d sX ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩ then
              changed := changed + 1
    if changed < 1000 then
      throw s!"dncnn20: expected residual branch to alter >=1000 elements, only {changed} changed"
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

  tasks := tasks.push (fun () => checkOk "v3 e2e: GlobalAveragePool ([1,4,4,8], MobileNetV2 [1,16,7,7], wide-ch split [1,400,4,4], and Conv+ReLU6->GAP)" (do
    let checkGap (name : String) (c h w : Nat) (expectNonNaN : Bool) : Except String Unit := do
      let inDims : Array Int := #[1, c, h, w]
      let outDims : Array Int := #[1, c, 1, 1]
      let g := pbGraph name #[pbVITyped "x" inDims onnxFloat16] #[pbVITyped "y" outDims onnxFloat16] #[]
        #[pbNode "GlobalAveragePool" "gap0" #["x"] #["y"] #[]]
      let raw := pbWrapModel 17 g
      let inD : TensorDims := { c := c, h := h, w := w }
      let outD : TensorDims := { c := c, h := 1, w := 1 }
      let xSurf := mkSurfaceFromPattern inD #[0x3c00, 0xbc00, 0x4000, 0x3800, 0x4400, 0xb800, 0x4200, 0x0000]
      for tgt in #[Target.h16, Target.h17] do
        let opts : CompileOnnxOpts := { target := tgt }
        let chain ← compileOnnxBytes raw opts
        if unifiedChainRequiresNonNaNInputs chain != expectNonNaN then
          throw s!"{name} ({tgt.name}): expected requires_non_nan_inputs={expectNonNaN}, got {unifiedChainRequiresNonNaNInputs chain}"
        let some vh := chain.stageHwx[0]? | throw s!"{name} ({tgt.name}): missing stageHwx[0]"
        let _ ← verifyHwxTasksSummary vh.hwx vh.info (requireKnownTask := true)
        let refOuts ← evalOnnxBytes raw opts #[xSurf]
        let simOuts ← runProgram vh.hwx vh.info #[xSurf]
        if refOuts.size != 1 || simOuts.size != 1 then
          throw s!"{name} ({tgt.name}): expected 1 output"
        for hCh : ch in [:outD.c] do
          for hR : r in [:outD.h] do
            for hCol : col in [:outD.w] do
              let wv := elem outD refOuts[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
              let gv := elem outD simOuts[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
              if gv != wv then
                throw s!"{name} ({tgt.name}): 0-ULP mismatch at ({ch},{r},{col}): got={repr gv} want={repr wv}"
    checkGap "gap_4x4x8" 4 4 8 false
    checkGap "gap_16x7x7" 16 7 7 false
    checkGap "gap_400x4x4_split" 400 4 4 true
    -- Conv1x1 + ReLU6 -> GlobalAveragePool (MobileNetV2 tail pattern)
    let inDims : Array Int := #[1, 4, 7, 7]
    let outDims : Array Int := #[1, 8, 1, 1]
    let wWords : Array UInt16 := Array.ofFn (n := 8 * 4) fun i =>
      if i.val % 3 == 0 then 0x3800 else if i.val % 3 == 1 then 0xb400 else 0x3400
    let bWords : Array UInt16 := Array.replicate 8 0x3000
    let gComb := pbGraph "conv_relu6_gap"
      #[pbVITyped "x" inDims onnxFloat16]
      #[pbVITyped "y" outDims onnxFloat16]
      #[pbTensorFp16Raw "w" #[8, 4, 1, 1] wWords,
        pbTensorFp16Raw "b" #[8] bWords,
        pbTensorFp16Raw "c0" #[] #[0x0000],
        pbTensorFp16Raw "c6" #[] #[0x4600]]
      #[pbNode "Conv" "conv0" #["x", "w", "b"] #["h0"] #[pbAttrInts "kernel_shape" #[1, 1]],
        pbNode "Clip" "clip0" #["h0", "c0", "c6"] #["h1"] #[],
        pbNode "GlobalAveragePool" "gap0" #["h1"] #["y"] #[]]
    let rawComb := pbWrapModel 17 gComb
    let xSurf := mkSurfaceFromPattern { c := 4, h := 7, w := 7 } #[0x3c00, 0xbc00, 0x4000, 0x3800, 0x4200]
    let outD : TensorDims := { c := 8, h := 1, w := 1 }
    for tgt in #[Target.h16, Target.h17] do
      let opts : CompileOnnxOpts := { target := tgt }
      let chain ← compileOnnxBytes rawComb opts
      let some vh := chain.stageHwx[0]? | throw s!"conv_relu6_gap ({tgt.name}): missing stageHwx[0]"
      let _ ← verifyHwxTasksSummary vh.hwx vh.info (requireKnownTask := true)
      let refOuts ← evalOnnxBytes rawComb opts #[xSurf]
      let simOuts ← runProgram vh.hwx vh.info #[xSurf]
      if refOuts.size != 1 || simOuts.size != 1 then
        throw s!"conv_relu6_gap ({tgt.name}): expected 1 output"
      for hCh : ch in [:outD.c] do
        for hR : r in [:outD.h] do
          for hCol : col in [:outD.w] do
            let wv := elem outD refOuts[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
            let gv := elem outD simOuts[0]! ⟨ch, hCh.2.1⟩ ⟨r, hR.2.1⟩ ⟨col, hCol.2.1⟩
            if gv != wv then
              throw s!"conv_relu6_gap ({tgt.name}): 0-ULP mismatch at ({ch},{r},{col}): got={repr gv} want={repr wv}"
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e: Flatten (GAP->Flatten default/axis=-3, Conv+ReLU6->GAP->Flatten)" (do
    let checkGapFlat (name : String) (c h w : Nat) (attrs : Array ProtoBuilder) : Except String Unit := do
      let g := pbGraph name
        #[pbVITyped "x" #[1, c, h, w] onnxFloat16]
        #[pbVITyped "y" #[1, c] onnxFloat16]
        #[]
        #[pbNode "GlobalAveragePool" "gap0" #["x"] #["g0"] #[],
          pbNode "Flatten" "flat0" #["g0"] #["y"] attrs]
      let raw := pbWrapModel 17 g
      let inD : TensorDims := { c := c, h := h, w := w }
      let outD : TensorDims := { c := c, h := 1, w := 1 }
      let xSurf := mkSurfaceFromPattern inD #[0x3c00, 0xbc00, 0x4000, 0x3800, 0x4400, 0xb800, 0x4200, 0x0000]
      for tgt in #[Target.h16, Target.h17] do
        let opts : CompileOnnxOpts := { target := tgt }
        let chain ← compileOnnxBytes raw opts
        if unifiedChainRequiresNonNaNInputs chain then
          throw s!"{name} ({tgt.name}): pure PE GAP->Flatten should not require non-NaN inputs"
        let some vh := chain.stageHwx[0]? | throw s!"{name} ({tgt.name}): missing stageHwx[0]"
        let _ ← verifyHwxTasksSummary vh.hwx vh.info (requireKnownTask := true)
        let refOuts ← evalOnnxBytes raw opts #[xSurf]
        let simOuts ← runProgram vh.hwx vh.info #[xSurf]
        if refOuts.size != 1 || simOuts.size != 1 then
          throw s!"{name} ({tgt.name}): expected 1 output"
        for hCh : ch in [:outD.c] do
          let wv := elem outD refOuts[0]! ⟨ch, hCh.2.1⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
          let gv := elem outD simOuts[0]! ⟨ch, hCh.2.1⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
          if gv != wv then
            throw s!"{name} ({tgt.name}): 0-ULP mismatch at ch={ch}: got={repr gv} want={repr wv}"
    checkGapFlat "gap_flat_default" 16 7 7 #[]
    checkGapFlat "gap_flat_axis1" 8 4 4 #[pbAttrInt "axis" 1]
    checkGapFlat "gap_flat_axis_neg3" 8 4 4 #[pbAttrInt "axis" (-3)]
    -- Conv1x1+ReLU6 -> GlobalAveragePool -> Flatten (MobileNetV2 classifier head input)
    let wWords : Array UInt16 := Array.ofFn (n := 16 * 4) fun i =>
      if i.val % 3 == 0 then 0x3800 else if i.val % 3 == 1 then 0xb400 else 0x3400
    let bWords : Array UInt16 := Array.replicate 16 0x3000
    let gHead := pbGraph "conv_relu6_gap_flat"
      #[pbVITyped "x" #[1, 4, 7, 7] onnxFloat16]
      #[pbVITyped "y" #[1, 16] onnxFloat16]
      #[pbTensorFp16Raw "w" #[16, 4, 1, 1] wWords,
        pbTensorFp16Raw "b" #[16] bWords,
        pbTensorFp16Raw "c0" #[] #[0x0000],
        pbTensorFp16Raw "c6" #[] #[0x4600]]
      #[pbNode "Conv" "conv0" #["x", "w", "b"] #["h0"] #[pbAttrInts "kernel_shape" #[1, 1]],
        pbNode "Clip" "clip0" #["h0", "c0", "c6"] #["h1"] #[],
        pbNode "GlobalAveragePool" "gap0" #["h1"] #["h2"] #[],
        pbNode "Flatten" "flat0" #["h2"] #["y"] #[pbAttrInt "axis" 1]]
    let rawHead := pbWrapModel 17 gHead
    let xSurf := mkSurfaceFromPattern { c := 4, h := 7, w := 7 } #[0x3c00, 0xbc00, 0x4000, 0x3800, 0x4200]
    let outD : TensorDims := { c := 16, h := 1, w := 1 }
    for tgt in #[Target.h16, Target.h17] do
      let opts : CompileOnnxOpts := { target := tgt }
      let chain ← compileOnnxBytes rawHead opts
      let some vh := chain.stageHwx[0]? | throw s!"conv_relu6_gap_flat ({tgt.name}): missing stageHwx[0]"
      let _ ← verifyHwxTasksSummary vh.hwx vh.info (requireKnownTask := true)
      let refOuts ← evalOnnxBytes rawHead opts #[xSurf]
      let simOuts ← runProgram vh.hwx vh.info #[xSurf]
      if refOuts.size != 1 || simOuts.size != 1 then
        throw s!"conv_relu6_gap_flat ({tgt.name}): expected 1 output"
      for hCh : ch in [:outD.c] do
        let wv := elem outD refOuts[0]! ⟨ch, hCh.2.1⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
        let gv := elem outD simOuts[0]! ⟨ch, hCh.2.1⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
        if gv != wv then
          throw s!"conv_relu6_gap_flat ({tgt.name}): 0-ULP mismatch at ch={ch}: got={repr gv} want={repr wv}"
    -- Negative: invalid axis=2 rejected
    let gBad := pbGraph "gap_flat_bad_axis"
      #[pbVITyped "x" #[1, 4, 4, 4] onnxFloat16]
      #[pbVITyped "y" #[4, 1] onnxFloat16]
      #[]
      #[pbNode "GlobalAveragePool" "gap0" #["x"] #["g0"] #[],
        pbNode "Flatten" "flat0" #["g0"] #["y"] #[pbAttrInt "axis" 2]]
    match compileOnnxBytes (pbWrapModel 17 gBad) {} with
    | .ok _ => throw "expected Flatten(axis=2) on [1,4,1,1] to be rejected"
    | .error _ => pure ()
  ))

  tasks := tasks.push (fun () => checkOk "v3 e2e: Gemm (bias, nobias, MobileNetV2 head Conv1x1+ReLU6->GAP->Flatten->Gemm)" (do
    let checkGemm (label : String) (cin cout : Nat) (hasBias : Bool) : Except String Unit := do
      let wWords : Array UInt16 := Array.ofFn (n := cout * cin) fun i =>
        if i.val % 4 == 0 then 0x3800 else if i.val % 4 == 1 then 0xb400 else if i.val % 4 == 2 then 0x3400 else 0x3000
      let bWords : Array UInt16 := Array.ofFn (n := cout) fun i =>
        if i.val % 2 == 0 then 0x3400 else 0xb000
      let inits := if hasBias then
          #[pbTensorFp16Raw "w" #[cout, cin] wWords, pbTensorFp16Raw "b" #[cout] bWords]
        else
          #[pbTensorFp16Raw "w" #[cout, cin] wWords]
      let ins := if hasBias then #["x", "w", "b"] else #["x", "w"]
      let attrs := #[pbAttrFloat "alpha" 1.0, pbAttrFloat "beta" 1.0, pbAttrInt "transB" 1]
      let g := pbGraph label
        #[pbVITyped "x" #[1, cin] onnxFloat16]
        #[pbVITyped "y" #[1, cout] onnxFloat16]
        inits
        #[pbNode "Gemm" "gemm0" ins #["y"] attrs]
      let raw := pbWrapModel 17 g
      let inD : TensorDims := { c := cin, h := 1, w := 1 }
      let outD : TensorDims := { c := cout, h := 1, w := 1 }
      let xSurf := mkSurfaceFromPattern inD #[0x3c00, 0xbc00, 0x4000, 0x3800, 0x4200, 0xb800]
      for tgt in #[Target.h16, Target.h17] do
        let opts : CompileOnnxOpts := { target := tgt }
        let chain ← compileOnnxBytes raw opts
        let some vh := chain.stageHwx[0]? | throw s!"{label} ({tgt.name}): missing stageHwx[0]"
        let _ ← verifyHwxTasksSummary vh.hwx vh.info (requireKnownTask := true)
        let refOuts ← evalOnnxBytes raw opts #[xSurf]
        let simOuts ← runProgram vh.hwx vh.info #[xSurf]
        if refOuts.size != 1 || simOuts.size != 1 then
          throw s!"{label} ({tgt.name}): expected 1 output"
        for hCh : ch in [:outD.c] do
          let wv := elem outD refOuts[0]! ⟨ch, hCh.2.1⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
          let gv := elem outD simOuts[0]! ⟨ch, hCh.2.1⟩ ⟨0, Nat.zero_lt_one⟩ ⟨0, Nat.zero_lt_one⟩
          if gv != wv then
            throw s!"{label} ({tgt.name}): 0-ULP mismatch at ch={ch}: got={repr gv} want={repr wv}"
    checkGemm "gemm_bias" 16 8 true
    checkGemm "gemm_nobias" 16 8 false
    -- Full MobileNetV2 classifier head: Conv1x1+ReLU6 -> GAP -> Flatten -> Gemm
    let cwWords : Array UInt16 := Array.ofFn (n := 16 * 4) fun i =>
      if i.val % 3 == 0 then 0x3800 else if i.val % 3 == 1 then 0xb400 else 0x3400
    let cbWords : Array UInt16 := Array.replicate 16 0x3000
    let gwWords : Array UInt16 := Array.ofFn (n := 10 * 16) fun i =>
      if i.val % 3 == 0 then 0x3400 else if i.val % 3 == 1 then 0xb000 else 0x3000
    let gbWords : Array UInt16 := Array.replicate 10 0x2c00
    let gHead := pbGraph "mbv2_head"
      #[pbVITyped "x" #[1, 4, 7, 7] onnxFloat16]
      #[pbVITyped "y" #[1, 10] onnxFloat16]
      #[pbTensorFp16Raw "cw" #[16, 4, 1, 1] cwWords,
        pbTensorFp16Raw "cb" #[16] cbWords,
        pbTensorFp16Raw "c0" #[] #[0x0000],
        pbTensorFp16Raw "c6" #[] #[0x4600],
        pbTensorFp16Raw "gw" #[10, 16] gwWords,
        pbTensorFp16Raw "gb" #[10] gbWords]
      #[pbNode "Conv" "conv0" #["x", "cw", "cb"] #["h0"] #[pbAttrInts "kernel_shape" #[1, 1]],
        pbNode "Clip" "clip0" #["h0", "c0", "c6"] #["h1"] #[],
        pbNode "GlobalAveragePool" "gap0" #["h1"] #["h2"] #[],
        pbNode "Flatten" "flat0" #["h2"] #["h3"] #[pbAttrInt "axis" 1],
        pbNode "Gemm" "gemm0" #["h3", "gw", "gb"] #["y"] #[pbAttrFloat "alpha" 1.0, pbAttrFloat "beta" 1.0, pbAttrInt "transB" 1]]
    let rawHead := pbWrapModel 17 gHead
    let xSurf := mkSurfaceFromPattern { c := 4, h := 7, w := 7 } #[0x3c00, 0xbc00, 0x4000, 0x3800, 0x4200]
    let outD : TensorDims := { c := 10, h := 1, w := 1 }
    for tgt in #[Target.h16, Target.h17] do
      let opts : CompileOnnxOpts := { target := tgt }
      let chain ← compileOnnxBytes rawHead opts
      let some vh := chain.stageHwx[0]? | throw s!"mbv2_head ({tgt.name}): missing stageHwx[0]"
      let _ ← verifyHwxTasksSummary vh.hwx vh.info (requireKnownTask := true)
      let refOuts ← evalOnnxBytes rawHead opts #[xSurf]
      let simOuts ← runProgram vh.hwx vh.info #[xSurf]
      if refOuts.size != 1 || simOuts.size != 1 then
        throw s!"mbv2_head ({tgt.name}): expected 1 output"
      for hCh : ch in [:outD.c] do
        let wv := elem outD refOuts[0]! ⟨ch, hCh.2.1⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
        let gv := elem outD simOuts[0]! ⟨ch, hCh.2.1⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
        if gv != wv then
          throw s!"mbv2_head ({tgt.name}): 0-ULP mismatch at ch={ch}: got={repr gv} want={repr wv}"
    -- Negative checks: transB=0, alpha=2.0, transA=1 rejected
    let wBad : Array UInt16 := Array.replicate (8 * 4) 0x3800
    for (badName, badAttrs) in #[
      ("transB0", #[pbAttrInt "transB" 0]),
      ("alpha2", #[pbAttrFloat "alpha" 2.0, pbAttrInt "transB" 1]),
      ("transA1", #[pbAttrInt "transA" 1, pbAttrInt "transB" 1])
    ] do
      let gBad := pbGraph badName
        #[pbVITyped "x" #[1, 4] onnxFloat16]
        #[pbVITyped "y" #[1, 8] onnxFloat16]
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
    let chain16 ← compileOnnxBytes mbv2Bytes { target := .h16 }
    let chain17 ← compileOnnxBytes mbv2Bytes { target := .h17 }
    if !unifiedChainRequiresNonNaNInputs chain16 || !unifiedChainRequiresNonNaNInputs chain17 then
      throw "mobilenetv2_compact: expected requires_non_nan_inputs=true on h16 & h17"
    let some vh16 := chain16.stageHwx[0]? | throw "mobilenetv2_compact/h16: missing stageHwx[0]"
    let some vh17 := chain17.stageHwx[0]? | throw "mobilenetv2_compact/h17: missing stageHwx[0]"
    let s16 ← verifyHwxTasksSummary vh16.hwx vh16.info (requireKnownTask := true)
    let s17 ← verifyHwxTasksSummary vh17.hwx vh17.info (requireKnownTask := true)
    if s16.total == 0 || s17.total == 0 then
      throw s!"mobilenetv2_compact: expected non-empty task streams, got h16={repr s16} h17={repr s17}"
    let got16 ← runProgram vh16.hwx vh16.info #[xSurf]
    let got17 ← runProgram vh17.hwx vh17.info #[xSurf]
    if got16.size != 1 || got17.size != 1 then
      throw "mobilenetv2_compact: expected 1 output from runProgram"
    let mut nonZero : Nat := 0
    for hCh : ch in [:outD.c] do
      let g16 := elem outD got16[0]! ⟨ch, hCh.2.1⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
      let g17 := elem outD got17[0]! ⟨ch, hCh.2.1⟩ ⟨0, by decide⟩ ⟨0, by decide⟩
      if g16 != g17 then
        throw s!"mobilenetv2_compact: h16 vs h17 mismatch at ch={ch}: h16={repr g16} h17={repr g17}"
      match g17 with
      | none => throw s!"mobilenetv2_compact: missing output element at ch={ch}"
      | some v =>
        if !f16IsFinite v then
          throw s!"mobilenetv2_compact: non-finite output {repr v} at ch={ch}"
        if (v &&& 0x7fff) != 0 then
          nonZero := nonZero + 1
    if nonZero == 0 then
      throw "mobilenetv2_compact: expected non-zero logits"
  ))

  runTasks parallel tasks

end E2ETests
