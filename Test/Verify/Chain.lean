module

public import Test.Harness
import Vane.UnifiedChain
import Vane.Spec.FrozenVerifyChain

open Vane.Binary
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.TaskStream
open Vane.Pe
open Vane.Lut
open Vane.View
open Vane.IR
open Vane.Ane
open Vane.Backend.SyncAndEmit
open Vane.Backend.Partition
open Vane.VerifyChain
open Vane.UnifiedChain
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine
open Vane.Spec.MachineMicroOp

/-!
# Formal Multi-Stage Chain Verification Tests (`Vane.VerifyChain`)

Positive tests covering monolithic, 2-stage sequential, 3-stage residual/skip-connection
(consuming stage 0 + stage 1 + graph input), multi-output, and auto-partitioned chains;
plus exhaustive negative tamper tests rejecting gaps, overlaps, non-zero start, incomplete end,
cyclic/forward stage refs, OOB indices, mismatched `ValueId`/shape, corrupted `part.outputs`,
and tampered stage HWX bytes.
-/

namespace VerifyChainTests

private def mkTy (c h w : Nat) : TensorType :=
  { shape := #[1, c, h, w], dtype := .fp16 }

private def mkConvWeights (cout cin : Nat) (seed : Nat) : ByteArray := Id.run do
  let n := cout * cin
  let mut bs := ByteArray.emptyWithCapacity (2 * n)
  let vals : Array UInt16 := #[0x3400, 0xb400, 0x3000, 0xb000, 0x3800, 0xb800, 0x2c00, 0xac00]
  for i in [:n] do
    let w := vals.getD ((i * 5 + seed) % vals.size) 0x3400
    bs := pushU16LE bs w
  return bs

private def expectReject (label : String) (expectedSubstr : String)
    (prog : AneProgram) (part : PartitionedProgram) :
    Except String Unit :=
  match verifyAndSealChain prog part with
  | .ok _ => .error s!"{label}: expected verifyAndSealChain to reject tampered chain, but it succeeded"
  | .error msg =>
    if !expectedSubstr.isEmpty && (msg.splitOn expectedSubstr).length > 1 then
      .ok ()
    else
      .error s!"{label}: rejected with unexpected error {repr msg} (expected substring {repr expectedSubstr})"

private def checkBundledConstantsChain : Except String Unit := do
  let tyIn := mkTy 4 7 8
  let tyOut := mkTy 4 8 8
  let tyC := mkTy 4 1 1
  let tyCls := mkTy 4 1 8
  let gammaWords : Array UInt16 := #[0x150a, 0x7a1a, 0x3c00, 0x8000] -- small, 50000.0, 1.0, -0.0
  let betaWords : Array UInt16 := #[0x950a, 0x3800, 0xfc00, 0x0001]  -- small, 0.5, -inf, subnormal
  let clsWords : Array UInt16 := Array.ofFn (n := 4 * 8) fun i =>
    let pal : Array UInt16 := #[0x150a, 0x3c00, 0xbc00, 0x7a1a, 0x3800, 0x0000, 0x0001, 0x950a]
    pal.getD (i.val % pal.size) 0x3c00
  let catShs : Array Shape4D := #[{ n := 1, c := 4, h := 1, w := 8 }, { n := 1, c := 4, h := 7, w := 8 }]
  let catPlan ← planConcat catShs 2
  let catDesc := dmaViewSpecFromConcat catShs 2 catPlan.outShape (aliasable := false)
  -- 4 nodes split into 2 stages:
  --   stage 0: mul(x, gamma) -> v10, add(v10, beta) -> v11       [uses 2 static consts: %100, %101]
  --   stage 1: relu(v11) -> v12, concat(cls_token, v12) -> v13   [uses 1 static const: %102]
  let constProg : AneProgram := {
    graph := {
      target := .h17
      inputs := #[(0, "x", tyIn), (100, "gamma", tyC), (101, "beta", tyC), (102, "cls", tyCls)]
      nodes := #[
        { name := "mul_g", op := .pe (.binary .mul false) none, inputs := #[0, 100], outputs := #[(10, tyIn)] },
        { name := "add_b", op := .pe (.binary .add false) none, inputs := #[10, 101], outputs := #[(11, tyIn)] },
        { name := "act", op := .neAct (.act .relu) none 0, inputs := #[11], outputs := #[(12, tyIn)] },
        { name := "cat", op := .dmaView catDesc "concat", inputs := #[102, 12], outputs := #[(13, tyOut)] }
      ]
      outputs := #[13]
    }
    outputNames := #["y"]
    staticConsts := #[(100, gammaWords), (101, betaWords), (102, clsWords)]
  }
  -- 1-stage unified chain
  let vc1 ← compileVerifiedPartitionedAneProgram constProg .off .off true
  if vc1.part.stages.size != 1 then
    throw s!"const-1stage: expected 1 stage, got {vc1.part.stages.size}"
  if vc1.part.constantsBlob.isEmpty then
    throw "const-1stage: expected non-empty constantsBlob"
  let chain1 ← sealUnifiedPartitioned constProg vc1.part
  let json1 := renderUnifiedChainJson chain1
  if (json1.splitOn "\"constants\": \"constants.bin\"").length < 2 then
    throw s!"const-1stage: chain.json missing constants field:\n{json1}"
  if (json1.splitOn "\"from\": \"const\"").length < 2 then
    throw s!"const-1stage: chain.json missing from:const ref:\n{json1}"

  -- 2-stage partitioned chain (constants in BOTH stages -> distinct offsets in constants.bin)
  let vc2 ← compileVerifiedPartitionedAneProgram constProg (.stages 2) .off true
  if vc2.part.stages.size != 2 then
    throw s!"const-2stage: expected 2 stages, got {vc2.part.stages.size}"
  if vc2.part.constantsBlob.isEmpty then
    throw "const-2stage: expected non-empty constantsBlob"
  if chainNeedsInputNeNorm vc2.part then
    throw "const-2stage: expected chainNeedsInputNeNorm = false (cls_token is neNorm-invariant and stage 1 relu normalizes input)"

  -- Auto-partition bisection (`mode := .auto`, `maxTasks? := some 3`): monolithic constProg has 5 tasks > 3,
  -- forcing `.auto` to bisect into >= 2 stages while preserving `constantsBlob` and `.staticConst` refs!
  let vcAuto ← compileVerifiedPartitionedAneProgramWithMaxTasks constProg .auto .off true (some 3)
  if vcAuto.part.stages.size < 2 then
    throw s!"const-auto-bisect: expected >= 2 stages from .auto bisection, got {vcAuto.part.stages.size}"
  if vcAuto.part.constantsBlob.isEmpty then
    throw "const-auto-bisect: expected non-empty constantsBlob after .auto bisection"
  if chainNeedsInputNeNorm vcAuto.part then
    throw "const-auto-bisect: expected chainNeedsInputNeNorm = false"

  -- Execute 1-stage, 2-stage, and .auto-bisected chains under `runChainConcurrent` and check 0-ULP bit-exact output
  -- against exact elementwise semantics: r=0 is `clsWords[ch*8+col]`, r>0 is `neRelu(peAdd(peMul(x, gamma[ch]), beta[ch]))`.
  let xTensor : Tensor UInt16 { c := 4, h := 7, w := 8 } := fun ch r col =>
    let pal : Array UInt16 := #[0x3c00, 0xbc00, 0x0000, 0x8000, 0x3800, 0x4200, 0x150a, 0x78e2]
    pal.getD ((ch.val * 7 + r.val * 3 + col.val * 5) % pal.size) 0x3c00
  let xSurf := surfaceOf { c := 4, h := 7, w := 8 } xTensor
  let tr1 : Array (List MicroOp) := vc1.part.stages.map fun st => seqTrace st.compiled.verifySummary.total
  let tr2 : Array (List MicroOp) := vc2.part.stages.map fun st => seqTrace st.compiled.verifySummary.total
  let trAuto : Array (List MicroOp) := vcAuto.part.stages.map fun st => seqTrace st.compiled.verifySummary.total
  let outSurfs1 ← runChainConcurrent vc1.part #[xSurf] tr1
  let outSurfs2 ← runChainConcurrent vc2.part #[xSurf] tr2
  let outSurfsAuto ← runChainConcurrent vcAuto.part #[xSurf] trAuto
  if outSurfs1.size != 1 || outSurfs2.size != 1 || outSurfsAuto.size != 1 then
    throw s!"const-run: expected 1 output surface, got 1-stage={outSurfs1.size} 2-stage={outSurfs2.size} auto={outSurfsAuto.size}"
  let dOut : TensorDims := { c := 4, h := 8, w := 8 }
  for ch in [:dOut.c] do
    for r in [:dOut.h] do
      for col in [:dOut.w] do
        if hc : ch < dOut.c ∧ r < dOut.h ∧ col < dOut.w then
          let got1 := elem dOut outSurfs1[0]! ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨col, hc.2.2⟩
          let got2 := elem dOut outSurfs2[0]! ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨col, hc.2.2⟩
          let gotAuto := elem dOut outSurfsAuto[0]! ⟨ch, hc.1⟩ ⟨r, hc.2.1⟩ ⟨col, hc.2.2⟩
          let want : UInt16 :=
            if h0 : r == 0 then
              clsWords.getD (ch * 8 + col) 0
            else
              let xv := xTensor ⟨ch, hc.1⟩ ⟨r - 1, by
                have hne : r ≠ 0 := by intro h; simp [h] at h0
                have : r < 8 := hc.2.1
                change r - 1 < 7
                omega⟩ ⟨col, hc.2.2⟩
              let gv := gammaWords.getD ch 0
              let bv := betaWords.getD ch 0
              neRelu (peF16Binary (peBinOpToMachine .add) (peF16Binary (peBinOpToMachine .mul) xv gv) bv)
          if got1 != some want || got2 != some want || gotAuto != some want then
            throw s!"const-run: mismatch at ({ch},{r},{col}): got1={repr got1}, got2={repr got2}, gotAuto={repr gotAuto}, want={repr (some want)}"

  -- Backward-compatibility: empty-const chain omits `constants` and `from: const`
  let emptyProg : AneProgram := {
    graph := {
      target := .h17
      inputs := #[(0, "x", tyIn)]
      nodes := #[
        { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, tyIn)] }
      ]
      outputs := #[1]
    }
    outputNames := #["y"]
  }
  let vcEmpty ← compileVerifiedPartitionedAneProgram emptyProg .off .off true
  if !vcEmpty.part.constantsBlob.isEmpty then
    throw "empty-const: expected empty constantsBlob"
  let chainEmpty ← sealUnifiedPartitioned emptyProg vcEmpty.part
  let jsonEmpty := renderUnifiedChainJson chainEmpty
  if (jsonEmpty.splitOn "\"constants\"").length > 1 || (jsonEmpty.splitOn "\"const\"").length > 1 then
    throw s!"empty-const: chain.json unexpectedly contains constants fields:\n{jsonEmpty}"

  -- Negative tamper tests on `constantsBlob` and `.staticConst` refs
  let badBlob := vc2.part.constantsBlob.set! 0 (vc2.part.constantsBlob.get! 0 ^^^ 0xff)
  expectReject "corrupted constantsBlob byte" "do not match encoded static constants"
    constProg { vc2.part with constantsBlob := badBlob }

  let truncBlob := vc2.part.constantsBlob.extract 0 (vc2.part.constantsBlob.size - 1)
  expectReject "truncated constantsBlob" "do not match encoded static constants"
    constProg { vc2.part with constantsBlob := truncBlob }

  let some cst0 := vc2.part.stages[0]? | throw "missing const stage 0"
  let badPrefix := cst0.inputRefs.set! 0 (.staticConst 0 64)
  expectReject "staticConst in runtime prefix" "unexpected staticConst ref in runtime input prefix"
    constProg { vc2.part with stages := vc2.part.stages.set! 0 { cst0 with inputRefs := badPrefix } }
  pure ()

private def mkIdentityConvWeights (c : Nat) : ByteArray := Id.run do
  let mut bs := ByteArray.emptyWithCapacity (2 * c * c)
  for co in [:c] do
    for ci in [:c] do
      bs := pushU16LE bs (if co == ci then 0x3c00 else 0x0000)
  return bs

private def mkTestTensor (d : TensorDims) (seed : Nat) : Tensor UInt16 d :=
  fun ch r col =>
    let pal : Array UInt16 := #[0x3c00, 0xbc00, 0x3800, 0xb800, 0x4000, 0x4200, 0x3400, 0x0000]
    pal.getD ((ch.val * 7 + r.val * 5 + col.val * 3 + seed) % pal.size) 0x3c00

private def checkPackedRuntimeInputsChain : Except String Unit := do
  let ty := mkTy 4 4 8
  let d : TensorDims := { c := 4, h := 4, w := 8 }
  let x0 := mkTestTensor d 1
  let x1 := mkTestTensor d 2
  let x2 := mkTestTensor d 3
  let x3 := mkTestTensor d 4
  let x4 := mkTestTensor d 5
  let s0 := surfaceOf d x0
  let s1 := surfaceOf d x1
  let s2 := surfaceOf d x2
  let s3 := surfaceOf d x3
  let s4 := surfaceOf d x4

  -- (1) 4-runtime-input single-stage `pe` graph: 2 dedicated + 1 packed (2 slots) = 3 physical surfaces
  let prog4 : AneProgram := {
    graph := {
      target := .h17
      inputs := #[(0, "x0", ty), (1, "x1", ty), (2, "x2", ty), (3, "x3", ty)]
      nodes := #[
        { name := "a01", op := .pe (.binary .add false) none, inputs := #[0, 1], outputs := #[(10, ty)] },
        { name := "m23", op := .pe (.binary .mul false) none, inputs := #[2, 3], outputs := #[(11, ty)] },
        { name := "sum", op := .pe (.binary .add false) none, inputs := #[10, 11], outputs := #[(12, ty)] }
      ]
      outputs := #[12]
    }
    outputNames := #["y"]
  }
  let vc4 ← compileVerifiedPartitionedAneProgram prog4 .off .off true
  if vc4.part.stages.size != 1 then
    throw s!"pack4: expected 1 stage, got {vc4.part.stages.size}"
  let some st4 := vc4.part.stages[0]? | throw "pack4: missing stage 0"
  if st4.inputRefs.size != 3 then
    throw s!"pack4: expected 3 physical inputRefs, got {st4.inputRefs.size}"
  let packedSlots4 ← match st4.inputRefs[2]? with
    | some (StageInputRef.packed physBytes slots) =>
      if slots.size != 2 || physBytes == 0 || physBytes % 64 != 0 then
        throw s!"pack4: unexpected packed ref physBytes={physBytes} slots={slots.size}"
      pure (physBytes, slots)
    | other => throw s!"pack4: expected .packed at inputRefs[2], got {repr other}"
  let chain4 ← sealUnifiedPartitioned prog4 vc4.part
  let json4 := renderUnifiedChainJson chain4
  if (json4.splitOn "\"from\": \"packed\"").length < 2 ||
     (json4.splitOn "\"slots\":").length < 2 ||
     (json4.splitOn "\"dst_offset\":").length < 2 then
    throw s!"pack4: chain.json missing packed fields:\n{json4}"
  let tr4 : Array (List MicroOp) := vc4.part.stages.map fun st => seqTrace st.compiled.verifySummary.total
  let out4 ← runChainConcurrent vc4.part #[s0, s1, s2, s3] tr4
  if out4.size != 1 then
    throw s!"pack4: expected 1 output, got {out4.size}"
  for ch in [:d.c] do
    for r in [:d.h] do
      for col in [:d.w] do
        if hc : ch < d.c ∧ r < d.h ∧ col < d.w then
          let iC : Fin d.c := ⟨ch, hc.1⟩
          let iH : Fin d.h := ⟨r, hc.2.1⟩
          let iW : Fin d.w := ⟨col, hc.2.2⟩
          let want := peF16Binary (peBinOpToMachine .add)
            (peF16Binary (peBinOpToMachine .add) (x0 iC iH iW) (x1 iC iH iW))
            (peF16Binary (peBinOpToMachine .mul) (x2 iC iH iW) (x3 iC iH iW))
          let got := elem d out4[0]! iC iH iW
          if got != some want then
            throw s!"pack4: 0-ULP mismatch at ({ch},{r},{col}): got={repr got} want={repr (some want)}"

  -- (2) 4-runtime-input + static-constant graph: 1 dedicated + 1 packed (3 slots) + 1 static = 3 physical surfaces
  let tyC := mkTy 4 1 1
  let gammaWords : Array UInt16 := #[0x3c00, 0x3800, 0xbc00, 0x4000]
  let prog4Const : AneProgram := {
    graph := {
      target := .h17
      inputs := #[(0, "x0", ty), (1, "x1", ty), (2, "x2", ty), (3, "x3", ty), (100, "gamma", tyC)]
      nodes := #[
        { name := "a01", op := .pe (.binary .add false) none, inputs := #[0, 1], outputs := #[(10, ty)] },
        { name := "a23", op := .pe (.binary .add false) none, inputs := #[2, 3], outputs := #[(11, ty)] },
        { name := "a0123", op := .pe (.binary .add false) none, inputs := #[10, 11], outputs := #[(12, ty)] },
        { name := "scale", op := .pe (.binary .mul false) none, inputs := #[12, 100], outputs := #[(13, ty)] }
      ]
      outputs := #[13]
    }
    outputNames := #["y"]
    staticConsts := #[(100, gammaWords)]
  }
  let vc4c ← compileVerifiedPartitionedAneProgram prog4Const .off .off true
  let some st4c := vc4c.part.stages[0]? | throw "pack4+const: missing stage 0"
  if st4c.inputRefs.size != 3 then
    throw s!"pack4+const: expected 3 physical inputRefs (1 ded + 1 packed + 1 const), got {st4c.inputRefs.size}"
  match st4c.inputRefs[1]?, st4c.inputRefs[2]? with
  | some (StageInputRef.packed _ slots), some (StageInputRef.staticConst _ _) =>
    if slots.size != 3 then
      throw s!"pack4+const: expected 3 packed slots, got {slots.size}"
  | a, b => throw s!"pack4+const: expected [.packed, .staticConst] at [1,2], got {repr a}, {repr b}"
  let tr4c : Array (List MicroOp) := vc4c.part.stages.map fun st => seqTrace st.compiled.verifySummary.total
  let out4c ← runChainConcurrent vc4c.part #[s0, s1, s2, s3] tr4c
  for ch in [:d.c] do
    for r in [:d.h] do
      for col in [:d.w] do
        if hc : ch < d.c ∧ r < d.h ∧ col < d.w then
          let iC : Fin d.c := ⟨ch, hc.1⟩
          let iH : Fin d.h := ⟨r, hc.2.1⟩
          let iW : Fin d.w := ⟨col, hc.2.2⟩
          let s01 := peF16Binary (peBinOpToMachine .add) (x0 iC iH iW) (x1 iC iH iW)
          let s23 := peF16Binary (peBinOpToMachine .add) (x2 iC iH iW) (x3 iC iH iW)
          let want := peF16Binary (peBinOpToMachine .mul)
            (peF16Binary (peBinOpToMachine .add) s01 s23) (gammaWords.getD ch 0)
          let got := elem d out4c[0]! iC iH iW
          if got != some want then
            throw s!"pack4+const: 0-ULP mismatch at ({ch},{r},{col}): got={repr got} want={repr (some want)}"

  -- (3) 5-runtime-input graph with 4 `neConv` (`needsDedicatedShape`) consumers -> forces `unpack_in` `dmaView` tasks!
  let idW := mkIdentityConvWeights 4
  let prog5Unpack : AneProgram := {
    graph := {
      target := .h17
      inputs := #[(0, "x0", ty), (1, "x1", ty), (2, "x2", ty), (3, "x3", ty), (4, "x4", ty)]
      nodes := #[
        { name := "c0", op := .neConv 1 1 1 1 .same .dense 4 4 (.fp16 idW) none .none none 1 "c0", inputs := #[0], outputs := #[(10, ty)] },
        { name := "c1", op := .neConv 1 1 1 1 .same .dense 4 4 (.fp16 idW) none .none none 1 "c1", inputs := #[1], outputs := #[(11, ty)] },
        { name := "c2", op := .neConv 1 1 1 1 .same .dense 4 4 (.fp16 idW) none .none none 1 "c2", inputs := #[2], outputs := #[(12, ty)] },
        { name := "c3", op := .neConv 1 1 1 1 .same .dense 4 4 (.fp16 idW) none .none none 1 "c3", inputs := #[3], outputs := #[(13, ty)] },
        { name := "s01", op := .pe (.binary .add false) none, inputs := #[10, 11], outputs := #[(14, ty)] },
        { name := "s23", op := .pe (.binary .add false) none, inputs := #[12, 13], outputs := #[(15, ty)] },
        { name := "s0123", op := .pe (.binary .add false) none, inputs := #[14, 15], outputs := #[(16, ty)] },
        { name := "sall", op := .pe (.binary .add false) none, inputs := #[16, 4], outputs := #[(17, ty)] }
      ]
      outputs := #[17]
    }
    outputNames := #["y"]
  }
  let vc5 ← compileVerifiedPartitionedAneProgram prog5Unpack .off .off true
  let some st5 := vc5.part.stages[0]? | throw "pack5-unpack: missing stage 0"
  if st5.inputRefs.size != 3 then
    throw s!"pack5-unpack: expected 3 physical inputRefs, got {st5.inputRefs.size}"
  if st5.compiled.verifySummary.total < prog5Unpack.graph.nodes.size + 2 then
    throw s!"pack5-unpack: expected >= {prog5Unpack.graph.nodes.size + 2} tasks (including >=2 unpack_in dmaView tasks), got {st5.compiled.verifySummary.total}"
  let tr5 : Array (List MicroOp) := vc5.part.stages.map fun st => seqTrace st.compiled.verifySummary.total
  let out5 ← runChainConcurrent vc5.part #[s0, s1, s2, s3, s4] tr5
  for ch in [:d.c] do
    for r in [:d.h] do
      for col in [:d.w] do
        if hc : ch < d.c ∧ r < d.h ∧ col < d.w then
          let iC : Fin d.c := ⟨ch, hc.1⟩
          let iH : Fin d.h := ⟨r, hc.2.1⟩
          let iW : Fin d.w := ⟨col, hc.2.2⟩
          -- Identity 1x1 conv on normal finite FP16 inputs equals the input exactly
          let a01 := peF16Binary (peBinOpToMachine .add) (x0 iC iH iW) (x1 iC iH iW)
          let a23 := peF16Binary (peBinOpToMachine .add) (x2 iC iH iW) (x3 iC iH iW)
          let a0123 := peF16Binary (peBinOpToMachine .add) a01 a23
          let want := peF16Binary (peBinOpToMachine .add) a0123 (x4 iC iH iW)
          let got := elem d out5[0]! iC iH iW
          if got != some want then
            throw s!"pack5-unpack: 0-ULP mismatch at ({ch},{r},{col}): got={repr got} want={repr (some want)}"

  -- (4) Multi-stage chain across `.off`, `.stages 2`, AND `.auto` (`maxTasks? := some 3`):
  --     stage 0 emits 2 outputs (v10, v11); stage 1 consumes v10 (stage 0 slot 0), v11 (stage 0 slot 1),
  --     x2 (graphInput 2), x3 (graphInput 3), AND static beta (4 runtime inputs + 1 static const = 3 phys surfs).
  let betaWords : Array UInt16 := #[0x3800, 0xb800, 0x3c00, 0x0000]
  let multiPackProg : AneProgram := {
    graph := {
      target := .h17
      inputs := #[(0, "x0", ty), (1, "x1", ty), (2, "x2", ty), (3, "x3", ty), (100, "beta", tyC)]
      nodes := #[
        { name := "st0_a", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(10, ty)] },
        { name := "st0_b", op := .pe (.unary .square) none, inputs := #[1], outputs := #[(11, ty)] },
        { name := "st1_ab", op := .pe (.binary .add false) none, inputs := #[10, 11], outputs := #[(12, ty)] },
        { name := "st1_23", op := .pe (.binary .add false) none, inputs := #[2, 3], outputs := #[(13, ty)] },
        { name := "st1_all", op := .pe (.binary .add false) none, inputs := #[12, 13], outputs := #[(14, ty)] },
        { name := "st1_bias", op := .pe (.binary .add false) none, inputs := #[14, 100], outputs := #[(15, ty)] },
        { name := "st1_relu", op := .neAct (.act .relu) none 0, inputs := #[15], outputs := #[(16, ty)] }
      ]
      outputs := #[16]
    }
    outputNames := #["y"]
    staticConsts := #[(100, betaWords)]
  }
  let vcMOff ← compileVerifiedPartitionedAneProgram multiPackProg .off .off true
  let vcM2 ← compileVerifiedPartitionedAneProgram multiPackProg (.stages 2) .off true
  let vcMAuto ← compileVerifiedPartitionedAneProgramWithMaxTasks multiPackProg .auto .off true (some 3)
  if vcM2.part.stages.size != 2 then
    throw s!"multi-pack/stages2: expected 2 stages, got {vcM2.part.stages.size}"
  if vcMAuto.part.stages.size < 2 then
    throw s!"multi-pack/auto: expected >= 2 stages, got {vcMAuto.part.stages.size}"
  let hasPackedM2 := vcM2.part.stages.any fun st => st.inputRefs.any fun | .packed _ _ => true | _ => false
  if !hasPackedM2 then
    throw "multi-pack/stages2: expected at least one stage with .packed inputRef"
  let outMOff ← runChainConcurrent vcMOff.part #[s0, s1, s2, s3]
    (vcMOff.part.stages.map fun st => seqTrace st.compiled.verifySummary.total)
  let outM2 ← runChainConcurrent vcM2.part #[s0, s1, s2, s3]
    (vcM2.part.stages.map fun st => seqTrace st.compiled.verifySummary.total)
  let outMAuto ← runChainConcurrent vcMAuto.part #[s0, s1, s2, s3]
    (vcMAuto.part.stages.map fun st => seqTrace st.compiled.verifySummary.total)
  for ch in [:d.c] do
    for r in [:d.h] do
      for col in [:d.w] do
        if hc : ch < d.c ∧ r < d.h ∧ col < d.w then
          let iC : Fin d.c := ⟨ch, hc.1⟩
          let iH : Fin d.h := ⟨r, hc.2.1⟩
          let iW : Fin d.w := ⟨col, hc.2.2⟩
          let v10 := peF16Unary .abs (x0 iC iH iW)
          let v11 := peF16Unary .square (x1 iC iH iW)
          let v12 := peF16Binary (peBinOpToMachine .add) v10 v11
          let v13 := peF16Binary (peBinOpToMachine .add) (x2 iC iH iW) (x3 iC iH iW)
          let v14 := peF16Binary (peBinOpToMachine .add) v12 v13
          let v15 := peF16Binary (peBinOpToMachine .add) v14 (betaWords.getD ch 0)
          let want := neRelu v15
          let gOff := elem d outMOff[0]! iC iH iW
          let g2 := elem d outM2[0]! iC iH iW
          let gAuto := elem d outMAuto[0]! iC iH iW
          if gOff != some want || g2 != some want || gAuto != some want then
            throw s!"multi-pack: mismatch at ({ch},{r},{col}): off={repr gOff} st2={repr g2} auto={repr gAuto} want={repr (some want)}"

  -- (5) Backward compatibility: 3-runtime-input graph emits zero `.packed` refs and no `"packed"` in chain.json
  let prog3 : AneProgram := {
    graph := {
      target := .h17
      inputs := #[(0, "x0", ty), (1, "x1", ty), (2, "x2", ty)]
      nodes := #[
        { name := "a01", op := .pe (.binary .add false) none, inputs := #[0, 1], outputs := #[(10, ty)] },
        { name := "a012", op := .pe (.binary .add false) none, inputs := #[10, 2], outputs := #[(11, ty)] }
      ]
      outputs := #[11]
    }
    outputNames := #["y"]
  }
  let vc3 ← compileVerifiedPartitionedAneProgram prog3 .off .off true
  let some st3 := vc3.part.stages[0]? | throw "unpacked3: missing stage 0"
  if st3.inputRefs.any (fun | .packed _ _ => true | _ => false) then
    throw "unpacked3: unexpected .packed ref for 3-input graph"
  let chain3 ← sealUnifiedPartitioned prog3 vc3.part
  let json3 := renderUnifiedChainJson chain3
  if (json3.splitOn "\"packed\"").length > 1 || (json3.splitOn "\"slots\"").length > 1 then
    throw s!"unpacked3: chain.json unexpectedly contains packed/slots:\n{json3}"

  -- (6) Negative tamper tests on `.packed` inputRefs
  let (physBytes4, slots4) := packedSlots4
  let setPack4 (ref : StageInputRef) : PartitionedProgram :=
    { vc4.part with stages := vc4.part.stages.set! 0 { st4 with inputRefs := st4.inputRefs.set! 2 ref } }

  expectReject "packed empty slots" "packed input ref physBytes=" prog4
    (setPack4 (.packed physBytes4 #[]))

  expectReject "packed wrong physBytes" "packed input ref physBytes=" prog4
    (setPack4 (.packed (physBytes4 + 64) slots4))

  let sl0 := slots4[0]!
  let sl1 := slots4[1]!
  expectReject "packed unaligned offsetBytes" "offsetBytes" prog4
    (setPack4 (.packed physBytes4 (slots4.set! 0 { sl0 with offsetBytes := sl0.offsetBytes + 32 })))

  expectReject "packed overlapping/non-monotonic slot" "offsetBytes" prog4
    (setPack4 (.packed physBytes4 (slots4.set! 1 { sl1 with offsetBytes := 0 })))

  expectReject "packed OOB slot" "offsetBytes" prog4
    (setPack4 (.packed physBytes4 (slots4.set! 1 { sl1 with offsetBytes := physBytes4 })))

  expectReject "packed wrong byteSize" "byteSize" prog4
    (setPack4 (.packed physBytes4 (slots4.set! 0 { sl0 with byteSize := sl0.byteSize + 64 })))

  expectReject "packed cyclic stageOutput leaf" "non-acyclic or out-of-bounds stage ref" prog4
    (setPack4 (.packed physBytes4 (slots4.set! 0 { sl0 with src := .stageOutput 0 0 })))

  expectReject "packed in dedicated prefix" "expected dedicated graphInput/stageOutput ref" prog4
    { vc4.part with stages := vc4.part.stages.set! 0 { st4 with inputRefs := st4.inputRefs.set! 0 (.packed physBytes4 slots4) } }

  expectReject "packed in unpacked stage prefix" "unexpected packed ref in unpacked runtime input prefix" prog3
    { vc3.part with stages := vc3.part.stages.set! 0 { st3 with inputRefs := st3.inputRefs.set! 0 (.packed physBytes4 slots4) } }
  pure ()

/-- Exact Linux kernel `ane_hx_dma_tile` / `ane_hx_dma_fits` check for every decoded PE task
    in an HWX binary, validating DMA extents against `s.vmSize` (surfaces) and `sc.size`
    (BAR 3 DRAM scratch). -/
private def checkAneHxDmaFitsPeTasks (label : String) (hwx : ByteArray) (info : HwxInfo) :
    Except String Unit := do
  let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target text
  for task in tasks do
    if classifyTask task == .peOp then
      let ws := task.writes
      let w := (← decodeFieldChecked (dim16Layout "Win") (← Machine.reg ws regWin "Win") "val").toNat
      let h := (← decodeFieldChecked (dim16Layout "Hin") (← Machine.reg ws regHin "Hin") "val").toNat
      let c := (← Machine.reg ws regCin "Cin").toNat
      let wOut := (← decodeFieldChecked (dim16Layout "Wout") (← Machine.reg ws regWout "Wout") "val").toNat
      let hOut := (← decodeFieldChecked (dim16Layout "Hout") (← Machine.reg ws regHout "Hout") "val").toNat
      let cOut := (← Machine.reg ws regCout "Cout").toNat
      let checkPort (portName : String) (pc ph pw : Nat) (loA hiA rowA planeA : Nat) : Except String Unit := do
        if let some wLo := ws.find? (·.byteAddr == loA) then
          let some wHi := ws.find? (·.byteAddr == hiA)
            | throw s!"{label} task {task.taskIndex} {portName}: missing baseHi"
          let some slot := wLo.barSlot
            | throw s!"{label} task {task.taskIndex} {portName}: missing BAR slot"
          let off := (wHi.value.toNat <<< 32) ||| wLo.value.toNat
          if off % 64 != 0 then
            throw s!"{label} task {task.taskIndex} {portName}: base offset {off} not 64B-aligned"
          let rSt := match ws.find? (·.byteAddr == rowA) with
            | some wr => wr.value.toNat
            | none => 0
          let pSt := match ws.find? (·.byteAddr == planeA) with
            | some wp => wp.value.toNat
            | none => 0
          let dmaExtent := 2 * pw + (ph - 1) * rSt + (pc - 1) * pSt
          let dmaEnd := alignUp (off + dmaExtent) 64
          let cap ← match ← resolveBarTarget info slot with
            | .surface s => pure s.vmSize.toNat
            | .scratch sc => pure sc.size.toNat
            | _ => throw s!"{label} task {task.taskIndex} {portName}: unexpected BAR target"
          if dmaEnd > cap then
            throw s!"{label} task {task.taskIndex} {portName}: ane_hx_dma_fits failed: off={off} rSt={rSt} pSt={pSt} dims={pc}x{ph}x{pw} => dmaEnd={dmaEnd} > cap={cap}"
      checkPort "src1" c h w regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
      checkPort "src2" c h w regSrc2BaseLo regSrc2BaseHi regSrc2DmaRowStride regSrc2DmaPlaneStride
      checkPort "res" cOut hOut wOut regResBaseLo regResBaseHi regResDmaRowStride regResDmaPlaneStride

private def checkAneHxDmaTileCompliance : Except String Unit := do
  let pal : Array UInt16 := #[0x3400, 0x3800, 0x3c00, 0xbc00, 0xb800, 0x3000, 0x4000, 0xb400]
  let mkPattern (d : TensorDims) (seed : Nat) : Machine.Surface UInt16 :=
    surfaceOf d fun ch r col =>
      pal.getD (((ch.val * 7 + r.val * 3 + col.val * 5 + seed) % pal.size)) 0x3c00
  let mkWords (n seed : Nat) : Array UInt16 :=
    Array.ofFn (n := n) fun i => pal.getD ((i.val * 5 + seed) % pal.size) 0x3c00

  for tgt in #[Target.h16, Target.h17] do
    -- (1) Multi-stage C-broadcast surface-backed PE source (`[1, 192, 1, 197] - [1, 1, 1, 197]`),
    --     reproducing `stage_4` task 0 `b5_ln2_sub` (Bug A: omit unused DMA strides on multi-task PE).
    let dFull : TensorDims := { c := 192, h := 1, w := 197 }
    let dMean : TensorDims := { c := 1, h := 1, w := 197 }
    let tyFull := mkTy 192 1 197
    let tyMean := mkTy 1 1 197
    let progC : AneProgram := {
      graph := {
        target := tgt
        inputs := #[(0, "x", tyFull), (1, "m", tyMean)]
        nodes := #[
          { name := "s0_x", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(2, tyFull)] },
          { name := "s0_m", op := .pe (.unary .abs) none, inputs := #[1], outputs := #[(3, tyMean)] },
          { name := "s1_sub", op := .pe (.binary .sub false) none, inputs := #[2, 3], outputs := #[(4, tyFull)] },
          { name := "s1_relu", op := .neAct (.act .relu) none 0, inputs := #[4], outputs := #[(5, tyFull)] }
        ]
        outputs := #[5]
      }
      outputNames := #["y"]
    }
    let vcC ← compileVerifiedPartitionedAneProgram progC (.stages 2) .off true
    if vcC.part.stages.size != 2 then
      throw s!"dma-tile/cbcast/{tgt.name}: expected 2 stages, got {vcC.part.stages.size}"
    for st in vcC.part.stages do
      checkAneHxDmaFitsPeTasks s!"dma-tile/cbcast/{tgt.name}/{st.name}" st.compiled.hwx st.compiled.info
    -- Confirm stage 1 task 0 omits regSrc2DmaRowStride & regSrc2DmaPlaneStride for [1,1,1,197]
    let some stC1 := vcC.part.stages[1]? | throw s!"dma-tile/cbcast/{tgt.name}: missing stage 1"
    let textC1 ← readSlice stC1.compiled.hwx stC1.compiled.info.textSection.offset.toNat stC1.compiled.info.textSection.size.toNat
    let decC1 ← decodeTaskStream tgt textC1
    let some tC0 := decC1[0]? | throw s!"dma-tile/cbcast/{tgt.name}: missing stage 1 task 0"
    if (tC0.writes.find? (·.byteAddr == regSrc2DmaRowStride)).isSome ||
       (tC0.writes.find? (·.byteAddr == regSrc2DmaPlaneStride)).isSome then
      throw s!"dma-tile/cbcast/{tgt.name}: expected stage_1 task 0 to omit unused src2 DMA strides for C=1, H=1"
    let sX := mkPattern dFull 1
    let sM := mkPattern dMean 2
    let outC ← runChainConcurrent vcC.part #[sX, sM]
      (vcC.part.stages.map fun st => seqTrace st.compiled.verifySummary.total)
    for ch in [:dFull.c] do
      for col in [:dFull.w] do
        if hc : ch < dFull.c ∧ 0 < dFull.h ∧ col < dFull.w then
          let iC : Fin dFull.c := ⟨ch, hc.1⟩
          let iH : Fin dFull.h := ⟨0, hc.2.1⟩
          let iW : Fin dFull.w := ⟨col, hc.2.2⟩
          let vx := peF16Unary .abs ((elem dFull sX iC iH iW).getD 0)
          let vm := peF16Unary .abs ((elem dMean sM ⟨0, by decide⟩ ⟨0, by decide⟩ ⟨col, hc.2.2⟩).getD 0)
          let want := neRelu (peF16Binary (peBinOpToMachine .sub) vx vm)
          let got := elem dFull outC[0]! iC iH iW
          if got != some want then
            throw s!"dma-tile/cbcast/{tgt.name}: 0-ULP mismatch at ({ch},0,{col}): got={repr got} want={repr (some want)}"

    -- (2) Exact-16 KiB `input_const` (`147,456 B = 86,016 + 5 * 12,288`) with trailing `[1, 192, 1, 1]`
    --     W-broadcast constant to `[1, 192, 1, 197]`, reproducing `stage_0` task 128 / `stage_2` task 181.
    let tyC192 := mkTy 192 1 1
    let wPos := mkWords (192 * 197) 10
    let wG0 := mkWords 192 11
    let wB0 := mkWords 192 12
    let wG1 := mkWords 192 13
    let wB1 := mkWords 192 14
    let wTail := mkWords 192 15
    let progConst : AneProgram := {
      graph := {
        target := tgt
        inputs := #[
          (0, "x", tyFull),
          (100, "pos", tyFull),
          (101, "g0", tyC192), (102, "b0", tyC192),
          (103, "g1", tyC192), (104, "b1", tyC192),
          (105, "tail", tyC192)
        ]
        nodes := #[
          { name := "n0", op := .pe (.binary .add false) none, inputs := #[0, 100], outputs := #[(10, tyFull)] },
          { name := "n1", op := .pe (.binary .mul false) none, inputs := #[10, 101], outputs := #[(11, tyFull)] },
          { name := "n2", op := .pe (.binary .add false) none, inputs := #[11, 102], outputs := #[(12, tyFull)] },
          { name := "n3", op := .pe (.binary .mul false) none, inputs := #[12, 103], outputs := #[(13, tyFull)] },
          { name := "n4", op := .pe (.binary .add false) none, inputs := #[13, 104], outputs := #[(14, tyFull)] },
          { name := "n5", op := .pe (.binary .add false) none, inputs := #[14, 105], outputs := #[(15, tyFull)] }
        ]
        outputs := #[15]
      }
      outputNames := #["y"]
      staticConsts := #[(100, wPos), (101, wG0), (102, wB0), (103, wG1), (104, wB1), (105, wTail)]
    }
    let vcConst ← compileVerifiedPartitionedAneProgram progConst .off .off true
    if vcConst.part.constantsBlob.size != 147456 then
      throw s!"dma-tile/const/{tgt.name}: expected constantsBlob=147456B, got {vcConst.part.constantsBlob.size}"
    let some stConst := vcConst.part.stages[0]? | throw s!"dma-tile/const/{tgt.name}: missing stage 0"
    let some constSurf := stConst.compiled.info.surfaces.find? (·.symbolName == "input_const")
      | throw s!"dma-tile/const/{tgt.name}: missing input_const surface"
    if constSurf.span.toNat != 147456 || constSurf.vmSize.toNat != 163840 then
      throw s!"dma-tile/const/{tgt.name}: expected input_const span=147456 vmSize=163840, got span={constSurf.span} vmSize={constSurf.vmSize}"
    checkAneHxDmaFitsPeTasks s!"dma-tile/const/{tgt.name}" stConst.compiled.hwx stConst.compiled.info
    let outConst ← runChainConcurrent vcConst.part #[sX]
      (vcConst.part.stages.map fun st => seqTrace st.compiled.verifySummary.total)
    for ch in [:dFull.c] do
      for col in [:dFull.w] do
        if hc : ch < dFull.c ∧ 0 < dFull.h ∧ col < dFull.w then
          let iC : Fin dFull.c := ⟨ch, hc.1⟩
          let iH : Fin dFull.h := ⟨0, hc.2.1⟩
          let iW : Fin dFull.w := ⟨col, hc.2.2⟩
          let v0 := peF16Binary (peBinOpToMachine .add) ((elem dFull sX iC iH iW).getD 0) (wPos.getD (ch * 197 + col) 0)
          let v1 := peF16Binary (peBinOpToMachine .mul) v0 (wG0.getD ch 0)
          let v2 := peF16Binary (peBinOpToMachine .add) v1 (wB0.getD ch 0)
          let v3 := peF16Binary (peBinOpToMachine .mul) v2 (wG1.getD ch 0)
          let v4 := peF16Binary (peBinOpToMachine .add) v3 (wB1.getD ch 0)
          let want := peF16Binary (peBinOpToMachine .add) v4 (wTail.getD ch 0)
          let got := elem dFull outConst[0]! iC iH iW
          if got != some want then
            throw s!"dma-tile/const/{tgt.name}: 0-ULP mismatch at ({ch},0,{col}): got={repr got} want={repr (some want)}"

    -- (3) Standalone `[1, 256, 1, 1]` runtime input W-broadcast to `[1, 256, 1, 197]`
    --     (`surfSpan = 16,384 B`, verifying `vmSize = 32,768 B` while `span = 16,384 B`, 1-task).
    let d256 : TensorDims := { c := 256, h := 1, w := 197 }
    let d256B : TensorDims := { c := 256, h := 1, w := 1 }
    let ty256 := mkTy 256 1 197
    let ty256B := mkTy 256 1 1
    let progStandalone1 : AneProgram := {
      graph := {
        target := tgt
        inputs := #[(0, "x", ty256), (1, "b", ty256B)]
        nodes := #[
          { name := "add_b", op := .pe (.binary .add false) none, inputs := #[0, 1], outputs := #[(2, ty256)] }
        ]
        outputs := #[2]
      }
      outputNames := #["y"]
    }
    let vcS1 ← compileVerifiedPartitionedAneProgram progStandalone1 .off .off true
    let some stS1 := vcS1.part.stages[0]? | throw s!"dma-tile/standalone1/{tgt.name}: missing stage 0"
    let some bSurf1 := stS1.compiled.info.surfaces.find? (·.symbolName == "input_b")
      | throw s!"dma-tile/standalone1/{tgt.name}: missing input_b surface"
    if bSurf1.span.toNat != 16384 || bSurf1.vmSize.toNat != 32768 then
      throw s!"dma-tile/standalone1/{tgt.name}: expected input_b span=16384 vmSize=32768, got span={bSurf1.span} vmSize={bSurf1.vmSize}"
    checkAneHxDmaFitsPeTasks s!"dma-tile/standalone1/{tgt.name}" stS1.compiled.hwx stS1.compiled.info
    let sX256 := mkPattern d256 20
    let sB256 := mkPattern d256B 21
    let outS1 ← runChainConcurrent vcS1.part #[sX256, sB256]
      (vcS1.part.stages.map fun st => seqTrace st.compiled.verifySummary.total)
    for ch in [:d256.c] do
      for col in [:d256.w] do
        if hc : ch < d256.c ∧ 0 < d256.h ∧ col < d256.w then
          let want := peF16Binary (peBinOpToMachine .add)
            ((elem d256 sX256 ⟨ch, hc.1⟩ ⟨0, hc.2.1⟩ ⟨col, hc.2.2⟩).getD 0)
            ((elem d256B sB256 ⟨ch, hc.1⟩ ⟨0, by decide⟩ ⟨0, by decide⟩).getD 0)
          let got := elem d256 outS1[0]! ⟨ch, hc.1⟩ ⟨0, hc.2.1⟩ ⟨col, hc.2.2⟩
          if got != some want then
            throw s!"dma-tile/standalone1/{tgt.name}: 0-ULP mismatch at ({ch},0,{col}): got={repr got} want={repr (some want)}"

    -- (4) BAR 3 DRAM scratch W-broadcast intermediate (`[1, 192, 1, 1]` -> `[1, 192, 1, 197]`,
    --     verifying `scratchBytes = 12,672 B > 12,288 B` includes tail slack).
    let d192B : TensorDims := { c := 192, h := 1, w := 1 }
    let progScratch : AneProgram := {
      graph := {
        target := tgt
        inputs := #[(0, "x", tyFull), (1, "b", tyC192)]
        nodes := #[
          { name := "abs_b", op := .pe (.unary .abs) none, inputs := #[1], outputs := #[(2, tyC192)] },
          { name := "add_sc", op := .pe (.binary .add false) none, inputs := #[0, 2], outputs := #[(3, tyFull)] }
        ]
        outputs := #[3]
      }
      outputNames := #["y"]
      defaultPlacement := .dram
    }
    let vcSc ← compileVerifiedPartitionedAneProgram progScratch .off .off true
    let some stSc := vcSc.part.stages[0]? | throw s!"dma-tile/scratch/{tgt.name}: missing stage 0"
    let some scSec := stSc.compiled.info.scratchSection
      | throw s!"dma-tile/scratch/{tgt.name}: expected BAR 3 scratch section"
    if scSec.size.toNat < 12672 then
      throw s!"dma-tile/scratch/{tgt.name}: expected scratch size >= 12672 (tail slack over 12288), got {scSec.size}"
    checkAneHxDmaFitsPeTasks s!"dma-tile/scratch/{tgt.name}" stSc.compiled.hwx stSc.compiled.info
    let sB192 := mkPattern d192B 30
    let outSc ← runChainConcurrent vcSc.part #[sX, sB192]
      (vcSc.part.stages.map fun st => seqTrace st.compiled.verifySummary.total)
    for ch in [:dFull.c] do
      for col in [:dFull.w] do
        if hc : ch < dFull.c ∧ 0 < dFull.h ∧ col < dFull.w then
          let vb := peF16Unary .abs ((elem d192B sB192 ⟨ch, hc.1⟩ ⟨0, by decide⟩ ⟨0, by decide⟩).getD 0)
          let want := peF16Binary (peBinOpToMachine .add)
            ((elem dFull sX ⟨ch, hc.1⟩ ⟨0, hc.2.1⟩ ⟨col, hc.2.2⟩).getD 0) vb
          let got := elem dFull outSc[0]! ⟨ch, hc.1⟩ ⟨0, hc.2.1⟩ ⟨col, hc.2.2⟩
          if got != some want then
            throw s!"dma-tile/scratch/{tgt.name}: 0-ULP mismatch at ({ch},0,{col}): got={repr got} want={repr (some want)}"

    -- (5) Packed runtime input (`input_packed`, 2x `[1, 128, 1, 1]` = exact 16,384 B) W-broadcast
    --     to `[1, 128, 1, 197]` (`span = 16,384 B`, verifying `vmSize = 32,768 B`).
    let d128 : TensorDims := { c := 128, h := 1, w := 197 }
    let d128B : TensorDims := { c := 128, h := 1, w := 1 }
    let ty128 := mkTy 128 1 197
    let ty128B := mkTy 128 1 1
    let progPacked : AneProgram := {
      graph := {
        target := tgt
        inputs := #[(0, "x0", ty128), (1, "x1", ty128), (2, "p0", ty128B), (3, "p1", ty128B)]
        nodes := #[
          { name := "a01", op := .pe (.binary .add false) none, inputs := #[0, 1], outputs := #[(10, ty128)] },
          { name := "ap0", op := .pe (.binary .add false) none, inputs := #[10, 2], outputs := #[(11, ty128)] },
          { name := "ap1", op := .pe (.binary .add false) none, inputs := #[11, 3], outputs := #[(12, ty128)] }
        ]
        outputs := #[12]
      }
      outputNames := #["y"]
    }
    let vcPk ← compileVerifiedPartitionedAneProgram progPacked .off .off true
    let some stPk := vcPk.part.stages[0]? | throw s!"dma-tile/packed/{tgt.name}: missing stage 0"
    let some pkSurf := stPk.compiled.info.surfaces.find? (·.symbolName == "input_packed")
      | throw s!"dma-tile/packed/{tgt.name}: missing input_packed surface"
    if pkSurf.span.toNat != 16384 || pkSurf.vmSize.toNat != 32768 then
      throw s!"dma-tile/packed/{tgt.name}: expected input_packed span=16384 vmSize=32768, got span={pkSurf.span} vmSize={pkSurf.vmSize}"
    checkAneHxDmaFitsPeTasks s!"dma-tile/packed/{tgt.name}" stPk.compiled.hwx stPk.compiled.info
    let sX0 := mkPattern d128 40
    let sX1 := mkPattern d128 41
    let sP0 := mkPattern d128B 42
    let sP1 := mkPattern d128B 43
    let outPk ← runChainConcurrent vcPk.part #[sX0, sX1, sP0, sP1]
      (vcPk.part.stages.map fun st => seqTrace st.compiled.verifySummary.total)
    for ch in [:d128.c] do
      for col in [:d128.w] do
        if hc : ch < d128.c ∧ 0 < d128.h ∧ col < d128.w then
          let a01 := peF16Binary (peBinOpToMachine .add)
            ((elem d128 sX0 ⟨ch, hc.1⟩ ⟨0, hc.2.1⟩ ⟨col, hc.2.2⟩).getD 0)
            ((elem d128 sX1 ⟨ch, hc.1⟩ ⟨0, hc.2.1⟩ ⟨col, hc.2.2⟩).getD 0)
          let ap0 := peF16Binary (peBinOpToMachine .add) a01
            ((elem d128B sP0 ⟨ch, hc.1⟩ ⟨0, by decide⟩ ⟨0, by decide⟩).getD 0)
          let want := peF16Binary (peBinOpToMachine .add) ap0
            ((elem d128B sP1 ⟨ch, hc.1⟩ ⟨0, by decide⟩ ⟨0, by decide⟩).getD 0)
          let got := elem d128 outPk[0]! ⟨ch, hc.1⟩ ⟨0, hc.2.1⟩ ⟨col, hc.2.2⟩
          if got != some want then
            throw s!"dma-tile/packed/{tgt.name}: 0-ULP mismatch at ({ch},0,{col}): got={repr got} want={repr (some want)}"

public def runVerifyChainTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. Positive: 1-stage monolithic & 2-stage sequential chains (H16 & H17)
  tasks := tasks.push (fun () => checkOk "verify-chain: 1-stage monolithic & 2-stage sequential chains pass verifyAndSealChain (H16 & H17)" (do
    let ty := mkTy 4 4 8
    let mut checks : Array (Unit → Except String Unit) := #[]
    for tgt in #[Target.h16, Target.h17] do
      let prog : AneProgram := {
        graph := {
          target := tgt
          inputs := #[(0, "x", ty)]
          nodes := #[
            { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
            { name := "n1", op := .neAct (.act .relu) none 0, inputs := #[1], outputs := #[(2, ty)] },
            { name := "n2", op := .pe (.unary .square) none, inputs := #[2], outputs := #[(3, ty)] },
            { name := "n3", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[3], outputs := #[(4, ty)] }
          ]
          outputs := #[4]
        }
        outputNames := #["y"]
      }
      checks := checks.push fun () => do
        let vcOff ← compileVerifiedPartitionedAneProgram prog .off .off true
        if vcOff.part.stages.size != 1 then
          throw s!"{tgt.name}/off: expected 1 stage, got {vcOff.part.stages.size}"
        let vc1 ← compileVerifiedPartitionedAneProgram prog (.stages 1) .off true
        if vc1.part.stages.size != 1 then
          throw s!"{tgt.name}/stages-1: expected 1 stage, got {vc1.part.stages.size}"
        let vc2 ← compileVerifiedPartitionedAneProgram prog (.stages 2) .off true
        if vc2.part.stages.size != 2 then
          throw s!"{tgt.name}/stages-2: expected 2 stages, got {vc2.part.stages.size}"
        if chainNeedsInputNeNorm vc2.part then
          throw s!"{tgt.name}/stages-2: expected chainNeedsInputNeNorm = false for pure PE/NE chain"
        if chainHasWStrip vc2.part then
          throw s!"{tgt.name}/stages-2: expected chainHasWStrip = false for unstripped chain"
        pure ()
    runChecks parallel checks
  ))

  -- 2. Positive: 3-stage residual/skip-connection chain (stage 2 consumes stage 0 + stage 1 + graph input!)
  tasks := tasks.push (fun () => checkOk "verify-chain: 3-stage residual skip-connection chain (stage 2 consumes stage 0 + stage 1 + graph input)" (do
    let ty := mkTy 4 4 8
    let w1 := mkConvWeights 4 4 5
    -- 6 nodes split into 3 stages [0,2), [2,4), [4,6):
    --   stage 0: n0(abs x -> v1), n1(relu v1 -> v2)                  [outputs: v2]
    --   stage 1: n2(conv v2 -> v3), n3(relu v3 -> v4)                [inputs: stage_0[0], outputs: v4]
    --   stage 2: n4(add(v2, v4) -> v5), n5(add(v5, z) -> v6)         [inputs: stage_0[0], stage_1[0], graphInput 1]
    let skipProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty), (10, "z", ty)]
        nodes := #[
          { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "n1", op := .neAct (.act .relu) none 0, inputs := #[1], outputs := #[(2, ty)] },
          { name := "n2", op := .neConv 1 1 1 1 .same .dense 4 4 (.fp16 w1) none .none none 1 "conv1x1", inputs := #[2], outputs := #[(3, ty)] },
          { name := "n3", op := .neAct (.act .relu) none 0, inputs := #[3], outputs := #[(4, ty)] },
          { name := "n4", op := .pe (.binary .add false) none, inputs := #[2, 4], outputs := #[(5, ty)] },
          { name := "n5", op := .pe (.binary .add false) none, inputs := #[5, 10], outputs := #[(6, ty)] }
        ]
        outputs := #[6]
      }
      outputNames := #["y"]
    }
    let vc ← compileVerifiedPartitionedAneProgram skipProg (.stages 3) .off true
    if vc.part.stages.size != 3 then
      throw s!"expected 3 stages, got {vc.part.stages.size}"
    let some st2 := vc.part.stages[2]? | throw "missing stage_2"
    let hasStage0 := st2.inputRefs.any fun | .stageOutput 0 _ => true | _ => false
    let hasStage1 := st2.inputRefs.any fun | .stageOutput 1 _ => true | _ => false
    let hasGraphIn := st2.inputRefs.any fun | .graphInput 1 => true | _ => false
    if !(hasStage0 && hasStage1 && hasGraphIn) then
      throw s!"stage_2 expected refs to stage_0, stage_1, and graphInput 1; got {repr st2.inputRefs}"
    pure ()
  ))

  -- 3. Positive: multi-output chain + auto-partitioned chain (small 1-stage & forced multi-stage maxTasks cap)
  tasks := tasks.push (fun () => checkOk "verify-chain: multi-output chain & auto-partitioned chains pass verifyAndSealChain" (do
    let ty := mkTy 4 4 8
    -- Multi-output graph where `mid` (v3) is BOTH a graph output AND consumed by stage_1
    let multiOutProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty), (1, "y", ty)]
        nodes := #[
          { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(2, ty)] },
          { name := "mid", op := .neAct (.act .relu) none 0, inputs := #[2], outputs := #[(3, ty)] },
          { name := "comb", op := .pe (.binary .add false) none, inputs := #[3, 1], outputs := #[(4, ty)] },
          { name := "final", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[4], outputs := #[(5, ty)] }
        ]
        outputs := #[3, 5]
      }
      outputNames := #["mid_out", "final_out"]
    }
    let vcMulti ← compileVerifiedPartitionedAneProgram multiOutProg (.stages 2) .off true
    if vcMulti.part.stages.size != 2 || vcMulti.part.outputs.size != 2 then
      throw s!"multi-output: unexpected stages={vcMulti.part.stages.size} outputs={vcMulti.part.outputs.size}"

    -- Auto-partition: stays 1 stage when unconstrained
    let vcAuto1 ← compileVerifiedPartitionedAneProgram multiOutProg .auto .off true
    if vcAuto1.part.stages.size != 1 then
      throw s!"auto unconstrained: expected 1 stage, got {vcAuto1.part.stages.size}"

    -- Auto-partition with maxTasks cap = 2 forces multi-stage bisection and seals cleanly
    let mut nodes8 : Array (IRNode AneOp) := Array.mkEmpty 8
    for i in [:8] do
      let op : AneOp :=
        if i % 2 == 0 then .pe (.unary .abs) none
        else .neAct (.act .relu) none 0
      nodes8 := nodes8.push { name := s!"s{i}", op := op, inputs := #[i], outputs := #[(i + 1, ty)] }
    let prog8 : AneProgram := {
      graph := { target := .h17, inputs := #[(0, "x", ty)], nodes := nodes8, outputs := #[8] }
      outputNames := #["y"]
    }
    let vcAutoCap ← compileVerifiedPartitionedAneProgramWithMaxTasks prog8 .auto .off true (some 2)
    if vcAutoCap.part.stages.size < 4 then
      throw s!"auto(maxTasks=2) on 8 nodes expected >= 4 stages, got {vcAutoCap.part.stages.size}"
    pure ()
  ))

  -- 4. Negative tamper tests: topology, ranges, acyclicity, bounds, ValueId/shape, outputs, HWX/info binding, cross-chip, machine outputs, batch N=1, and non-empty stage inputs
  tasks := tasks.push (fun () => checkOk "verify-chain: negative tamper suite rejects all 19 corruption classes with exact reason" (do
    let ty := mkTy 4 4 8
    let tyBad := mkTy 2 4 8
    let baseProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty), (1, "y", ty)]
        nodes := #[
          { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(2, ty)] },
          { name := "n1", op := .neAct (.act .relu) none 0, inputs := #[2], outputs := #[(3, ty)] },
          { name := "n2", op := .pe (.binary .add false) none, inputs := #[3, 1], outputs := #[(4, ty)] },
          { name := "n3", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[4], outputs := #[(5, ty)] }
        ]
        outputs := #[5]
      }
      outputNames := #["out"]
    }
    let vcBase ← compileVerifiedPartitionedAneProgram baseProg (.stages 2) .off true
    let part := vcBase.part
    if part.stages.size != 2 then
      throw s!"base setup expected 2 stages, got {part.stages.size}"
    let some st0 := part.stages[0]? | throw "missing stage 0"
    let some st1 := part.stages[1]? | throw "missing stage 1"

    -- (1) Gap in node ranges: shrink stage_0 endIdx by 1
    let pGap : PartitionedProgram := {
      part with stages := part.stages.set! 0 { st0 with endIdx := st0.endIdx - 1 }
    }
    expectReject "gap in node ranges" "gap/overlap between stage_0" baseProg pGap

    -- (2) Overlap in node ranges: move stage_1 startIdx down by 1
    let pOverlap : PartitionedProgram := {
      part with stages := part.stages.set! 1 { st1 with startIdx := st1.startIdx - 1 }
    }
    expectReject "overlap in node ranges" "gap/overlap between stage_0" baseProg pOverlap

    -- (3) Non-zero start on stage_0
    let pNonZeroStart : PartitionedProgram := {
      part with stages := part.stages.set! 0 { st0 with startIdx := 1 }
    }
    expectReject "non-zero startIdx" "stage_0 startIdx=1 (expected 0)" baseProg pNonZeroStart

    -- (4) Incomplete end on last stage
    let pIncompleteEnd : PartitionedProgram := {
      part with stages := part.stages.set! 1 { st1 with endIdx := st1.endIdx - 1 }
    }
    expectReject "incomplete endIdx" "last stage endIdx=" baseProg pIncompleteEnd

    -- (5) Forward / cyclic stageOutput ref (stage_0 referencing stage_1; stage_1 referencing itself)
    let pForwardRef : PartitionedProgram := {
      part with stages := part.stages.set! 0 { st0 with inputRefs := #[.stageOutput 1 0] }
    }
    expectReject "forward stageOutput ref" "non-acyclic or out-of-bounds stage ref 1" baseProg pForwardRef

    let pSelfCycle : PartitionedProgram := {
      part with stages := part.stages.set! 1 { st1 with inputRefs := st1.inputRefs.set! 0 (.stageOutput 1 0) }
    }
    expectReject "self-cyclic stageOutput ref" "non-acyclic or out-of-bounds stage ref 1" baseProg pSelfCycle

    -- (6) OOB graphInput index
    let pOobGraphIn : PartitionedProgram := {
      part with stages := part.stages.set! 0 { st0 with inputRefs := #[.graphInput 99] }
    }
    expectReject "OOB graphInput index" "graphInput index 99 out of bounds" baseProg pOobGraphIn

    -- (7) OOB stageOutput index
    let pOobStageOut : PartitionedProgram := {
      part with stages := part.stages.set! 1 { st1 with inputRefs := st1.inputRefs.set! 0 (.stageOutput 0 99) }
    }
    expectReject "OOB stageOutput index" "stage_0 output index 99 out of bounds" baseProg pOobStageOut

    -- (8) Mismatched ValueId on inputRefs (swap graphInput 0 -> graphInput 1 on stage_0)
    let pBadVidRef : PartitionedProgram := {
      part with stages := part.stages.set! 0 { st0 with inputRefs := #[.graphInput 1] }
    }
    expectReject "mismatched ValueId on inputRefs" "!= graphInput[1]" baseProg pBadVidRef

    -- (9) Mismatched shape on inputRefs (corrupt stage_0's input type in slicedProgram)
    let badIn0 := (st0.slicedProgram.graph.inputs[0]!.1, st0.slicedProgram.graph.inputs[0]!.2.1, tyBad)
    let badSliced0 : AneProgram := {
      st0.slicedProgram with
      graph := { st0.slicedProgram.graph with inputs := st0.slicedProgram.graph.inputs.set! 0 badIn0 }
    }
    let pBadShapeRef : PartitionedProgram := {
      part with stages := part.stages.set! 0 { st0 with slicedProgram := badSliced0 }
    }
    expectReject "mismatched shape on inputRefs" "outside the formally verified fp16 DAG subset" baseProg pBadShapeRef

    -- (10) Corrupted part.outputs (wrong stageName, wrong stageIdx, wrong outputIdx)
    let pBadOutName : PartitionedProgram := {
      part with outputs := #[{ part.outputs[0]! with stageName := "stage_0" }]
    }
    expectReject "corrupted part.outputs stageName" "stageName 'stage_0' != 'stage_1'" baseProg pBadOutName

    let pBadOutStage : PartitionedProgram := {
      part with outputs := #[{ part.outputs[0]! with stageIdx := 0, stageName := "stage_0" }]
    }
    expectReject "corrupted part.outputs stageIdx/vid" "!= graph output %5" baseProg pBadOutStage

    let pBadOutIdx : PartitionedProgram := {
      part with outputs := #[{ part.outputs[0]! with outputIdx := 7 }]
    }
    expectReject "corrupted part.outputs OOB outputIdx" "outputIdx 7 out of bounds" baseProg pBadOutIdx

    -- (11) Tampered stage HWX bytes (flip bytes in __TEXT_0 AND swap stage_1 HWX with stage_0 HWX)
    let textOff := st0.compiled.info.textSection.offset.toNat
    let corruptedHwx :=
      if textOff + 4 < st0.compiled.hwx.size then
        st0.compiled.hwx.set! (textOff + 4) (st0.compiled.hwx.get! (textOff + 4) ^^^ 0xff)
      else
        st0.compiled.hwx.push 0xff
    let pCorruptHwx : PartitionedProgram := {
      part with stages := part.stages.set! 0 { st0 with compiled := { st0.compiled with hwx := corruptedHwx } }
    }
    expectReject "corrupted stage HWX bytes" "task stream opening frame: non-zero reserved byte" baseProg pCorruptHwx

    let pSwappedHwx : PartitionedProgram := {
      part with stages := part.stages.set! 1 { st1 with compiled := st0.compiled }
    }
    expectReject "swapped stage HWX binary" "multi-DAG validator: expected 2 physical input surface(s), got 1" baseProg pSwappedHwx

    -- (12) Empty stages / wrong target / corrupted input byte span
    expectReject "empty stages array" "partitioned program has 0 stages" baseProg { part with stages := #[] }
    expectReject "target mismatch" "verifyChain: target mismatch" baseProg { part with target := .h16 }
    let pBadInBytes : PartitionedProgram := {
      part with inputs := part.inputs.set! 0 { part.inputs[0]! with bytes := part.inputs[0]!.bytes + 64 }
    }
    expectReject "corrupted part.inputs byte span" "!= alignedSurfaceBytes4D" baseProg pBadInBytes

    -- (13) P0-1: Forged / desynced `st.compiled.info` vs `st.compiled.hwx`
    let badInfoText := {
      st0.compiled.info with
      textSection := { st0.compiled.info.textSection with size := st0.compiled.info.textSection.size + 4 }
    }
    expectReject "desynced compiled.info.textSection" "compiled.info does not match parsed HWX header" baseProg {
      part with stages := part.stages.set! 0 { st0 with compiled := { st0.compiled with info := badInfoText } }
    }
    let badInfoDesc := {
      st0.compiled.info with
      programDescBytes := st0.compiled.info.programDescBytes.push 0x42
    }
    expectReject "desynced compiled.info.programDescBytes" "compiled.info does not match parsed HWX header" baseProg {
      part with stages := part.stages.set! 0 { st0 with compiled := { st0.compiled with info := badInfoDesc } }
    }
    let surf0 := st0.compiled.info.surfaces[0]!
    let badInfoSurfs := {
      st0.compiled.info with
      surfaces := st0.compiled.info.surfaces.set! 0 { surf0 with width := surf0.width + 1 }
    }
    expectReject "desynced compiled.info.surfaces" "compiled.info does not match parsed HWX header" baseProg {
      part with stages := part.stages.set! 0 { st0 with compiled := { st0.compiled with info := badInfoSurfs } }
    }

    -- (14) P1-3: Corrupted `st.compiled.machine.outputs` (`byteOffset`, `byteSize`, `shape`, count)
    let mo0 := st0.compiled.machine.outputs[0]!
    expectReject "corrupted machine.outputs byteOffset" "compiled.machine.outputs[0] byteOffset" baseProg {
      part with stages := part.stages.set! 0 {
        st0 with compiled := {
          st0.compiled with machine := {
            st0.compiled.machine with
            outputs := st0.compiled.machine.outputs.set! 0 { mo0 with byteOffset := mo0.byteOffset + 64 }
          }
        }
      }
    }
    expectReject "corrupted machine.outputs byteSize" "compiled.machine.outputs[0] byteSize" baseProg {
      part with stages := part.stages.set! 0 {
        st0 with compiled := {
          st0.compiled with machine := {
            st0.compiled.machine with
            outputs := st0.compiled.machine.outputs.set! 0 { mo0 with byteSize := mo0.byteSize + 64 }
          }
        }
      }
    }
    expectReject "corrupted machine.outputs shape" "compiled.machine.outputs[0] shape mismatch" baseProg {
      part with stages := part.stages.set! 0 {
        st0 with compiled := {
          st0.compiled with machine := {
            st0.compiled.machine with
            outputs := st0.compiled.machine.outputs.set! 0 { mo0 with shape := { mo0.shape with c := mo0.shape.c + 1 } }
          }
        }
      }
    }
    expectReject "truncated machine.outputs array" "compiled.machine.outputs count 0 != stage outputs 1" baseProg {
      part with stages := part.stages.set! 0 {
        st0 with compiled := {
          st0.compiled with machine := { st0.compiled.machine with outputs := #[] }
        }
      }
    }

    -- (15) P2-1: 0-output chain
    let zeroOutProg : AneProgram := {
      baseProg with
      graph := { baseProg.graph with outputs := #[] }
      outputNames := #[]
    }
    expectReject "0-output chain" "verifyChain: chain has zero outputs" zeroOutProg { part with outputs := #[] }

    -- (16) Same-shape, different-op HWX swap (1-input `[1, 4, 4, 8]` abs vs square)
    let sameShapeProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", ty)]
        nodes := #[
          { name := "a", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, ty)] },
          { name := "s", op := .pe (.unary .square) none, inputs := #[1], outputs := #[(2, ty)] }
        ]
        outputs := #[2]
      }
      outputNames := #["y"]
    }
    let vcSame ← compileVerifiedPartitionedAneProgram sameShapeProg (.stages 2) .off true
    let some ss0 := vcSame.part.stages[0]? | throw "missing same-shape stage 0"
    let some ss1 := vcSame.part.stages[1]? | throw "missing same-shape stage 1"
    expectReject "same-shape different-op HWX swap (abs into square)" "DAG validator (task 0): expected peOp square" sameShapeProg {
      vcSame.part with stages := vcSame.part.stages.set! 1 { ss1 with compiled := ss0.compiled }
    }
    expectReject "same-shape different-op HWX swap (square into abs)" "DAG validator (task 0): expected peOp abs" sameShapeProg {
      vcSame.part with stages := vcSame.part.stages.set! 0 { ss0 with compiled := ss1.compiled }
    }

    -- (17) P1-1: Cross-chip H16 HWX placed inside an H17 chain
    let sameShapeProgH16 : AneProgram := {
      sameShapeProg with graph := { sameShapeProg.graph with target := .h16 }
    }
    let vcH16 ← compileVerifiedPartitionedAneProgram sameShapeProgH16 (.stages 2) .off true
    let some h16St0 := vcH16.part.stages[0]? | throw "missing H16 stage 0"
    expectReject "cross-chip H16 HWX inside H17 chain" "HWX target mismatch" sameShapeProg {
      vcSame.part with stages := vcSame.part.stages.set! 0 { ss0 with compiled := h16St0.compiled }
    }

    -- (18) Batch N != 1 rejected on graph inputs and stage outputs
    let tyBatch2 : TensorType := { shape := #[2, 4, 4, 8], dtype := .fp16 }
    let batch2Prog : AneProgram := {
      baseProg with
      graph := { baseProg.graph with inputs := baseProg.graph.inputs.set! 0 (0, "x", tyBatch2) }
    }
    expectReject "graph input batch N=2" "requires batch N=1" batch2Prog part

    let out0 := st0.outputs[0]!
    let pStageOutBatch2 : PartitionedProgram := {
      part with
      stages := part.stages.set! 0 {
        st0 with outputs := st0.outputs.set! 0 { out0 with shape := { out0.shape with n := 2 } }
      }
    }
    expectReject "stage output batch N=2" "stage_0.outputs[0] requires batch N=1" baseProg pStageOutBatch2

    -- (19) 0-input stage rejected (matching Go internal/ane/chain.go)
    let pZeroInputStage : PartitionedProgram := {
      part with
      stages := part.stages.set! 0 {
        st0 with
        inputRefs := #[]
        slicedProgram := {
          st0.slicedProgram with
          graph := { st0.slicedProgram.graph with inputs := #[] }
        }
      }
    }
    expectReject "0-input stage" "stage_0 must have at least one input" baseProg pZeroInputStage
    pure ()
  ))

  -- 5. Positive: H-stripped stage, W-stripped stage (`chainHasWStrip = true`), and raw-input view stage (`chainNeedsInputNeNorm = true`)
  tasks := tasks.push (fun () => checkOk "verify-chain: H-strip, W-strip (`chainHasWStrip`), and raw-input view (`chainNeedsInputNeNorm`) chains pass verifyAndSealChain" (do
    -- (a) H-stripped 2-stage chain (`stripMode := .fixed 2`, `stripAxis = 2`, `stripCount > 1`)
    let tyH := mkTy 4 8 8
    let hStripProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", tyH)]
        nodes := #[
          { name := "n0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, tyH)] },
          { name := "n1", op := .neAct (.act .relu) none 0, inputs := #[1], outputs := #[(2, tyH)] },
          { name := "n2", op := .pe (.unary .square) none, inputs := #[2], outputs := #[(3, tyH)] },
          { name := "n3", op := .neAct (.act (.lut .relu6)) none 0, inputs := #[3], outputs := #[(4, tyH)] }
        ]
        outputs := #[4]
      }
      outputNames := #["y"]
    }
    let vcHStrip ← compileVerifiedPartitionedAneProgram hStripProg (.stages 2) (.fixed 2) false
    if vcHStrip.part.stages.size != 2 then
      throw s!"h-strip: expected 2 stages, got {vcHStrip.part.stages.size}"
    if !vcHStrip.part.stages.all (fun st => st.aneProgram.stripAxis == 2 && st.aneProgram.stripCount > 1) then
      throw "h-strip: expected every stage to have stripAxis = 2 and stripCount > 1"
    if chainHasWStrip vcHStrip.part then
      throw "h-strip: expected chainHasWStrip = false"

    -- (b) W-stripped chain via `StripMode.auto` (`stripAxis = 3`, `stripCount > 1`, `chainHasWStrip = true`)
    let tyW := mkTy 256 1 2048
    let wStripProg : AneProgram := {
      graph := {
        target := .h16
        inputs := #[(0, "x", tyW)]
        nodes := #[
          { name := "b0", op := .pe (.unary .abs) none, inputs := #[0], outputs := #[(1, tyW)] },
          { name := "b1", op := .pe (.unary .square) none, inputs := #[0], outputs := #[(2, tyW)] },
          { name := "b2", op := .neAct (.act .relu) none 0, inputs := #[0], outputs := #[(3, tyW)] },
          { name := "m0", op := .pe (.binary .add false) none, inputs := #[1, 2], outputs := #[(4, tyW)] },
          { name := "m1", op := .pe (.binary .add false) none, inputs := #[4, 3], outputs := #[(5, tyW)] },
          { name := "out", op := .pe (.binary .add false) none, inputs := #[5, 0], outputs := #[(6, tyW)] }
        ]
        outputs := #[6]
      }
      outputNames := #["y"]
    }
    let vcWStrip ← compileVerifiedPartitionedAneProgram wStripProg .off .auto true
    if !chainHasWStrip vcWStrip.part then
      throw "w-strip: expected chainHasWStrip = true"
    let some wSt0 := vcWStrip.part.stages[0]? | throw "w-strip: missing stage 0"
    if wSt0.aneProgram.stripAxis != 3 || wSt0.aneProgram.stripCount <= 1 then
      throw s!"w-strip: expected stripAxis=3 and stripCount>1, got axis={wSt0.aneProgram.stripAxis} count={wSt0.aneProgram.stripCount}"

    -- (c) Raw-input view stage (`dmaView` channel slice directly reading graph input 0 -> `chainNeedsInputNeNorm = true`)
    let inSh : Shape4D := { n := 1, c := 8, h := 4, w := 8 }
    let slPlan ← planSlice inSh #[0, 2, 0, 0] #[1, 6, 4, 8] #[1, 1, 1, 1]
    let slDesc := dmaViewSpecFromPlan inSh slPlan (aliasable := false)
    let viewProg : AneProgram := {
      graph := {
        target := .h17
        inputs := #[(0, "x", mkTy 8 4 8)]
        nodes := #[
          { name := "cslice", op := .dmaView slDesc "slice", inputs := #[0], outputs := #[(1, mkTy 4 4 8)] },
          { name := "act", op := .neAct (.act .relu) none 0, inputs := #[1], outputs := #[(2, mkTy 4 4 8)] }
        ]
        outputs := #[2]
      }
      outputNames := #["y"]
    }
    let vcView ← compileVerifiedPartitionedAneProgram viewProg (.stages 2) .off true
    if vcView.part.stages.size != 2 then
      throw s!"raw-view: expected 2 stages, got {vcView.part.stages.size}"
    if !chainNeedsInputNeNorm vcView.part then
      throw "raw-view: expected chainNeedsInputNeNorm = true for raw-input c_slice stage"
    pure ()
  ))

  -- 6. Positive & Negative constants: Bundled static constant surface (`constants.bin`) in 1-stage &
  --    2-stage chains, 0-ULP `runChainConcurrent` execution, backward-compatible empty-const `chain.json`,
  --    and negative tamper rejection for corrupted/truncated `constantsBlob` and misplaced `.staticConst`.
  tasks := tasks.push (fun () => checkOk "verify-chain constants: bundled constants.bin (1-stage & 2-stage pos_embed/cls_token), 0-ULP runChainConcurrent, empty-const chain.json compatibility, and constantsBlob tamper rejection" checkBundledConstantsChain)

  -- 7. Positive & Negative packed-inputs: Symmetric packed runtime input surfaces (`packInputSlots`, `unpack_in`,
  --    `.packed` refs across `.off`/`.stages`/`.auto`, mixed `.graphInput`/`.stageOutput`/`.staticConst`,
  --    0-ULP `runChainConcurrent`, `<= 3` unpacked compatibility, and `.packed` tamper rejection).
  tasks := tasks.push (fun () => checkOk "verify-chain packed-inputs: packed runtime inputs (>3 inputs, +static const, unpack_in neConv, multi-stage .off/.stages/.auto), 0-ULP runChainConcurrent, unpacked compatibility, and tamper rejection" checkPackedRuntimeInputsChain)

  -- 8. Positive dma-tile: Linux kernel `ane_hx_dma_tile` / `ane_hx_dma_fits` broadcast-DMA compliance
  --    across all 4 buffer classes (multi-stage C-broadcast stride omission, exact-16 KiB `input_const`,
  --    standalone `[1,256,1,1]` W-broadcast, BAR 3 DRAM scratch W-broadcast, and `input_packed`).
  tasks := tasks.push (fun () => checkOk "verify-chain dma-tile: ane_hx_dma_tile broadcast-DMA compliance across all 4 buffer classes (C-bcast, input_const, standalone, BAR 3 scratch, input_packed) + 0-ULP concurrent execution" checkAneHxDmaTileCompliance)

  runTasks parallel tasks

end VerifyChainTests
