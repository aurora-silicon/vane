module

public import Test.Harness
import Vane.VerifyChain

open Vane.Binary
open Vane.TaskStream
open Vane.Pe
open Vane.Lut
open Vane.View
open Vane.IR
open Vane.Ane
open Vane.Backend.SyncAndEmit
open Vane.Backend.Partition
open Vane.VerifyChain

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
    expectReject "mismatched shape on inputRefs" "type mismatch vs graphInput[0]" baseProg pBadShapeRef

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
    expectReject "swapped stage HWX binary" "multi-DAG validator: expected 2 input surface(s), got 1" baseProg pSwappedHwx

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

  runTasks parallel tasks

end VerifyChainTests
