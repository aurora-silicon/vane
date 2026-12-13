module

public import Vane.Spec.ConcurrentMachine

@[expose] public section

/-!
# Concrete 4-Micro-Op Machine Semantics & Concurrent Refinement Specification (Frozen)

Factors `Vane.Spec.Machine.stepTask` into pure static task decoding (`DecodedTaskOp`,
`decodeTaskOp`, `decodeProgramOps`) plus concrete 4-micro-op dynamic execution
(`MicroProgState`, `machineMicroStep`, `runProgramConcurrent`), and states:

1. `S_machine_footprint_concurrent`: for any verified HWX program passing
   `Vane.Verify.verifyHwxTasksWithFootprints`, every complete concurrent hardware trace
   `ConcTrace fps initConcState tr stEnd` (`allDone fps.size stEnd`) evaluates under
   `runProgramConcurrent` to the exact same fp16 output surfaces as `Machine.runProgram`.
2. `S_e2e_core_to_hwx_machine_concurrent`: unbroken end-to-end CoreIR → HWX soundness
   connecting `evalGraphOutputs coreFp16Sem` directly to `runProgramConcurrent` over all
   complete concurrent traces permitted by the verified footprints.
-/

namespace Vane.Spec.MachineMicroOp

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Verify
open Vane.IR
open Vane.Ane
open Vane.Backend.LayoutSelect
open Vane.Backend.SyncAndEmit
open Vane.Spec
open Vane.Spec.Machine
open Vane.Spec.ConcurrentMachine

-- ============================================================================
-- 1. Static Task Decoding (`DecodedTaskOp`, `decodeTaskOp`, `decodeProgramOps`)
-- ============================================================================

/-- Statically decoded multi-task machine operation corresponding 1:1 to
    `Machine.stepOneSrc`, `Machine.stepTwoSrc`, `Machine.stepNeConv`,
    `Machine.stepPePool`, `Machine.stepNePool`, `Machine.stepPeReduce`,
    and `Machine.stepNeChannelReduce`. -/
inductive DecodedTaskOp where
  | oneSrc (c h w : Nat) (src dst : MemRegion) (srcStage? dstStage? : Option L2Range)
      (f : UInt16 → UInt16)
  | twoSrc (c h w c1 h1 w1 c2 h2 w2 : Nat) (src1 src2 dst : MemRegion)
      (src1Stage? src2Stage? dstStage? : Option L2Range) (op : BinaryOp)
  | neConv (cin hin win cout hout wout kh kw sy sx pt pl : Nat) (isDw : Bool)
      (kern : DecodedNeConvKernel) (src dst : MemRegion) (srcStage? dstStage? : Option L2Range)
      (hx : Nat := 1) (vy : Nat := 1)
  | pePool (cin hin win cout hout wout kh kw sy sx pt pl : Nat) (kind : PePoolKind)
      (src dst : MemRegion) (srcStage? dstStage? : Option L2Range)
  | nePool (cin hin win cout hout wout kh kw sy sx pt pl : Nat) (kind : NePoolKind)
      (src dst : MemRegion) (srcStage? dstStage? : Option L2Range)
  | peReduce (sN sC sH sD w : Nat) (kind : PeReduceKind)
      (src : PeRedSrcPort) (dst : PeRedDstPort) (srcStage? dstStage? : Option L2Range)
  | neChannelReduce (cin h w : Nat) (kind : NeChannelReduceKind)
      (src dst : MemRegion) (srcStage? dstStage? : Option L2Range)
  | neView (batchN c h w : Nat) (transposeCW : Bool)
      (src : NeViewSrcPort) (dst : NeViewDstPort) (srcStage? dstStage? : Option L2Range)
  | neMatmul (b m k n : Nat) (scaleBits : UInt16)
      (kern : NeMatmulKernPort) (src : NeMatmulSrcPort) (dst : NeMatmulDstPort)
      (srcStage? dstStage? : Option L2Range)

/-- Statically decode a one-source task (PE unary/chain or standalone NE activation),
    performing the exact register/port/disjointness/staging checks of `Machine.stepOneSrc`. -/
def decodeOneSrcOp (info : HwxInfo) (ws : Array DecodedWrite) (known : List Nat) (isNeAct : Bool)
    (f : UInt16 → UInt16) : Except String DecodedTaskOp := do
  if let some w := ws.find? (fun w => !known.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the one-source register set"
  let (c, h, w) ← decodeDims ws
  let th ← decodeTh ws h
  if let some s2 := ws.find? (·.byteAddr == regSrc2Cfg) then
    if s2.value != src2CfgValue then unsupported "enabled second source port"
  let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    c h w "source port"
  let dst ← decodeResMemPort info ws c h w "result port"
  checkSrcDstDisjoint src c h w dst c h w "one-source task"
  let srcStage? ← decodeSrcStage ws isNeAct src h th regSrc1Base regSrc1RowStride "source port"
  let dstStage? ← decodeResStage ws isNeAct dst c w th "result port"
  checkIntraTaskL2 (oneSrcL2Accesses src dst c h w srcStage? dstStage?)
  pure (.oneSrc c h w src dst srcStage? dstStage? f)

/-- Statically decode a two-source PE binary broadcast task, performing the exact
    register/port/disjointness/staging checks of `Machine.stepTwoSrc`. -/
def decodeTwoSrcOp (info : HwxInfo) (ws : Array DecodedWrite) : Except String DecodedTaskOp := do
  let op ← match ws.find? (·.byteAddr == regPeOp) with
    | none => .error "two-source PE task without a peOp register"
    | some w => match BinaryOp.ofWord? w.value with
      | some op => pure op
      | none => unsupported s!"two-source peOp {toHex w.value.toNat}"
  if let some w := ws.find? (fun w => !binaryRegs.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the two-source PE register set"
  let (c, h, w) ← decodeDims ws
  let th ← decodeTh ws h
  let bcast ← reg ws regPeBcast "peBcast"
  let (c1, h1, w1) ← srcDims bcast "src1" c h w
  let (c2, h2, w2) ← srcDims bcast "src2" c h w
  let src1 ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    c1 h1 w1 "source 1 port"
  let src2 ← decodeSrcMemPort info ws regSrc2Cfg "src2Cfg"
    regSrc2Base regSrc2ChanStride regSrc2RowStride
    regSrc2Fmt regSrc2BaseLo regSrc2BaseHi regSrc2DmaRowStride regSrc2DmaPlaneStride
    c2 h2 w2 "source 2 port"
  let dst ← decodeResMemPort info ws c h w "result port"
  checkSrcDstDisjoint src1 c1 h1 w1 dst c h w "two-source task (src1)"
  checkSrcDstDisjoint src2 c2 h2 w2 dst c h w "two-source task (src2)"
  let src1Stage? ← decodeSrcStage ws false src1 h1 th regSrc1Base regSrc1RowStride "source 1 port"
  let src2Stage? ← decodeSrcStage ws false src2 h2 th regSrc2Base regSrc2RowStride "source 2 port"
  let dstStage? ← decodeResStage ws false dst c w th "result port"
  checkIntraTaskL2 (twoSrcL2Accesses src1 c1 h1 w1 src2 c2 h2 w2 dst c h w src1Stage? src2Stage? dstStage?)
  pure (.twoSrc c h w c1 h1 w1 c2 h2 w2 src1 src2 dst src1Stage? src2Stage? dstStage? op)

/-- Statically decode a native fp16 NE convolution task (`wide3x3 = 0`), performing the exact
    register/kernel/port/disjointness/staging checks of `Machine.stepNeConv`. -/
def decodeNeConvOp (hwx : ByteArray) (info : HwxInfo) (totalTasks taskId : Nat)
    (ws : Array DecodedWrite) : Except String DecodedTaskOp := do
  if let some w := ws.find? (fun w => !neConvRegs.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the NE conv register set"
  let (cin, hin, win, cout, hout, wout) ← decodeNeConvDims ws
  let (kh, kw, sy, sx, pt, pl, hx, vy) ← decodeNeConvCfg ws hin win hout wout
  let outH := hout * vy
  let outW := wout * hx
  let th ← decodeTh ws hout
  if let some s2 := ws.find? (·.byteAddr == regSrc2Cfg) then
    if s2.value != src2CfgValue then unsupported "enabled second source port"
  let neCom ← reg ws regNeCommon "neCommon"
  if (← decodeFieldChecked neCommonLayout neCom "kind") != 0 ||
     (← decodeFieldChecked neCommonLayout neCom "wide3x3") != 0 then
    unsupported "NE conv neCommon kind != 0 or wide3x3 != 0"
  let f := (← decodeFieldChecked neCommonLayout neCom "F").toNat
  let neTile ← reg ws regNeTile "neTile"
  let ocg := (← decodeFieldChecked neTileLayout neTile "ocg").toNat
  let fat := (← decodeFieldChecked neTileLayout neTile "fat").toNat
  let wu := (← decodeFieldChecked neTileLayout neTile "WU").toNat
  let isDw ← match ws.find? (·.byteAddr == regDwGroups) with
    | none => pure false
    | some wDw =>
      if (← decodeFieldChecked dwGroupsLayout wDw.value "perGroupIn") != 1 then
        unsupported "NE conv dwGroups perGroupIn != 1"
      if cin != cout || cin <= 1 then
        .error s!"NE conv dwGroups requires Cin == Cout > 1 (got {cin}, {cout})"
      if ocg != 0 then
        .error s!"NE conv depthwise requires ocg = 0 (got {ocg})"
      if kh == 1 && kw == 1 && sx == 1 && sy == 1 then
        .error "NE conv dwGroups forbidden on 1x1 stride-(1,1)"
      pure true
  let kern ← decodeNeConvKernel hwx info ws taskId (taskId + 1 == totalTasks)
    cin cout kh kw sy sx isDw f ocg fat wu hx vy
  let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    cin hin win "source port"
  let dst ← decodeResMemPort info ws cout outH outW "result port"
  checkSrcDstDisjoint src cin hin win dst cout outH outW "NE conv task"
  let srcStage? ← decodeNeConvSrcStage ws src kh kw hin sy sx pt hout th "source port"
  let effOcg := if isDw then 0 else ocg
  let dstStage? ← decodeNeConvResStage ws dst f effOcg fat th "result port" hx vy
  checkIntraTaskL2 (neConvL2Accesses src cin hin win dst cout outH outW srcStage? dstStage?)
  pure (.neConv cin hin win cout outH outW kh kw sy sx pt pl isDw kern src dst srcStage? dstStage? hx vy)

/-- Statically decode a PE window pooling task (`.pePool`), performing the exact
    register/port/disjointness/staging checks of `Machine.stepPePool`. -/
def decodePePoolOp (info : HwxInfo) (ws : Array DecodedWrite) : Except String DecodedTaskOp := do
  if let some w := ws.find? (fun w => !pePoolRegs.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the PE pool register set"
  let (cin, hin, win, cout, hout, wout) ← decodePePoolDims ws
  if (← reg ws regTargetCfg "targetCfg") != 0 then
    unsupported "PE pool targetCfg != 0"
  if (← decodeFieldChecked peCommonLayout (← reg ws regPeCommon "peCommon") "mode") != peCommonPoolValue then
    unsupported "PE pool peCommon mode != 0x10"
  let (kh, kw, sy, sx, pt, pl) ← decodePoolConvCfg ws 5 5 "PE pool"
  let th ← decodeTh ws hout
  if let some s2 := ws.find? (·.byteAddr == regSrc2Cfg) then
    if s2.value != src2CfgValue then unsupported "enabled second source port"
  let kind ← decodePePoolKind ws
  let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    cin hin win "source port"
  let dst ← decodeResMemPort info ws cout hout wout "result port"
  checkSrcDstDisjoint src cin hin win dst cout hout wout "PE pool task"
  let srcStage? ← decodePoolSrcStage ws false src hin kh sy pt hout th "source port"
  let dstStage? ← decodeResStage ws false dst cout wout th "result port"
  checkIntraTaskL2 (poolL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?)
  pure (.pePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage?)

/-- Statically decode a weightless NE window pooling task (`.nePool`), performing the exact
    register/port/disjointness/staging checks of `Machine.stepNePool`. -/
def decodeNePoolOp (info : HwxInfo) (ws : Array DecodedWrite) : Except String DecodedTaskOp := do
  if let some w := ws.find? (fun w => !nePoolRegs.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the NE pool register set"
  let (cin, hin, win, cout, hout, wout) ← decodePePoolDims ws
  let (kh, kw, sy, sx, pt, pl) ← decodePoolConvCfg ws 15 8 "NE pool"
  if (← decodeFieldChecked dwGroupsLayout (← reg ws regDwGroups "dwGroups") "perGroupIn") != 1 then
    unsupported "NE pool dwGroups perGroupIn != 1"
  let neCom ← reg ws regNeCommon "neCommon"
  if (← decodeFieldChecked neCommonLayout neCom "kind") != 0 ||
     (← decodeFieldChecked neCommonLayout neCom "wide3x3") != 0 then
    unsupported "NE pool neCommon kind != 0 or wide3x3 != 0"
  if (← decodeFieldChecked neTileLayout (← reg ws regNeTile "neTile") "ocg") != 3 then
    unsupported "NE pool neTile ocg != 3"
  let th ← decodeTh ws hout
  if let some s2 := ws.find? (·.byteAddr == regSrc2Cfg) then
    if s2.value != src2CfgValue then unsupported "enabled second source port"
  let kind ← decodeNePoolKind ws
  let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    cin hin win "source port"
  let dst ← decodeResMemPort info ws cout hout wout "result port"
  checkSrcDstDisjoint src cin hin win dst cout hout wout "NE pool task"
  let srcStage? ← decodePoolSrcStage ws true src hin kh sy pt hout th "source port"
  let dstStage? ← decodeResStage ws true dst cout wout th "result port"
  checkIntraTaskL2 (poolL2Accesses src cin hin win dst cout hout wout srcStage? dstStage?)
  pure (.nePool cin hin win cout hout wout kh kw sy sx pt pl kind src dst srcStage? dstStage?)

/-- Statically decode an fp16 PE reduction task (`.peReduce`), performing the exact
    register/port/disjointness/staging checks of `Machine.stepPeReduce`. -/
def decodePeReduceOp (info : HwxInfo) (ws : Array DecodedWrite) : Except String DecodedTaskOp := do
  if let some w := ws.find? (fun w => !peReduceRegs.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the PE reduce register set"
  let (sN, sC, sH, sD, w) ← decodePeReduceDims ws
  if (← reg ws regTargetCfg "targetCfg") != 0 then
    unsupported "PE reduce targetCfg != 0"
  if (← decodeFieldChecked peCommonLayout (← reg ws regPeCommon "peCommon") "mode") != peCommonReduceValue then
    unsupported "PE reduce peCommon mode != 0x50"
  let th ← decodeTh ws sH
  let peK ← decodePeReduceTile ws sC sH sD w th
  if let some s2 := ws.find? (·.byteAddr == regSrc2Cfg) then
    if s2.value != src2CfgValue then unsupported "enabled second source port"
  let kind ← decodePeReduceKind ws
  let src ← decodePeRedSrcPort info ws sN sC sH sD w
  let dst ← decodePeRedDstPort info ws sN sC
  if memTargetsAlias src.target dst.target then
    let sLo := src.base
    let sHi := sLo + src.extent sN sC sH sD w
    let dLo := dst.base
    let dHi := dLo + dst.extent sN sC
    if !(dHi <= sLo || sHi <= dLo) then
      .error s!"PE reduce task: overlapping same-task source [{sLo}, {sHi}) and result [{dLo}, {dHi})"
  let srcStage? ← decodePeRedSrcStage ws sC sD w th peK src.target
  let dstStage? ← match dst.target with
    | .l2 => pure none
    | _ =>
      let lo := (← reg ws regResBase "result port L2 staging base").toNat
      some <$> checkStageRange lo 2048 "result port"
  let l2Accs : List L2Access :=
    (match src.target with
     | .l2 => [{ range := { lo := src.base, hi := src.base + src.extent sN sC sH sD w }, isWrite := false }]
     | _ => []) ++
    (srcStage?.map fun r => { range := r, isWrite := true : L2Access }).toList ++
    (match dst.target with
     | .l2 => [{ range := { lo := dst.base, hi := dst.base + dst.extent sN sC }, isWrite := true }]
     | _ => []) ++
    (dstStage?.map fun r => { range := r, isWrite := true : L2Access }).toList
  checkIntraTaskL2 l2Accs
  pure (.peReduce sN sC sH sD w kind src dst srcStage? dstStage?)

/-- Statically decode a weightless fp16 NE channel reduction task (`.neChannelReduce`),
    performing the exact register/port/disjointness/staging checks of `Machine.stepNeChannelReduce`. -/
def decodeNeChannelReduceOp (info : HwxInfo) (ws : Array DecodedWrite) : Except String DecodedTaskOp := do
  if let some w := ws.find? (fun w => !neChannelReduceRegs.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the NE channel reduce register set"
  let (cin, h, w) ← decodeNeChannelReduceDims ws
  if (← reg ws regTargetCfg "targetCfg") != targetCfgValue info.target then
    unsupported s!"NE channel reduce targetCfg != {toHex (targetCfgValue info.target).toNat}"
  let chanCount := (← decodeFieldChecked neChanReduceGroupsLayout (← reg ws regDwGroups "dwGroups") "chanCount").toNat
  if chanCount != cin then
    .error s!"NE channel reduce: dwGroups chanCount={chanCount} != Cin={cin}"
  let neCom ← reg ws regNeCommon "neCommon"
  if (← decodeFieldChecked neCommonLayout neCom "kind") != 0 ||
     (← decodeFieldChecked neCommonLayout neCom "wide3x3") != 0 then
    unsupported "NE channel reduce neCommon kind != 0 or wide3x3 != 0"
  if (← decodeFieldChecked neTileLayout (← reg ws regNeTile "neTile") "ocg") != 3 then
    unsupported "NE channel reduce neTile ocg != 3"
  let th ← decodeTh ws h
  if let some s2 := ws.find? (·.byteAddr == regSrc2Cfg) then
    if s2.value != src2CfgValue then unsupported "enabled second source port"
  let kind ← decodeNeChannelReduceKind ws
  let src ← decodeSrcMemPort info ws regSrc1Cfg "src1Cfg"
    regSrc1Base regSrc1ChanStride regSrc1RowStride
    regSrc1Fmt regSrc1BaseLo regSrc1BaseHi regSrc1DmaRowStride regSrc1DmaPlaneStride
    cin h w "source port"
  let dst ← decodeResMemPort info ws 1 h w "result port"
  checkSrcDstDisjoint src cin h w dst 1 h w "NE channel reduce task"
  let srcStage? ← decodeSrcStage ws true src h th regSrc1Base regSrc1RowStride "source port"
  let dstStage? ← decodeResStage ws true dst 1 w th "result port"
  checkIntraTaskL2 (poolL2Accesses src cin h w dst 1 h w srcStage? dstStage?)
  pure (.neChannelReduce cin h w kind src dst srcStage? dstStage?)

/-- Statically decode a generalized 4D weightless NE view/copy/transpose task (`.neView`, `D = 1`),
    performing the exact register/port/disjointness/staging checks of `Machine.stepNeView`. -/
def decodeNeViewOp (info : HwxInfo) (ws : Array DecodedWrite) : Except String DecodedTaskOp := do
  if let some w := ws.find? (fun w => !neViewRegs.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the NE view register set"
  let (batchN, c, h, w) ← decodeNeViewDims ws
  let th ← decodeTh ws h
  let ctrl ← decodeNeViewCtrl info.target ws c w
  if let some s2 := ws.find? (·.byteAddr == regSrc2Cfg) then
    if s2.value != src2CfgValue then unsupported "enabled second source port"
  let (outC, outW) := if ctrl.transposeCW then (w, c) else (c, w)
  let src ← decodeNeViewSrcPort info ws batchN c h w
  let dst ← decodeNeViewDstPort info ws batchN c h w ctrl.transposeCW
  checkNeViewSrcDstDisjoint src batchN c h w dst outC outW
  let srcStage? ← decodeNeViewSrcStage ws src c w th ctrl
  let dstStage? ← decodeNeViewDstStage info.target ws dst c w th ctrl
  checkIntraTaskL2 (neViewL2Accesses src dst batchN c h w outC outW srcStage? dstStage?)
  pure (.neView batchN c h w ctrl.transposeCW src dst srcStage? dstStage?)

/-- Statically decode a dynamic runtime-kernel NE MatMul task (`.neMatmul`),
    performing the exact register/port/disjointness/staging checks of `Machine.stepNeMatmul`. -/
def decodeNeMatmulOp (info : HwxInfo) (totalTasks taskId : Nat)
    (ws : Array DecodedWrite) : Except String DecodedTaskOp := do
  if let some w := ws.find? (fun w => !neMatmulRegs.contains w.byteAddr) then
    unsupported s!"register {toHex w.byteAddr} outside the NE MatMul register set"
  if let some w := ws.find? (fun w => info.relocPatchOffsets.contains w.payloadOffset.toUInt32) then
    .error s!"neMatmul register {toHex w.byteAddr} must not carry a Mach-O __KERN_0 relocation"
  let (b, m, k, n) ← decodeNeMatmulDims ws
  let isLast := taskId + 1 == totalTasks
  let ctrl ← decodeNeMatmulCtrl info.target ws taskId isLast b m n
  if let some s2 := ws.find? (·.byteAddr == regSrc2Cfg) then
    if s2.value != src2CfgValue then unsupported "enabled second source port"
  let kern ← decodeNeMatmulKernPort info ws taskId isLast b m k
  let src ← decodeNeMatmulSrcPort info ws b k n
  let dst ← decodeNeMatmulDstPort info ws b m n
  checkNeMatmulDisjoint kern src dst b m k n
  let srcStage? ← decodeNeMatmulSrcStage ws src k n ctrl.stripW
  let dstStage? ← decodeNeMatmulDstStage info.target ws dst m n ctrl
  checkIntraTaskL2 (neMatmulL2Accesses src dst b m k n srcStage? dstStage?)
  pure (.neMatmul b m k n ctrl.scaleBits kern src dst srcStage? dstStage?)

/-- Statically decode one PE, standalone NE activation, NE view, NE MatMul, fp16 NE convolution,
    PE/NE pooling, PE reduction, or NE channel reduction task, performing the exact dispatch
    and validation of `Machine.stepTask`. -/
def decodeTaskOp (hwx : ByteArray) (info : HwxInfo) (totalTasks taskId : Nat)
    (task : DecodedTask) : Except String DecodedTaskOp := do
  let ws := task.writes
  if !(ws.map (·.byteAddr)).toList.Nodup then .error "duplicate register write"
  match classifyTask task with
  | .peOp =>
    let mode ← decodeFieldChecked peCommonLayout (← reg ws regPeCommon "peCommon") "mode"
    if mode == peCommonTwoSrcValue then decodeTwoSrcOp info ws
    else if mode != peCommonOneSrcValue then unsupported s!"PE mode {toHex mode.toNat}"
    else match ws.find? (·.byteAddr == regPeOp) with
      | none =>
        let inScale ← chainConst (α := F16Exact) ws regPeInScale "peInScale"
        let bias ← chainConst (α := F16Exact) ws regPeBias "peBias"
        let scale ← chainConst (α := F16Exact) ws regPeScale "peScale"
        if inScale.isNone && bias.isNone && scale.isNone then
          .error "PE chain task without a constant"
        decodeOneSrcOp info ws chainRegs false (peF16Chain inScale bias scale)
      | some w =>
        if w.value == peOpAbsValue then decodeOneSrcOp info ws knownRegs false (peF16Unary .abs)
        else if w.value == peOpSquareValue then decodeOneSrcOp info ws knownRegs false (peF16Unary .square)
        else unsupported s!"peOp {toHex w.value.toNat}"
  | .neAct =>
    if (← decodeFieldChecked dwGroupsLayout (← reg ws regDwGroups "dwGroups") "perGroupIn") != 1 then
      unsupported "NE activation dwGroups perGroupIn != 1"
    let neCom ← reg ws regNeCommon "neCommon"
    if (← decodeFieldChecked neCommonLayout neCom "kind") != 0 ||
       (← decodeFieldChecked neCommonLayout neCom "wide3x3") != 0 then
      unsupported "NE activation neCommon kind != 0 or wide3x3 != 0"
    if (← decodeFieldChecked neTileLayout (← reg ws regNeTile "neTile") "ocg") != 0 then
      unsupported "NE activation neTile ocg != 0"
    let neOp ← reg ws regNeOp "neOp"
    let noShift ← decodeFieldChecked neActOpLayout neOp "noShift"
    let relu ← decodeFieldChecked neActOpLayout neOp "relu"
    let lut ← decodeFieldChecked neActOpLayout neOp "lut"
    if relu == 1 && lut == 1 then
      unsupported "NE activation with both relu and lut enabled"
    let neScaleVal ← decodeFieldChecked neScaleLayout (← reg ws regNeScale "neScale") "val"
    if lut == 0 && relu == 0 then
      if noShift != 1 then unsupported "non-LUT NE activation with input shift enabled"
      if neScaleVal != fp16OneBits then unsupported "NE activation pre-LUT scale != 1.0"
      decodeOneSrcOp info ws neActRegs true neNorm
    else if lut == 0 && relu == 1 then
      if noShift != 1 then unsupported "NE relu activation with input shift enabled"
      if neScaleVal != fp16OneBits then unsupported "NE activation pre-LUT scale != 1.0"
      decodeOneSrcOp info ws neActRegs true neRelu
    else if lut == 1 && relu == 0 then
      let preScale := neScaleVal.toUInt16
      if !neIsFiniteNorm preScale then
        unsupported s!"NE LUT pre-LUT scale {toHex preScale.toNat} is not finite normalized fp16"
      let tbl ← decodeLutTableAt hwx info ws taskId (taskId + 1 == totalTasks)
      if noShift == 1 then
        decodeOneSrcOp info ws neActLutRegs true (fun u => tbl.eval preScale none u false)
      else
        if (← decodeFieldChecked neActShiftEnLayout (← reg ws regNeActShiftEn "neActShiftEn") "enable") != 1 then
          unsupported "NE LUT input shift enabled without neActShiftEn = 1"
        let shiftVal ← decodeFieldChecked scalarBiasLayout (← reg ws regScalarBias "scalarBias") "val"
        let shiftBits := shiftVal.toUInt16
        if !neIsFiniteNorm shiftBits then
          unsupported s!"NE LUT input shift {toHex shiftBits.toNat} is not finite normalized fp16"
        decodeOneSrcOp info ws neActLutShiftRegs true (fun u => tbl.eval preScale (some shiftBits) u false)
    else
      unsupported "NE activation neOp mode"
  | .neView =>
    decodeNeViewOp info ws
  | .neMatmul =>
    decodeNeMatmulOp info totalTasks taskId ws
  | .neConv =>
    decodeNeConvOp hwx info totalTasks taskId ws
  | .pePool =>
    decodePePoolOp info ws
  | .nePool =>
    decodeNePoolOp info ws
  | .peReduce =>
    decodePeReduceOp info ws
  | .neChannelReduce =>
    decodeNeChannelReduceOp info ws
  | .unknown =>
    unsupported "task is not a PE elementwise, standalone NE activation, NE view, NE matmul, fp16 NE conv, PE/NE pool, or PE/NE reduce task"

/-- Recursively decode a task list starting at `taskId`. -/
def decodeProgramOpsFrom (hwx : ByteArray) (info : HwxInfo) (totalTasks : Nat) :
    Nat → List DecodedTask → Except String (List DecodedTaskOp)
  | _, [] => .ok []
  | taskId, task :: rest => do
    let op ← decodeTaskOp hwx info totalTasks taskId task
    let ops ← decodeProgramOpsFrom hwx info totalTasks (taskId + 1) rest
    pure (op :: ops)

/-- Statically decode every task `i < tasks.size` via `decodeTaskOp hwx info tasks.size i tasks[i]!`. -/
def decodeProgramOps (hwx : ByteArray) (info : HwxInfo) (tasks : Array DecodedTask) :
    Except String (Array DecodedTaskOp) :=
  (decodeProgramOpsFrom hwx info tasks.size 0 tasks.toList).map List.toArray

-- ============================================================================
-- 2. Concrete 4-Micro-Op Machine Semantics (`MicroProgState`, `machineMicroStep`)
-- ============================================================================

/-- Concrete 4-micro-op machine state extending `ProgState` with per-task staged source
    buffers (`src1Buf`, `src2Buf`) and pending DRAM result writeback buffers (`resBuf`). -/
structure MicroProgState where
  prog : ProgState
  src1Buf : Nat → Option (Nat → Nat → Nat → Option UInt16)
  src2Buf : Nat → Option (Nat → Nat → Nat → Option UInt16)
  resBuf  : Nat → Option (Nat → Nat → Nat → Option UInt16)

/-- Initial micro-op machine state from an initial `ProgState`. -/
def initMicroProgState (st0 : ProgState) : MicroProgState :=
  { prog := st0
    src1Buf := fun _ => none
    src2Buf := fun _ => none
    resBuf  := fun _ => none }

/-- Canonical error string for `machineMicroStep`, ensuring `FootprintRespecting` holds
    identically across all states even when two non-conflicting micro-ops both error. -/
def microOpErr : String := "machine micro-op error"

/-- Evaluate a single output pixel of an NE convolution kernel (fp16, palettized, or quantized integer). -/
def evalNeConvKernelPixel (hin win cinW kh kw sy sx pt pl : Nat) (isDw : Bool)
    (kern : DecodedNeConvKernel) (readIn : Nat → Nat → Nat → UInt16) (oc oy ox : Nat)
    (hx : Nat := 1) (vy : Nat := 1) : UInt16 :=
  let taps := kh * kw
  let biasAt (lane : Nat) : UInt16 := kern.bias.getD lane 0x0000
  match kern.quant? with
  | none =>
    let weightAt (lane ci tp : Nat) : UInt16 := kern.weights.getD ((lane * cinW + ci) * taps + tp) 0x0000
    let qy := oy / vy
    let py := oy % vy
    let qx := ox / hx
    let px := ox % hx
    let lane := (oc * vy + py) * hx + px
    neConvPostOp kern.relu kern.lut? kern.neScale
      (evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw readIn
        (fun _ ci tp => weightAt lane ci tp) (fun _ => biasAt lane) oc qy qx kern.edgePad)
  | some (.pal _ _ _) =>
    let weightAt (oc ci tp : Nat) : UInt16 := kern.weights.getD ((oc * cinW + ci) * taps + tp) 0x0000
    neConvPostOp kern.relu kern.lut? kern.neScale
      (evalNeConvPixel hin win cinW kh kw sy sx pt pl isDw readIn weightAt biasAt oc oy ox)
  | some (.int wKind hasZP biasInKernel codes scales scalePexp zeroPoints biasShift) =>
    let codeAt (oc ci tp : Nat) : UInt8 := codes.getD ((oc * cinW + ci) * taps + tp) 0
    let zpAt (oc : Nat) : UInt8 := zeroPoints.getD oc 0
    let scaleAt (oc : Nat) : UInt16 := scales.getD oc 0x3c00
    neConvPostOp kern.relu kern.lut? fp16OneBits.toUInt16
      (evalNeConvQuantIntPixel hin win cinW kh kw pt pl wKind hasZP biasInKernel
        scalePexp biasShift false readIn codeAt zpAt scaleAt biasAt oc oy ox)

/-- Concrete 4-micro-op transition semantics matching `Machine.stepTask` and the
    4-phase hardware execution model (`s1`, `s2`, `c`, `r`). -/
def machineMicroStep (ops : Array DecodedTaskOp) (m : MicroOp) (s : MicroProgState) :
    Except String MicroProgState :=
  match ops[m.task]? with
  | none => .ok s
  | some op =>
    match m, op with
    | .s1 t, .oneSrc c h w src _ srcStage? _ _ =>
      match s.prog.readBuf src.target with
      | .error _ => .error microOpErr
      | .ok srcBuf =>
        let read (ch y x : Nat) : Option UInt16 :=
          if ch < c ∧ y < h ∧ x < w then
            srcBuf.getD (src.port.offset ch y x / 2) none
          else none
        if !allCoords c h w (fun ch y x => (read ch y x).isSome) then
          .error microOpErr
        else
          .ok { s with
            prog := { s.prog with l2 := poisonRanges s.prog.l2 srcStage?.toList }
            src1Buf := fun k => if k == t then some read else s.src1Buf k }
    | .s2 _, .oneSrc _ _ _ _ _ _ _ _ =>
      .ok s
    | .c t, .oneSrc c h w _ dst _ dstStage? f =>
      match s.src1Buf t with
      | none => .error microOpErr
      | some read =>
        let outVal (ch y x : Nat) : Option UInt16 :=
          if ch < c ∧ y < h ∧ x < w then (read ch y x).map f else none
        match dst.target with
        | .l2 =>
          .ok { s with
            prog := { s.prog with l2 := writeRegion s.prog.l2 dst.port c h w (dst.port.extent c h w) outVal } }
        | _ =>
          .ok { s with
            prog := { s.prog with l2 := poisonRanges s.prog.l2 dstStage?.toList }
            resBuf := fun k => if k == t then some outVal else s.resBuf k }
    | .r t, .oneSrc c h w _ dst _ _ _ =>
      match dst.target with
      | .l2 => .ok s
      | tgt =>
        match s.resBuf t with
        | none => .error microOpErr
        | some outVal =>
          match s.prog.writeBuf tgt dst.port c h w outVal with
          | .error _ => .error microOpErr
          | .ok prog' => .ok { s with prog := prog' }
    | .s1 t, .twoSrc c h w c1 h1 w1 _ _ _ src1 _ _ src1Stage? _ _ _ =>
      match s.prog.readBuf src1.target with
      | .error _ => .error microOpErr
      | .ok buf1 =>
        let read1 (ch y x : Nat) : Option UInt16 :=
          if ch < c ∧ y < h ∧ x < w then
            buf1.getD (src1.port.offset (bcastIdx c1 ch) (bcastIdx h1 y) (bcastIdx w1 x) / 2) none
          else none
        if !allCoords c h w (fun ch y x => (read1 ch y x).isSome) then
          .error microOpErr
        else
          .ok { s with
            prog := { s.prog with l2 := poisonRanges s.prog.l2 src1Stage?.toList }
            src1Buf := fun k => if k == t then some read1 else s.src1Buf k }
    | .s2 t, .twoSrc c h w _ _ _ c2 h2 w2 _ src2 _ _ src2Stage? _ _ =>
      match s.prog.readBuf src2.target with
      | .error _ => .error microOpErr
      | .ok buf2 =>
        let read2 (ch y x : Nat) : Option UInt16 :=
          if ch < c ∧ y < h ∧ x < w then
            buf2.getD (src2.port.offset (bcastIdx c2 ch) (bcastIdx h2 y) (bcastIdx w2 x) / 2) none
          else none
        if !allCoords c h w (fun ch y x => (read2 ch y x).isSome) then
          .error microOpErr
        else
          .ok { s with
            prog := { s.prog with l2 := poisonRanges s.prog.l2 src2Stage?.toList }
            src2Buf := fun k => if k == t then some read2 else s.src2Buf k }
    | .c t, .twoSrc c h w _ _ _ _ _ _ _ _ dst _ _ dstStage? bop =>
      match s.src1Buf t, s.src2Buf t with
      | some read1, some read2 =>
        let outVal (ch y x : Nat) : Option UInt16 :=
          if ch < c ∧ y < h ∧ x < w then
            (read1 ch y x).bind fun a => (read2 ch y x).map fun b => peF16Binary bop a b
          else none
        match dst.target with
        | .l2 =>
          .ok { s with
            prog := { s.prog with l2 := writeRegion s.prog.l2 dst.port c h w (dst.port.extent c h w) outVal } }
        | _ =>
          .ok { s with
            prog := { s.prog with l2 := poisonRanges s.prog.l2 dstStage?.toList }
            resBuf := fun k => if k == t then some outVal else s.resBuf k }
      | _, _ => .error microOpErr
    | .r t, .twoSrc c h w _ _ _ _ _ _ _ _ dst _ _ _ _ =>
      match dst.target with
      | .l2 => .ok s
      | tgt =>
        match s.resBuf t with
        | none => .error microOpErr
        | some outVal =>
          match s.prog.writeBuf tgt dst.port c h w outVal with
          | .error _ => .error microOpErr
          | .ok prog' => .ok { s with prog := prog' }
    | .s1 t, .neConv cin hin win _ _ _ _ _ _ _ _ _ _ _ src _ srcStage? _ _ _ =>
      match s.prog.readBuf src.target with
      | .error _ => .error microOpErr
      | .ok srcBuf =>
        let readOpt (ch y x : Nat) : Option UInt16 :=
          if ch < cin ∧ y < hin ∧ x < win then
            srcBuf.getD (src.port.offset ch y x / 2) none
          else none
        if !allCoords cin hin win (fun ch y x => (readOpt ch y x).isSome) then
          .error microOpErr
        else
          .ok { s with
            prog := { s.prog with l2 := poisonRanges s.prog.l2 srcStage?.toList }
            src1Buf := fun k => if k == t then some readOpt else s.src1Buf k }
    | .s2 _, .neConv _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      .ok s
    | .c t, .neConv cin hin win cout hout wout kh kw sy sx pt pl isDw kern _ dst _ dstStage? hx vy =>
      match s.src1Buf t with
      | none => .error microOpErr
      | some readOpt =>
        let cinW := if isDw then 1 else cin
        let readIn (ch y x : Nat) : UInt16 := (readOpt ch y x).getD 0x0000
        let outVal (oc oy ox : Nat) : Option UInt16 :=
          if oc < cout ∧ oy < hout ∧ ox < wout then
            some (evalNeConvKernelPixel hin win cinW kh kw sy sx pt pl isDw kern readIn oc oy ox hx vy)
          else none
        match dst.target with
        | .l2 =>
          .ok { s with
            prog := { s.prog with l2 := writeRegion s.prog.l2 dst.port cout hout wout (dst.port.extent cout hout wout) outVal } }
        | _ =>
          .ok { s with
            prog := { s.prog with l2 := poisonRanges s.prog.l2 dstStage?.toList }
            resBuf := fun k => if k == t then some outVal else s.resBuf k }
    | .r t, .neConv _ _ _ cout hout wout _ _ _ _ _ _ _ _ _ dst _ _ _ _ =>
      match dst.target with
      | .l2 => .ok s
      | tgt =>
        match s.resBuf t with
        | none => .error microOpErr
        | some outVal =>
          match s.prog.writeBuf tgt dst.port cout hout wout outVal with
          | .error _ => .error microOpErr
          | .ok prog' => .ok { s with prog := prog' }
    | .s1 t, .pePool cin hin win _ _ _ _ _ _ _ _ _ _ src _ srcStage? _ =>
      match s.prog.readBuf src.target with
      | .error _ => .error microOpErr
      | .ok srcBuf =>
        let readOpt (ch y x : Nat) : Option UInt16 :=
          if ch < cin ∧ y < hin ∧ x < win then
            srcBuf.getD (src.port.offset ch y x / 2) none
          else none
        if !allCoords cin hin win (fun ch y x => (readOpt ch y x).isSome) then
          .error microOpErr
        else
          .ok { s with
            prog := { s.prog with l2 := poisonRanges s.prog.l2 srcStage?.toList }
            src1Buf := fun k => if k == t then some readOpt else s.src1Buf k }
    | .s2 _, .pePool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      .ok s
    | .c t, .pePool _ hin win cout hout wout kh kw sy sx pt pl kind _ dst _ dstStage? =>
      match s.src1Buf t with
      | none => .error microOpErr
      | some readOpt =>
        let readIn (ch y x : Nat) : UInt16 := (readOpt ch y x).getD 0x0000
        let outVal (ch oy ox : Nat) : Option UInt16 :=
          if ch < cout ∧ oy < hout ∧ ox < wout then
            some (evalPePoolPixel hin win kh kw sy sx pt pl kind readIn ch oy ox)
          else none
        match dst.target with
        | .l2 =>
          .ok { s with
            prog := { s.prog with l2 := writeRegion s.prog.l2 dst.port cout hout wout (dst.port.extent cout hout wout) outVal } }
        | _ =>
          .ok { s with
            prog := { s.prog with l2 := poisonRanges s.prog.l2 dstStage?.toList }
            resBuf := fun k => if k == t then some outVal else s.resBuf k }
    | .r t, .pePool _ _ _ cout hout wout _ _ _ _ _ _ _ _ dst _ _ =>
      match dst.target with
      | .l2 => .ok s
      | tgt =>
        match s.resBuf t with
        | none => .error microOpErr
        | some outVal =>
          match s.prog.writeBuf tgt dst.port cout hout wout outVal with
          | .error _ => .error microOpErr
          | .ok prog' => .ok { s with prog := prog' }
    | .s1 t, .nePool cin hin win _ _ _ _ _ _ _ _ _ _ src _ srcStage? _ =>
      match s.prog.readBuf src.target with
      | .error _ => .error microOpErr
      | .ok srcBuf =>
        let readOpt (ch y x : Nat) : Option UInt16 :=
          if ch < cin ∧ y < hin ∧ x < win then
            srcBuf.getD (src.port.offset ch y x / 2) none
          else none
        if !allCoords cin hin win (fun ch y x => (readOpt ch y x).isSome) then
          .error microOpErr
        else
          .ok { s with
            prog := { s.prog with l2 := poisonRanges s.prog.l2 srcStage?.toList }
            src1Buf := fun k => if k == t then some readOpt else s.src1Buf k }
    | .s2 _, .nePool _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      .ok s
    | .c t, .nePool _ hin win cout hout wout kh kw sy sx pt pl kind _ dst _ dstStage? =>
      match s.src1Buf t with
      | none => .error microOpErr
      | some readOpt =>
        let readIn (ch y x : Nat) : UInt16 := (readOpt ch y x).getD 0x0000
        let outVal (ch oy ox : Nat) : Option UInt16 :=
          if ch < cout ∧ oy < hout ∧ ox < wout then
            some (evalNePoolPixel hin win kh kw sy sx pt pl kind readIn ch oy ox)
          else none
        match dst.target with
        | .l2 =>
          .ok { s with
            prog := { s.prog with l2 := writeRegion s.prog.l2 dst.port cout hout wout (dst.port.extent cout hout wout) outVal } }
        | _ =>
          .ok { s with
            prog := { s.prog with l2 := poisonRanges s.prog.l2 dstStage?.toList }
            resBuf := fun k => if k == t then some outVal else s.resBuf k }
    | .r t, .nePool _ _ _ cout hout wout _ _ _ _ _ _ _ _ dst _ _ =>
      match dst.target with
      | .l2 => .ok s
      | tgt =>
        match s.resBuf t with
        | none => .error microOpErr
        | some outVal =>
          match s.prog.writeBuf tgt dst.port cout hout wout outVal with
          | .error _ => .error microOpErr
          | .ok prog' => .ok { s with prog := prog' }
    | .s1 t, .peReduce sN sC sH sD w _ src _ srcStage? _ =>
      match s.prog.readBuf src.target with
      | .error _ => .error microOpErr
      | .ok srcBuf =>
        let readOpt (nc hd x : Nat) : Option UInt16 :=
          if nc < sN * sC ∧ hd < sH * sD ∧ x < w then
            srcBuf.getD (src.offset (nc / sC) (nc % sC) (hd / sD) (hd % sD) x / 2) none
          else none
        if !allCoords (sN * sC) (sH * sD) w (fun nc hd x => (readOpt nc hd x).isSome) then
          .error microOpErr
        else
          .ok { s with
            prog := { s.prog with l2 := poisonRanges s.prog.l2 srcStage?.toList }
            src1Buf := fun k => if k == t then some readOpt else s.src1Buf k }
    | .s2 _, .peReduce _ _ _ _ _ _ _ _ _ _ =>
      .ok s
    | .c t, .peReduce sN sC sH sD w kind _ dst _ dstStage? =>
      match s.src1Buf t with
      | none => .error microOpErr
      | some readOpt =>
        let outVal (n c : Nat) : Option UInt16 :=
          if n < sN ∧ c < sC then
            let readIn (h d x : Nat) : UInt16 := (readOpt (n * sC + c) (h * sD + d) x).getD 0x0000
            some (evalPeReduceCell sH sD w kind readIn)
          else none
        match dst.target with
        | .l2 =>
          .ok { s with
            prog := { s.prog with l2 := writePeRedDstRegion s.prog.l2 dst sN sC (dst.extent sN sC) outVal } }
        | _ =>
          let outVal3 (n c _ : Nat) : Option UInt16 := outVal n c
          .ok { s with
            prog := { s.prog with l2 := poisonRanges s.prog.l2 dstStage?.toList }
            resBuf := fun k => if k == t then some outVal3 else s.resBuf k }
    | .r t, .peReduce sN sC _ _ _ _ _ dst _ _ =>
      match dst.target with
      | .l2 => .ok s
      | _ =>
        match s.resBuf t with
        | none => .error microOpErr
        | some outVal3 =>
          match s.prog.writePeRedBuf dst sN sC (fun n c => outVal3 n c 0) with
          | .error _ => .error microOpErr
          | .ok prog' => .ok { s with prog := prog' }
    | .s1 t, .neChannelReduce cin h w _ src _ srcStage? _ =>
      match s.prog.readBuf src.target with
      | .error _ => .error microOpErr
      | .ok srcBuf =>
        let readOpt (ch y x : Nat) : Option UInt16 :=
          if ch < cin ∧ y < h ∧ x < w then
            srcBuf.getD (src.port.offset ch y x / 2) none
          else none
        if !allCoords cin h w (fun ch y x => (readOpt ch y x).isSome) then
          .error microOpErr
        else
          .ok { s with
            prog := { s.prog with l2 := poisonRanges s.prog.l2 srcStage?.toList }
            src1Buf := fun k => if k == t then some readOpt else s.src1Buf k }
    | .s2 _, .neChannelReduce _ _ _ _ _ _ _ _ =>
      .ok s
    | .c t, .neChannelReduce cin h w kind _ dst _ dstStage? =>
      match s.src1Buf t with
      | none => .error microOpErr
      | some readOpt =>
        let readIn (ch y x : Nat) : UInt16 := (readOpt ch y x).getD 0x0000
        let outVal (ch oy ox : Nat) : Option UInt16 :=
          if ch < 1 ∧ oy < h ∧ ox < w then
            some (evalNeChannelReducePixel cin kind readIn oy ox)
          else none
        match dst.target with
        | .l2 =>
          .ok { s with
            prog := { s.prog with l2 := writeRegion s.prog.l2 dst.port 1 h w (dst.port.extent 1 h w) outVal } }
        | _ =>
          .ok { s with
            prog := { s.prog with l2 := poisonRanges s.prog.l2 dstStage?.toList }
            resBuf := fun k => if k == t then some outVal else s.resBuf k }
    | .r t, .neChannelReduce _ h w _ _ dst _ _ =>
      match dst.target with
      | .l2 => .ok s
      | tgt =>
        match s.resBuf t with
        | none => .error microOpErr
        | some outVal =>
          match s.prog.writeBuf tgt dst.port 1 h w outVal with
          | .error _ => .error microOpErr
          | .ok prog' => .ok { s with prog := prog' }
    | .s1 t, .neView batchN c h w _ src _ srcStage? _ =>
      match s.prog.readBuf src.target with
      | .error _ => .error microOpErr
      | .ok srcBuf =>
        let readOpt (nc y x : Nat) : Option UInt16 :=
          if nc < batchN * c ∧ y < h ∧ x < w then
            srcBuf.getD (src.offset (nc / c) (nc % c) y x / 2) none
          else none
        if !allCoords (batchN * c) h w (fun nc y x => (readOpt nc y x).isSome) then
          .error microOpErr
        else
          .ok { s with
            prog := { s.prog with l2 := poisonRanges s.prog.l2 srcStage?.toList }
            src1Buf := fun k => if k == t then some readOpt else s.src1Buf k }
    | .s2 _, .neView _ _ _ _ _ _ _ _ _ =>
      .ok s
    | .c t, .neView batchN c h w transposeCW _ dst _ dstStage? =>
      match s.src1Buf t with
      | none => .error microOpErr
      | some readOpt =>
        let (outC, outW) := if transposeCW then (w, c) else (c, w)
        let outVal (ni oc y ox : Nat) : Option UInt16 :=
          if ni < batchN ∧ oc < outC ∧ y < h ∧ ox < outW then
            let (ic, ix) := if transposeCW then (ox, oc) else (oc, ox)
            (readOpt (ni * c + ic) y ix).map neNorm
          else none
        match dst.target with
        | .l2 =>
          .ok { s with
            prog := { s.prog with
              l2 := writeNeViewDstRegion s.prog.l2 dst batchN outC h outW (dst.extent batchN outC h outW) outVal } }
        | _ =>
          let outVal3 (nc y ox : Nat) : Option UInt16 := outVal (nc / outC) (nc % outC) y ox
          .ok { s with
            prog := { s.prog with l2 := poisonRanges s.prog.l2 dstStage?.toList }
            resBuf := fun k => if k == t then some outVal3 else s.resBuf k }
    | .r t, .neView batchN c h w transposeCW _ dst _ _ =>
      match dst.target with
      | .l2 => .ok s
      | _ =>
        match s.resBuf t with
        | none => .error microOpErr
        | some outVal3 =>
          let (outC, outW) := if transposeCW then (w, c) else (c, w)
          match s.prog.writeNeViewBuf dst batchN outC h outW (fun ni oc y ox => outVal3 (ni * outC + oc) y ox) with
          | .error _ => .error microOpErr
          | .ok prog' => .ok { s with prog := prog' }
    | .s1 t, .neMatmul b m k n _ kern src _ srcStage? _ =>
      match s.prog.readBuf kern.target with
      | .error _ => .error microOpErr
      | .ok kernBuf =>
        let readAOpt (bi mi ki : Nat) : Option UInt16 :=
          if bi < b ∧ mi < m ∧ ki < k then
            kernBuf.getD (kern.offset bi mi ki / 2) none
          else none
        if !allCoords b m k (fun bi mi ki => (readAOpt bi mi ki).isSome) then
          .error microOpErr
        else
          match s.prog.readBuf src.target with
          | .error _ => .error microOpErr
          | .ok srcBuf =>
            let readBOpt (bi ki ni : Nat) : Option UInt16 :=
              if bi < b ∧ ki < k ∧ ni < n then
                srcBuf.getD (src.offset bi ki ni / 2) none
              else none
            if !allCoords b k n (fun bi ki ni => (readBOpt bi ki ni).isSome) then
              .error microOpErr
            else
              .ok { s with
                prog := { s.prog with l2 := poisonRanges s.prog.l2 srcStage?.toList }
                src1Buf := fun idx => if idx == t then some readBOpt else s.src1Buf idx
                src2Buf := fun idx => if idx == t then some readAOpt else s.src2Buf idx }
    | .s2 _, .neMatmul _ _ _ _ _ _ _ _ _ _ =>
      .ok s
    | .c t, .neMatmul b m k n scaleBits _ _ dst _ dstStage? =>
      match s.src1Buf t, s.src2Buf t with
      | some readBOpt, some readAOpt =>
        let outVal (bi mi ni : Nat) : Option UInt16 :=
          if bi < b ∧ mi < m ∧ ni < n then
            some (evalNeMatmulCell k scaleBits
              (fun ki => (readAOpt bi mi ki).getD 0x0000)
              (fun ki => (readBOpt bi ki ni).getD 0x0000))
          else none
        match dst.target with
        | .l2 =>
          .ok { s with
            prog := { s.prog with
              l2 := writeNeMatmulDstRegion s.prog.l2 dst b m n (dst.extent b m n) outVal } }
        | _ =>
          .ok { s with
            prog := { s.prog with l2 := poisonRanges s.prog.l2 dstStage?.toList }
            resBuf := fun idx => if idx == t then some outVal else s.resBuf idx }
      | _, _ => .error microOpErr
    | .r t, .neMatmul b m _ n _ _ _ dst _ _ =>
      match dst.target with
      | .l2 => .ok s
      | _ =>
        match s.resBuf t with
        | none => .error microOpErr
        | some outVal =>
          match s.prog.writeNeMatmulBuf dst b m n outVal with
          | .error _ => .error microOpErr
          | .ok prog' => .ok { s with prog := prog' }

/-- Execute a multi-task HWX program along an arbitrary concurrent micro-op trace `tr`
    using the concrete fp16 4-micro-op machine semantics `machineMicroStep`. -/
def runProgramConcurrent (hwx : ByteArray) (info : HwxInfo) (inputs : Array (Surface UInt16))
    (tr : List MicroOp) : Except String (Array (Surface UInt16)) := do
  let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target text
  if tasks.size < 1 then .error "program has no task"
  let ins := info.surfaces.filter (·.direction == .input)
  let outs := info.surfaces.filter (·.direction == .output)
  if !(ins.map (·.sect.addr)).toList.Nodup then .error "duplicate input surface VM address"
  if !(outs.map (·.sect.addr)).toList.Nodup then .error "duplicate output surface VM address"
  if inputs.size != ins.size then
    .error s!"{inputs.size} input surfaces given, the program has {ins.size}"
  if !(ins.zip inputs).all (fun p => p.2.size == p.1.span.toNat / 2) then
    .error "an input surface does not have the cell count of its HWX surface"
  let st0 : ProgState := {
    inputs := ins.zip inputs
    outputs := outs.map fun s => (s, Array.replicate (s.span.toNat / 2) none)
    l2 := #[]
    scratch := #[]
  }
  let ops ← decodeProgramOps hwx info tasks
  let mst ← evalMicroTrace (machineMicroStep ops) tr (initMicroProgState st0)
  pure (mst.prog.outputs.map Prod.snd)

-- ============================================================================
-- 2b. Aliased-BO Buffer-Donation Concurrent Machine Semantics
-- ============================================================================

/-- Concrete 4-micro-op machine state with BO-aliased buffer donations (`(inIdx, outIdx)`):
    for every donated pair `(inIdx, outIdx)`, `inputs[inIdx]` and `outputs[outIdx]` alias the
    exact same mutable `Surface UInt16` initialized to `inputs[inIdx]`. Writes (`r i`) to
    `outputs[outIdx]` overwrite that shared buffer in place and are immediately visible to any
    subsequent read of `inputs[inIdx]`. -/
structure DonatedMicroState where
  base : MicroProgState
  donations : List (Nat × Nat)

/-- Synchronize every donated input surface `inIdx` to mirror the current state of its aliased
    mutable output surface `outIdx`. When `donations = []`, leaves `prog` unchanged. -/
def syncDonatedInputs (donations : List (Nat × Nat)) (prog : ProgState) : ProgState :=
  let newInputs := Array.ofFn (n := prog.inputs.size) fun ii =>
    let orig := prog.inputs[ii]
    match donations.find? (fun d => d.1 == ii.val && d.2 < prog.outputs.size) with
    | some (_, outIdx) =>
      if h : outIdx < prog.outputs.size then (orig.1, prog.outputs[outIdx].2) else orig
    | none => orig
  { prog with inputs := newInputs }

/-- Single micro-op transition under aliased-BO buffer-donation semantics. -/
def donatedMicroStep (ops : Array DecodedTaskOp) (m : MicroOp) (s : DonatedMicroState) :
    Except String DonatedMicroState := do
  let base' ← machineMicroStep ops m s.base
  let prog' := match m with
    | .r _ => syncDonatedInputs s.donations base'.prog
    | _ => base'.prog
  pure { s with base := { base' with prog := prog' } }

/-- Execute a multi-task HWX program along an arbitrary concurrent micro-op trace `tr` under
    aliased-BO buffer-donation semantics. For each donated pair `(inIdx, outIdx)` with
    `inIdx < inputs.size` and `outIdx < outputs.size`, `inputs[inIdx]` and `outputs[outIdx]`
    share a single mutable `Surface UInt16` initialized to `inputs[inIdx]`. When `donations = []`,
    matches `runProgramConcurrent` identically. -/
def runProgramConcurrentDonated (hwx : ByteArray) (info : HwxInfo)
    (donations : List (Nat × Nat)) (inputs : Array (Machine.Surface UInt16))
    (tr : List MicroOp) : Except String (Array (Machine.Surface UInt16)) := do
  let text ← readSlice hwx info.textSection.offset.toNat info.textSection.size.toNat
  let tasks ← decodeTaskStream info.target text
  if tasks.size < 1 then .error "program has no task"
  let ins := info.surfaces.filter (·.direction == .input)
  let outs := info.surfaces.filter (·.direction == .output)
  if !(ins.map (·.sect.addr)).toList.Nodup then .error "duplicate input surface VM address"
  if !(outs.map (·.sect.addr)).toList.Nodup then .error "duplicate output surface VM address"
  if inputs.size != ins.size then
    .error s!"{inputs.size} input surfaces given, the program has {ins.size}"
  if !(ins.zip inputs).all (fun p => p.2.size == p.1.span.toNat / 2) then
    .error "an input surface does not have the cell count of its HWX surface"
  let initOutputs := Array.ofFn (n := outs.size) fun oi =>
    let s := outs[oi]
    match donations.find? (fun d => d.2 == oi.val && d.1 < inputs.size) with
    | some (inIdx, _) =>
      if h : inIdx < inputs.size then (s, inputs[inIdx]) else (s, Array.replicate (s.span.toNat / 2) none)
    | none => (s, Array.replicate (s.span.toNat / 2) none)
  let st0 : ProgState := {
    inputs := ins.zip inputs
    outputs := initOutputs
    l2 := #[]
    scratch := #[]
  }
  let ops ← decodeProgramOps hwx info tasks
  let d0 : DonatedMicroState := { base := initMicroProgState st0, donations := donations }
  let dEnd ← evalMicroTrace (donatedMicroStep ops) tr d0
  pure (dEnd.base.prog.outputs.map Prod.snd)

-- ============================================================================
-- 3. Frozen Concrete Concurrent Refinement Specifications
-- ============================================================================

/-- Frozen Machine ↔ Verify concurrent refinement specification: for any verified HWX program,
    every complete concurrent hardware trace computes the exact same fp16 output surfaces as
    sequential `Machine.runProgram`. -/
def S_machine_footprint_concurrent : Prop :=
  ∀ (hwx : ByteArray) (info : HwxInfo)
    (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint)
    (inputs outSurfs : Array (Machine.Surface UInt16)),
    verifyHwxTasksWithFootprints hwx info true = .ok (summary, fps) →
    Machine.runProgram hwx info inputs = .ok outSurfs →
    ∀ (tr : List MicroOp) (stEnd : ConcState),
      ConcTrace fps initConcState tr stEnd →
      allDone fps.size stEnd →
      runProgramConcurrent hwx info inputs tr = .ok outSurfs

/-- Frozen end-to-end CoreIR → HWX concrete concurrent execution soundness specification:
    directly connects `evalGraphOutputs coreFp16Sem` to `runProgramConcurrent` over every
    complete concurrent hardware trace permitted by `verifyHwxTasksWithFootprints`. -/
def S_e2e_core_to_hwx_machine_concurrent : Prop :=
  ∀ (g0 : SSAGraph CoreOp) (fuel : Nat) (opts : LayoutSelectOptions)
    (stripMode : StripMode) (allowW : Bool)
    (aneProg aneOut : AneProgram) (cm : CompiledMachineProgram),
    WellFormed g0 →
    let g2 := viewSimplify (dce g0) fuel
    (hCore : CoreDagGraph g2) →
    lowerCoreToAne g2 opts = .ok aneProg →
    compileAneProgram aneProg stripMode allowW = .ok (aneOut, cm) →
    cm.verifySummary.total = aneProg.graph.nodes.size →
    ∃ (summary : TaskVerifySummary) (fps : Array VerifiedTaskFootprint),
      verifyHwxTasksWithFootprints cm.hwx cm.info true = .ok (summary, fps) ∧
      fps.size = cm.verifySummary.total ∧
      ∀ (env : Env UInt16) (yCore : TensorVal UInt16),
        evalCoreFp16Outputs g0 env = some [yCore] →
        ∃ (inSurfs : Array (Machine.Surface UInt16)) (yHwx : Machine.Surface UInt16),
          coreInputSurfaces g2 hCore env = some inSurfs ∧
          (∀ (tr : List MicroOp) (stEnd : ConcState),
            ConcTrace fps initConcState tr stEnd →
            allDone fps.size stEnd →
            runProgramConcurrent cm.hwx cm.info inSurfs tr = .ok #[yHwx]) ∧
          ∃ (hsh : yCore.shape = [1, (coreDagOutDims g2 hCore).c, (coreDagOutDims g2 hCore).h, (coreDagOutDims g2 hCore).w]),
            ∀ (ch : Fin (coreDagOutDims g2 hCore).c)
              (r : Fin (coreDagOutDims g2 hCore).h)
              (col : Fin (coreDagOutDims g2 hCore).w),
              elem (coreDagOutDims g2 hCore) yHwx ch r col =
                some (yCore.data ⟨flatIdx4D (coreDagOutDims g2 hCore) ch.val r.val col.val,
                  hsh ▸ flatIdx4D_lt (coreDagOutDims g2 hCore) ch r col⟩)

end Vane.Spec.MachineMicroOp
