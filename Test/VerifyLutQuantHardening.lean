module

public import Test.Harness

public section

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Tiling
open Vane.Quant
open Vane.Program
open Vane.Verify
open Vane.Pe
open Vane.Lut
open Vane.Pool
open Vane.Conv

/-!
# Audit Finding S-08 Regression & Tamper Tests (`Vane.Verify` ↔ `Vane.Spec.Machine`)

Tests `Vane.Verify.verifyHwxTasksWithFootprints` directly on real compiled and tampered HWX
binaries across:
1. `vVerifyLutBytes` normalization, ordering, endpoint consistency, per-base `k` bounds,
   and non-negative `lo` for `sqrt`/`rsqrt`/`log`-family LUTs.
2. Quantized & fp16 conv / `neAct` constants (`Cout=1 && perLaneScale`, `biasShift > 0 && !biasInKernel`,
   finite fp16 `neScale` and `scalarBias`).
3. H16 replicated kernel chunk byte-equality and exact dense fp16 chunk sizing (`cSz == minBytes`).
4. Required explicit `regPeOp` (`0x4500`) in `verifyPeReduceTaskMulti`.
-/

namespace VerifyLutQuantHardeningTests

private def verifyFp (hwx : ByteArray) :
    Except String (TaskVerifySummary × Array VerifiedTaskFootprint) := do
  let info ← validateHwx hwx
  verifyHwxTasksWithFootprints hwx info (requireKnownTask := true)

private def expectErrContains {α : Type} (label needle : String) (res : Except String α) :
    Except String Unit :=
  match res with
  | .ok _ => throw s!"{label}: expected error containing {repr needle}, but succeeded"
  | .error msg =>
    if (msg.splitOn needle).length > 1 then pure ()
    else throw s!"{label}: expected error containing {repr needle}, got {repr msg}"

private def patchReg (hwx : ByteArray) (info : HwxInfo) (taskIdx regAddr : Nat) (val : UInt32) :
    Except String ByteArray := do
  let off ← findM5aTaskRegOffset hwx info taskIdx regAddr
  putU32LE hwx off val

private def readReg (hwx : ByteArray) (info : HwxInfo) (taskIdx regAddr : Nat) :
    Except String UInt32 := do
  let off ← findM5aTaskRegOffset hwx info taskIdx regAddr
  readU32LE hwx off

private def patchKernWord (hwx : ByteArray) (info : HwxInfo) (wordIdx : Nat) (val : UInt16) :
    Except String ByteArray := do
  let some kSec := info.kernelSection | throw "expected __KERN_0 section"
  putU16LE hwx (kSec.offset.toNat + 2 * wordIdx) val

private def mkQuantCodes (n modVal seed : Nat) : ByteArray :=
  ByteArray.mk (Array.ofFn (n := n) fun i => ((i.val * 7 + seed) % modVal).toUInt8)

private def replacePlainWrite (ws : Array RegWrite) (addr : Nat) (val : UInt32) :
    Except String (Array RegWrite) := do
  let mut found := false
  let mut out : Array RegWrite := Array.mkEmpty ws.size
  for w in ws do
    if w.byteAddr == addr then
      found := true
      out := out.push { w with value := val }
    else
      out := out.push w
  if !found then
    throw s!"replacePlainWrite: register {toHex addr} not found"
  pure out

public def runVerifyLutQuantHardeningTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. LUT vVerifyLutBytes: lo > hi, lo == hi && outLo != outHi, ±Inf allowed on log2/rsqrt
  tasks := tasks.push (fun () => checkOk "s08 lut: reject lo > hi and lo == hi with outLo != outHi; accept ±Inf endpoints" (do
    let cRelu6 ← compileNeAct .h17 (.lut .relu6) 8 4 16
    let _ ← verifyFp cRelu6.hwx

    -- Positive: log2 & rsqrt use ±Inf in endpoints/samples and must still pass
    let cLog2 ← compileNeAct .h17 (.lut .log2) 8 4 16
    let _ ← verifyFp cLog2.hwx
    let cRsqrt ← compileNeAct .h17 (.lut (.rsqrt 0.0)) 8 4 16
    let _ ← verifyFp cRsqrt.hwx
    let cClipEq ← compileNeAct .h17 (.lut (.clip 1.5 1.5)) 8 4 16
    let _ ← verifyFp cClipEq.hwx

    -- Negative 1: lo > hi (lo = 8.0 = 0x4800 > hi = 6.0 = 0x4600)
    let badLoGtHi ← patchKernWord cRelu6.hwx cRelu6.info 0 0x4800
    expectErrContains "lut lo > hi" "LUT lo" (verifyFp badLoGtHi)

    -- Negative 2: lo == hi && outLo != outHi (lo = hi = 1.0, outLo = 0.0, outHi = 1.0)
    let badEq ← patchKernWord cRelu6.hwx cRelu6.info 0 0x3c00
    let badEq ← patchKernWord badEq cRelu6.info 1 0x3c00
    let badEq ← patchKernWord badEq cRelu6.info 2 0x0000
    let badEq ← patchKernWord badEq cRelu6.info 3 0x3c00
    expectErrContains "lut lo == hi && outLo != outHi" "outLo" (verifyFp badEq)
    pure ()
  ))

  -- 2. LUT vVerifyLutBytes: per-base k checks (base=0x01 k=4, base=0x05 k=5) & negative lo on base=0x05/0x09
  tasks := tasks.push (fun () => checkOk "s08 lut: reject base=0x01 k=4, base=0x05 k=5, and negative lo on sqrt/log2" (do
    let cRelu6 ← compileNeAct .h17 (.lut .relu6) 8 4 16
    let _ ← verifyFp cRelu6.hwx
    -- Negative 3: base == 0x01 with k == 4 (must be 0x40)
    let badPwlK ← patchKernWord cRelu6.hwx cRelu6.info 41 0x0004
    expectErrContains "lut base=0x01 k=4" "LUT scale word 41" (verifyFp badPwlK)

    let cSqrt ← compileNeAct .h17 (.lut .sqrt) 8 4 16
    let _ ← verifyFp cSqrt.hwx
    -- Negative 4a: base == 0x05 with k == 5 (k > 4)
    let badSqrtK ← patchKernWord cSqrt.hwx cSqrt.info 41 0x0005
    expectErrContains "lut base=0x05 k=5" "LUT scale word 41" (verifyFp badSqrtK)
    -- Negative 4b: base == 0x05 with negative lo (0xbc00 = -1.0)
    let badSqrtLo ← patchKernWord cSqrt.hwx cSqrt.info 0 0xbc00
    expectErrContains "lut base=0x05 lo=-1.0" "requires lo >= 0" (verifyFp badSqrtLo)

    let cLog2 ← compileNeAct .h17 (.lut .log2) 8 4 16
    let _ ← verifyFp cLog2.hwx
    -- Extra check: base == 0x09 with k == 6 (k > 5) and negative lo
    let badLogK ← patchKernWord cLog2.hwx cLog2.info 41 0x0006
    expectErrContains "lut base=0x09 k=6" "LUT scale word 41" (verifyFp badLogK)
    let badLogLo ← patchKernWord cLog2.hwx cLog2.info 0 0xbc00
    expectErrContains "lut base=0x09 lo=-1.0" "requires lo >= 0" (verifyFp badLogLo)
    pure ()
  ))

  -- 3. LUT vVerifyLutBytes: reject NaN (0x7e00) and -0.0 (0x8000) in sample words (standalone & fused conv)
  tasks := tasks.push (fun () => checkOk "s08 lut: reject NaN (0x7e00) and -0.0 (0x8000) in LUT sample words" (do
    let cGelu ← compileNeAct .h17 (.lut .gelu) 8 4 16
    let _ ← verifyFp cGelu.hwx
    let badNan ← patchKernWord cGelu.hwx cGelu.info (4 + 7) 0x7e00
    expectErrContains "neAct LUT ys NaN" "normalized fp16" (verifyFp badNan)
    let badNegZero ← patchKernWord cGelu.hwx cGelu.info (4 + 7) 0x8000
    expectErrContains "neAct LUT ys -0.0" "normalized fp16" (verifyFp badNegZero)

    -- Also verify fused-LUT fp16 conv triggers the same check on its chunk-0 LUT
    let sh : ConvSpec := { kernelSize := 1, h := 8, w := 16, cin := 16, cout := 16 }
    let t ← chooseConvTiling .h17 sh
    let cFused ← compileConvSingleWithTiling .h17 sh (mkTaggedWeights 16 16) none (.lut .gelu) t
    let _ ← verifyFp cFused.hwx
    let badFusedNan ← patchKernWord cFused.hwx cFused.info (4 + 3) 0x7e00
    expectErrContains "fused conv LUT ys NaN" "normalized fp16" (verifyFp badFusedNan)
    let badFusedNeg0 ← patchKernWord cFused.hwx cFused.info (4 + 3) 0x8000
    expectErrContains "fused conv LUT ys -0.0" "normalized fp16" (verifyFp badFusedNeg0)
    pure ()
  ))

  -- 4. Quantized conv: reject Cout=1 && perLaneScale=1 and biasShift > 0 && !biasInKernel
  tasks := tasks.push (fun () => checkOk "s08 quant: reject Cout=1 && perLaneScale=1 and biasShift>0 && !biasInKernel" (do
    -- Negative 6: Cout=1 && perLaneScale=1
    let sh1 : Conv1x1Shape := { h := 8, w := 16, cin := 32, cout := 1 }
    let q1 : QuantWeightSpec := {
      format := .int8, codes := mkQuantCodes 32 256 1, scales := #[0.0625]
    }
    let c1 ← compileConv1x1Quant .h17 sh1 q1 none false
    let _ ← verifyFp c1.hwx
    let origNeOp ← readReg c1.hwx c1.info 0 regNeOp
    let badPerLane ← patchReg c1.hwx c1.info 0 regNeOp (origNeOp ||| ((1 : UInt32) <<< 14))
    expectErrContains "quant Cout=1 perLaneScale=1" "Cout=1 requires perLaneScale=0" (verifyFp badPerLane)

    -- Negative 7: biasShift > 0 && !biasInKernel
    let sh32 : Conv1x1Shape := { h := 8, w := 16, cin := 32, cout := 32 }
    let q32 : QuantWeightSpec := {
      format := .int8, codes := mkQuantCodes (32 * 32) 256 2, scales := #[0.0625]
    }
    let cUnbiased ← compileConv1x1Quant .h17 sh32 q32 none false
    let _ ← verifyFp cUnbiased.hwx
    let badBiasShift ← patchReg cUnbiased.hwx cUnbiased.info 0 regScalarBias 0x00010000
    expectErrContains "quant biasShift>0 unbiased" "must be 0 when biasInKernel=0" (verifyFp badBiasShift)
    pure ()
  ))

  -- 5. fp16 constants: reject NaN/Inf/-0.0 neScale on fused-LUT conv & LUT neAct, and NaN/Inf/-0.0 scalarBias on shifted neAct (while dense Cout=1 fp16 conv accepts -0.0 and rejects NaN/Inf)
  tasks := tasks.push (fun () => checkOk "s08 fp16 consts: reject NaN/Inf/-0.0 neScale and scalarBias on conv and neAct" (do
    -- 8a. Fused-LUT fp16 conv: NaN, +Inf, and -0.0 neScale
    let sh : ConvSpec := { kernelSize := 1, h := 8, w := 16, cin := 16, cout := 16 }
    let t ← chooseConvTiling .h17 sh
    let cFused ← compileConvSingleWithTiling .h17 sh (mkTaggedWeights 16 16) none (.lut .gelu) t
    let _ ← verifyFp cFused.hwx
    let badConvScaleNan ← patchReg cFused.hwx cFused.info 0 regNeScale 0x7e00
    expectErrContains "fused conv neScale NaN" "must be finite normalized fp16" (verifyFp badConvScaleNan)
    let badConvScaleInf ← patchReg cFused.hwx cFused.info 0 regNeScale 0x7c00
    expectErrContains "fused conv neScale +Inf" "must be finite normalized fp16" (verifyFp badConvScaleInf)
    let badConvScaleNeg0 ← patchReg cFused.hwx cFused.info 0 regNeScale 0x8000
    expectErrContains "fused conv neScale -0.0" "must be finite normalized fp16" (verifyFp badConvScaleNeg0)

    -- 8b. Standalone LUT neAct: NaN, -Inf, and -0.0 neScale
    let cLut ← compileNeAct .h17 (.lut .gelu) 8 4 16
    let _ ← verifyFp cLut.hwx
    let badActScaleNan ← patchReg cLut.hwx cLut.info 0 regNeScale 0x7e00
    expectErrContains "neAct LUT neScale NaN" "must be finite normalized fp16" (verifyFp badActScaleNan)
    let badActScaleInf ← patchReg cLut.hwx cLut.info 0 regNeScale 0xfc00
    expectErrContains "neAct LUT neScale -Inf" "must be finite normalized fp16" (verifyFp badActScaleInf)
    let badActScaleNeg0 ← patchReg cLut.hwx cLut.info 0 regNeScale 0x8000
    expectErrContains "neAct LUT neScale -0.0" "must be finite normalized fp16" (verifyFp badActScaleNeg0)

    -- 8c. Cout=1 dense fp16 conv: NaN and +Inf scalarBias rejected, -0.0 accepted (matches Machine.lean:2394-2395)
    let sh1 : Conv1x1Shape := { h := 4, w := 8, cin := 16, cout := 1 }
    let cC1 ← compileConv1x1 .h17 sh1 (mkTaggedWeights 1 16) (some (mkTaggedBias 1)) false
    let _ ← verifyFp cC1.hwx
    let okConvBiasNeg0 ← patchReg cC1.hwx cC1.info 0 regScalarBias 0x8000
    let _ ← verifyFp okConvBiasNeg0
    let badConvBiasNan ← patchReg cC1.hwx cC1.info 0 regScalarBias 0x7e00
    expectErrContains "Cout=1 conv scalarBias NaN" "must be finite fp16" (verifyFp badConvBiasNan)
    let badConvBiasInf ← patchReg cC1.hwx cC1.info 0 regScalarBias 0x7c00
    expectErrContains "Cout=1 conv scalarBias +Inf" "must be finite fp16" (verifyFp badConvBiasInf)

    -- 8d. Shifted neAct (noShift=0): NaN, -Inf, and -0.0 scalarBias (rsqrt with eps > 0 emits inputShift via regScalarBias)
    let cShift ← compileNeAct .h17 (.lut (.rsqrt 0.001)) 8 4 16
    let _ ← verifyFp cShift.hwx
    let badActBiasNan ← patchReg cShift.hwx cShift.info 0 regScalarBias 0x7e00
    expectErrContains "shifted neAct scalarBias NaN" "must be finite normalized fp16" (verifyFp badActBiasNan)
    let badActBiasInf ← patchReg cShift.hwx cShift.info 0 regScalarBias 0xfc00
    expectErrContains "shifted neAct scalarBias -Inf" "must be finite normalized fp16" (verifyFp badActBiasInf)
    let badActBiasNeg0 ← patchReg cShift.hwx cShift.info 0 regScalarBias 0x8000
    expectErrContains "shifted neAct scalarBias -0.0" "must be finite normalized fp16" (verifyFp badActBiasNeg0)
    pure ()
  ))

  -- 6. H16 replicated kernel chunks: accept identical copy at distinct offset, reject differing weight bytes
  tasks := tasks.push (fun () => checkOk "s08 h16 rep chunks: accept identical copy, reject differing replicated slot weight bytes" (do
    let sh : ConvSpec := { kernelSize := 1, h := 8, w := 16, cin := 16, cout := 4 }
    let t : Tiling := { logNE := 4, f := 2, fat := 0, ocg := 0, shPref := 0, shMax := 4, tileHeight := 8 }
    -- groups = 4, rep = 4 -> slot 0 is primary for group 0, slots 1..3 replicate group 0
    let c ← compileConvSingleWithTiling .h16 sh (mkTaggedWeights 4 16) none .none t
    let _ ← verifyFp c.hwx
    let td ← decodeSingleTaskDesc c.hwx c.info
    let some kSec := c.info.kernelSection | throw "expected __KERN_0 section"
    let origK ← readSlice c.hwx kSec.offset.toNat kSec.size.toNat
    let cOff0 := (← readReg c.hwx c.info 0 (regChunkOffset 0)).toNat
    let cSz0 := (← readReg c.hwx c.info 0 (regChunkSize 0)).toNat
    let chunk0 ← readSlice origK cOff0 cSz0
    let newOff := origK.size
    let inSurf ← makeFp16Surface .h16 "x" "input_x" .input sh.cin sh.h sh.w
    let outSurf ← makeFp16Surface .h16 "y" "output_y" .output sh.cout sh.h sh.w
    let tdCopy : TaskDesc := {
      td with plainWrites := ← replacePlainWrite td.plainWrites (regChunkOffset 1) newOff.toUInt32
    }

    -- Positive: identical copy of slot 0 placed at newOff and referenced by replicated slot 1
    let emittedIdent ← emitProgram {
      target := .h16
      surfaces := #[inSurf, outSurf]
      tasks := #[tdCopy]
      kernel := some (origK ++ chunk0)
      scratch := none
      constants := zeroBytes textConstBytes
      ident := some "vane"
    }
    let _ ← verifyFp emittedIdent.hwx

    -- Negative 9: flip 1 byte in slot 1's replicated weight copy
    let mut badChunk := chunk0
    badChunk := badChunk.set! 0 (badChunk[0]! ^^^ 0x01)
    let emittedDiff ← emitProgram {
      target := .h16
      surfaces := #[inSurf, outSurf]
      tasks := #[tdCopy]
      kernel := some (origK ++ badChunk)
      scratch := none
      constants := zeroBytes textConstBytes
      ident := some "vane"
    }
    expectErrContains "H16 replicated chunk byte mismatch" "bytes differ from primary slot" (verifyFp emittedDiff.hwx)
    pure ()
  ))

  -- 7. Dense fp16 exact chunk size: reject oversized chunk (cSz = minBytes + 64)
  tasks := tasks.push (fun () => checkOk "s08 dense fp16 size: reject oversized dense fp16 kernel chunk (cSz = minBytes + 64)" (do
    let sh : Conv1x1Shape := { h := 8, w := 16, cin := 16, cout := 16 }
    let c ← compileConv1x1 .h17 sh (mkTaggedWeights 16 16) (some (mkTaggedBias 16)) false
    let _ ← verifyFp c.hwx
    let td ← decodeSingleTaskDesc c.hwx c.info
    let some kSec := c.info.kernelSection | throw "expected __KERN_0 section"
    let origK ← readSlice c.hwx kSec.offset.toNat kSec.size.toNat
    let cSz0 := (← readReg c.hwx c.info 0 (regChunkSize 0)).toNat
    let inSurf ← makeFp16Surface .h17 "x" "input_x" .input sh.cin sh.h sh.w
    let outSurf ← makeFp16Surface .h17 "y" "output_y" .output sh.cout sh.h sh.w
    let tdOver : TaskDesc := {
      td with plainWrites := ← replacePlainWrite td.plainWrites (regChunkSize 0) (cSz0 + 64).toUInt32
    }
    let emittedOver ← emitProgram {
      target := .h17
      surfaces := #[inSurf, outSurf]
      tasks := #[tdOver]
      kernel := some (origK ++ zeroBytes 64)
      scratch := none
      constants := zeroBytes textConstBytes
      ident := some "vane"
    }
    expectErrContains "oversized dense fp16 chunk" "expected exact" (verifyFp emittedOver.hwx)
    pure ()
  ))

  -- 8. peReduce: reject task omitting regPeOp (0x4500), even for op=.sum (0x0000)
  tasks := tasks.push (fun () => checkOk "s08 peReduce: reject task omitting regPeOp (0x4500)" (do
    let dims : TensorDims := { c := 8, h := 6, w := 32 }
    let c ← compileReduce { target := .h17, op := .sum, dims := dims, axes := { reduceW := true } }
    let _ ← verifyFp c.hwx
    let td ← decodeSingleTaskDesc c.hwx c.info
    let origLen := td.plainWrites.size
    let stripped := td.plainWrites.filter (fun w => w.byteAddr != regPeOp)
    if stripped.size == origLen then
      throw "expected baseline peReduce task to explicitly write regPeOp (0x4500)"
    let inSurf ← makeFp16Surface .h17 "x" "input_x" .input dims.c dims.h dims.w
    let outSurf ← makeFp16Surface .h17 "y" "output_y" .output c.outDims.c c.outDims.h c.outDims.w
    let emittedNoOp ← emitProgram {
      target := .h17
      surfaces := #[inSurf, outSurf]
      tasks := #[{ td with plainWrites := stripped }]
      kernel := none
      scratch := none
      constants := zeroBytes textConstBytes
      ident := some "vane"
    }
    expectErrContains "peReduce missing regPeOp" "peOp" (verifyFp emittedNoOp.hwx)
    pure ()
  ))

  -- 9. Cross-group (f >= 1) fused LUT mismatch: reject differing 128B LUT in group g > 0 (fp16 & quantized)
  tasks := tasks.push (fun () => checkOk "s08 cross-group lut: reject differing fused LUT across active groups (f >= 1)" (do
    -- 9a. fp16 conv with f=1 (groups=2, rep=8 on H17 -> active slots 0 and 8, Cout=4 -> 2 channels/group)
    let sh : ConvSpec := { kernelSize := 1, h := 8, w := 16, cin := 16, cout := 4 }
    let t : Tiling := { logNE := 4, f := 1, fat := 0, ocg := 0, shPref := 0, shMax := 4, tileHeight := 8 }
    let cFused ← compileConvSingleWithTiling .h17 sh (mkTaggedWeights 4 16) none (.lut .gelu) t
    let _ ← verifyFp cFused.hwx
    let some kSec := cFused.info.kernelSection | throw "expected __KERN_0 section"
    let cOff0 := (← readReg cFused.hwx cFused.info 0 (regChunkOffset 0)).toNat
    let cOff8 := (← readReg cFused.hwx cFused.info 0 (regChunkOffset 8)).toNat
    if cOff0 == cOff8 then
      throw "expected distinct offsets for group 0 (slot 0) and group 1 (slot 8)"
    -- Flip bit 0 of ys[0] (word 4, byte +8) in group 1's LUT: still valid normalized fp16 LUT, differs from group 0
    let y0Addr := kSec.offset.toNat + cOff8 + 8
    let origY0 ← readU16LE cFused.hwx y0Addr
    let badCrossLut ← putU16LE cFused.hwx y0Addr (origY0 ^^^ 0x0001)
    expectErrContains "fp16 cross-group fused LUT mismatch" "fused LUT differs from chunk slot 0" (verifyFp badCrossLut)

    -- 9b. Quantized int8 conv with f >= 1 and fused LUT
    let shQ : Conv1x1Shape := { h := 8, w := 16, cin := 16, cout := 32 }
    let qSpec : QuantWeightSpec := {
      format := .int8, codes := mkQuantCodes (32 * 16) 256 7, scales := #[0.0625]
    }
    let cQuant ← compileConv1x1Quant .h17 shQ qSpec none false none (.lut .gelu)
    let _ ← verifyFp cQuant.hwx
    let some kSecQ := cQuant.info.kernelSection | throw "expected quantized __KERN_0 section"
    let qOff0 := (← readReg cQuant.hwx cQuant.info 0 (regChunkOffset 0)).toNat
    let mut secondOff? : Option Nat := none
    for s in [1 : 16] do
      match readReg cQuant.hwx cQuant.info 0 (regChunkOffset s) with
      | .ok v =>
        if v.toNat != qOff0 && secondOff?.isNone then
          secondOff? := some v.toNat
      | .error _ => pure ()
    let some qOff1 := secondOff? | throw "expected multi-group quantized conv to have a second active chunk offset"
    let qY0Addr := kSecQ.offset.toNat + qOff1 + 8
    let origQY0 ← readU16LE cQuant.hwx qY0Addr
    let badQuantCrossLut ← putU16LE cQuant.hwx qY0Addr (origQY0 ^^^ 0x0001)
    expectErrContains "quant cross-group fused LUT mismatch" "fused LUT differs from chunk slot 0" (verifyFp badQuantCrossLut)
    pure ()
  ))

  -- 10. Quantized/palettized Cout=1: reject non-zero scalarBias.val (even finite 1.0 = 0x3c00)
  tasks := tasks.push (fun () => checkOk "s08 quant Cout=1 scalarBias: reject non-zero scalarBias.val on int8 and pal4" (do
    let sh1 : Conv1x1Shape := { h := 8, w := 16, cin := 32, cout := 1 }
    let cI8 ← compileConv1x1Quant .h17 sh1 {
      format := .int8, codes := mkQuantCodes 32 256 3, scales := #[0.0625]
    } none false
    let _ ← verifyFp cI8.hwx
    let badI8Sb ← patchReg cI8.hwx cI8.info 0 regScalarBias 0x00003c00
    expectErrContains "int8 Cout=1 scalarBias=1.0" "must be 0 for quantized weights" (verifyFp badI8Sb)

    let pal4 : Array UInt16 := Array.ofFn (n := 16) fun i => (0x3800 + i.val * 0x0040).toUInt16
    let cPal ← compileConv1x1Quant .h17 sh1 {
      format := .pal 4, codes := mkQuantCodes 32 16 5, palette := pal4
    } none false
    let _ ← verifyFp cPal.hwx
    let badPalSb ← patchReg cPal.hwx cPal.info 0 regScalarBias 0x00003c00
    expectErrContains "pal4 Cout=1 scalarBias=1.0" "must be 0 for palette weights" (verifyFp badPalSb)
    pure ()
  ))

  -- 11. Sparse H16 replicated kernel chunks: accept identical copy, reject size mismatch and byte mismatch
  tasks := tasks.push (fun () => checkOk "s08 sparse h16 rep chunks: reject replicated chunk size and byte mismatch" (do
    let sh : ConvSpec := { kernelSize := 3, h := 8, w := 16, cin := 8, cout := 4, stride := 2, pad := .same }
    let t : Tiling := { logNE := 4, f := 2, fat := 0, ocg := 0, shPref := 0, shMax := 4, tileHeight := 4 }
    let c ← compileConvSingleWithTiling .h16 sh (mkTaggedWeights 4 (8 * 9)) (some (mkTaggedBias 4)) .none t
    if !c.sparse then
      throw "expected stride-2 3x3 conv to use sparse kernel encoding"
    let _ ← verifyFp c.hwx
    let td ← decodeSingleTaskDesc c.hwx c.info
    let some kSec := c.info.kernelSection | throw "expected __KERN_0 section"
    let origK ← readSlice c.hwx kSec.offset.toNat kSec.size.toNat
    let cOff0 := (← readReg c.hwx c.info 0 (regChunkOffset 0)).toNat
    let cSz0 := (← readReg c.hwx c.info 0 (regChunkSize 0)).toNat
    let chunk0 ← readSlice origK cOff0 cSz0
    let newOff := origK.size
    let inSurf ← makeFp16Surface .h16 "x" "input_x" .input sh.cin sh.h sh.w
    let outSurf ← makeFp16Surface .h16 "y" "output_y" .output sh.cout sh.outH sh.outW
    let tdCopy : TaskDesc := {
      td with plainWrites := ← replacePlainWrite td.plainWrites (regChunkOffset 1) newOff.toUInt32
    }

    -- Positive: identical sparse chunk copy at newOff passes
    let emittedIdent ← emitProgram {
      target := .h16
      surfaces := #[inSurf, outSurf]
      tasks := #[tdCopy]
      kernel := some (origK ++ chunk0)
      scratch := none
      constants := zeroBytes textConstBytes
      ident := some "vane"
    }
    let _ ← verifyFp emittedIdent.hwx

    -- Negative A: byte mismatch in replicated sparse chunk (flip bit 0 of bias[0] at offset 0; sparse headers stay valid)
    let mut badChunk := chunk0
    badChunk := badChunk.set! 0 (badChunk[0]! ^^^ 0x01)
    let emittedDiff ← emitProgram {
      target := .h16
      surfaces := #[inSurf, outSurf]
      tasks := #[tdCopy]
      kernel := some (origK ++ badChunk)
      scratch := none
      constants := zeroBytes textConstBytes
      ident := some "vane"
    }
    expectErrContains "H16 sparse replicated chunk byte mismatch" "bytes differ from primary slot" (verifyFp emittedDiff.hwx)

    -- Negative B: size mismatch in replicated sparse chunk (cSz1 = cSz0 + 64 with 64 zero pad bytes; sparse check passes, rep size check rejects)
    let tdBigger : TaskDesc := {
      tdCopy with plainWrites := ← replacePlainWrite tdCopy.plainWrites (regChunkSize 1) (cSz0 + 64).toUInt32
    }
    let emittedBig ← emitProgram {
      target := .h16
      surfaces := #[inSurf, outSurf]
      tasks := #[tdBigger]
      kernel := some (origK ++ chunk0 ++ zeroBytes 64)
      scratch := none
      constants := zeroBytes textConstBytes
      ident := some "vane"
    }
    expectErrContains "H16 sparse replicated chunk size mismatch" "!= primary slot 0 size" (verifyFp emittedBig.hwx)
    pure ()
  ))

  runTasks parallel tasks

end VerifyLutQuantHardeningTests
