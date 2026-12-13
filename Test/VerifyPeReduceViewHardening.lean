module

public import Test.Harness

open Vane.Binary
open Vane.Float16
open Vane.TaskStream
open Vane.Hwx
open Vane.Register
open Vane.Program
open Vane.Verify
open Vane.Pool
open Vane.View

namespace VerifyPeReduceViewHardeningTests

private def verifyTamperedWithFootprints
    (hwx : ByteArray) (info : HwxInfo) (edits : Array (Nat × UInt32)) : Except String Unit := do
  let mut cur := hwx
  for (regAddr, newVal) in edits do
    let fileOff ← findM5aTaskRegOffset cur info 0 regAddr
    cur ← putU32LE cur fileOff newVal
  let badInfo ← validateHwx cur
  let _ ← verifyHwxTasksWithFootprints cur badInfo (requireKnownTask := true)
  pure ()

public def runVerifyPeReduceViewHardeningTests (parallel : Bool := true) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- Setup compiled fixtures once
  let peRedH4W32 ← match compileReduce {
      target := .h17, op := .sum, dims := { c := 4, h := 4, w := 32 },
      axes := { reduceH := true, reduceW := true }
    } with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"peRedH4W32 setup failed: {e}")

  let peRedH4W64 ← match compileReduce {
      target := .h17, op := .sum, dims := { c := 4, h := 4, w := 64 },
      axes := { reduceH := true, reduceW := true }
    } with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"peRedH4W64 setup failed: {e}")

  let peRedC385W64 ← match compileReduce {
      target := .h17, op := .sum, dims := { c := 385, h := 1, w := 64 },
      axes := { reduceW := true }
    } with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"peRedC385W64 setup failed: {e}")

  let peRedC385W32 ← match compileReduce {
      target := .h17, op := .sum, dims := { c := 385, h := 1, w := 32 },
      axes := { reduceW := true }
    } with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"peRedC385W32 setup failed: {e}")

  let peRed2dOut ← match compileReduce {
      target := .h17, op := .sum, dims := { c := 4, h := 6, w := 32 },
      axes := { reduceW := true }
    } with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"peRed2dOut setup failed: {e}")

  let peRedEps ← match compileReduce {
      target := .h17, op := .rsqrtMeanSquare, dims := { c := 4, h := 4, w := 32 },
      axes := { reduceW := true }, eps := floatToF16CanonicalZero 0.001
    } with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"peRedEps setup failed: {e}")

  let peRedScale ← match compileReduce {
      target := .h17, op := .mean, dims := { c := 4, h := 4, w := 32 },
      axes := { reduceW := true }
    } with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"peRedScale setup failed: {e}")

  let viewW64 ← match (do
      let vp ← planTranspose { n := 1, c := 4, h := 4, w := 64 } #[0, 1, 2, 3]
      compileView .h17 vp) with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"viewW64 setup failed: {e}")

  let viewW32 ← match (do
      let vp ← planTranspose { n := 1, c := 4, h := 4, w := 32 } #[0, 1, 2, 3]
      compileView .h17 vp) with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"viewW32 setup failed: {e}")

  let viewN2W32 ← match (do
      let vp ← planTranspose { n := 2, c := 4, h := 4, w := 32 } #[0, 1, 2, 3]
      compileView .h17 vp) with
    | .ok c => pure c
    | .error e => throw (IO.userError s!"viewN2W32 setup failed: {e}")

  -- 1. [S-04] peReduce: reject peTile.m != 0 (k=5, th=2, m=1 which previously passed Verify.lean)
  tasks := tasks.push (fun () => checkErr "s04 neg tamper: peReduce peTile.m != 0 (k=5, th=2, m=1) rejected" (do
    let badTile ← encodeWord peTileLayout #[("k", 5), ("m", 1)]
    let badTh ← encodeWord (dim16Layout "TH") #[("val", 2)]
    verifyTamperedWithFootprints peRedH4W32.hwx peRedH4W32.info #[
      (regPeTile, badTile),
      (regTH, badTh)
    ]
  ) "peTile m=1 != 0")

  -- 2. [S-04] peReduce: reject multi-tile w > 2^k && th > 1 (with m=0)
  tasks := tasks.push (fun () => checkErr "s04 neg tamper: peReduce multi-tile W=64 > 2^5 with TH>1 and m=0 rejected" (do
    let badTile ← encodeWord peTileLayout #[("k", 5), ("m", 0)]
    verifyTamperedWithFootprints peRedH4W64.hwx peRedH4W64.info #[
      (regPeTile, badTile)
    ]
  ) "PE reduce multi-tile W=64 > 2^5 requires TH=1")

  -- 3a. [S-04] peReduce: reject multi-pass sC > 384 (w > stripW)
  tasks := tasks.push (fun () => checkErr "s04 neg tamper: peReduce multi-pass sC=385 > 384 (W=64 > 2^5) rejected" (do
    let badTile ← encodeWord peTileLayout #[("k", 5), ("m", 0)]
    verifyTamperedWithFootprints peRedC385W64.hwx peRedC385W64.info #[
      (regPeTile, badTile)
    ]
  ) "PE reduce multi-pass sC=385 > 384")

  -- 3b. [S-04] peReduce: reject multi-pass sC > 384 (sH=2 > 1)
  tasks := tasks.push (fun () => checkErr "s04 neg tamper: peReduce multi-pass sC=385 > 384 (sH=2) rejected" (do
    let two ← encodeWord (dim16Layout "Hin") #[("val", 2)]
    verifyTamperedWithFootprints peRedC385W32.hwx peRedC385W32.info #[
      (regHin, two),
      (regHout, two)
    ]
  ) "PE reduce multi-pass sC=385 > 384")

  -- 4. [S-04] peReduce: accept single-pass sC=512, sH=1, sD=1, w=16, k=9, m=0, th=1
  tasks := tasks.push (fun () => checkOk "s04 pos: peReduce single-pass sC=512, sH=1, sD=1, W=16, k=9, m=0, TH=1 passes" (do
    let c ← compileReduce {
      target := .h17, op := .sum, dims := { c := 512, h := 1, w := 16 },
      axes := { reduceW := true }
    }
    let (s, fps) ← verifyHwxTasksWithFootprints c.hwx c.info (requireKnownTask := true)
    if s.peReduce != 1 || fps.size != 1 then
      throw s!"expected 1 verified peReduce task, got summary={repr s} fps={fps.size}"
    let textBytes ← readSlice c.hwx c.info.textSection.offset.toNat c.info.textSection.size.toNat
    let decoded ← decodeTaskStream .h17 textBytes
    let t := decoded[0]!
    let k ← decodeFieldChecked peTileLayout (t.writes.find? (·.byteAddr == regPeTile)).get!.value "k"
    let m ← decodeFieldChecked peTileLayout (t.writes.find? (·.byteAddr == regPeTile)).get!.value "m"
    let th ← decodeFieldChecked (dim16Layout "TH") (t.writes.find? (·.byteAddr == regTH)).get!.value "val"
    if k != 9 || m != 0 || th != 1 then
      throw s!"expected k=9, m=0, th=1, got k={k}, m={m}, th={th}"
    pure ()
  ))

  -- 5. [S-04] peReduce: reject overlapping output DMA strides when sC > 1 && sN > 1 (outC=64, outN=64)
  tasks := tasks.push (fun () => checkErr "s04 neg tamper: peReduce overlapping output DMA strides (outC=64, outN=64) rejected" (do
    verifyTamperedWithFootprints peRed2dOut.hwx peRed2dOut.info #[
      (regResDmaPlaneStride, 64),
      (regResDmaNStride, 64)
    ]
  ) "overlapping PE reduce output DMA strides")

  -- 6. [S-04] peReduce: reject negative, NaN, and Inf peEps
  tasks := tasks.push (fun () => checkErr "s04 neg tamper: peReduce negative peEps (0xbf800000) rejected" (do
    verifyTamperedWithFootprints peRedEps.hwx peRedEps.info #[(regPeEps, 0xbf800000)]
  ) "must be finite and non-negative")

  tasks := tasks.push (fun () => checkErr "s04 neg tamper: peReduce NaN peEps (0x7fc00000) rejected" (do
    verifyTamperedWithFootprints peRedEps.hwx peRedEps.info #[(regPeEps, 0x7fc00000)]
  ) "must be finite and non-negative")

  tasks := tasks.push (fun () => checkErr "s04 neg tamper: peReduce Inf peEps (0x7f800000) rejected" (do
    verifyTamperedWithFootprints peRedEps.hwx peRedEps.info #[(regPeEps, 0x7f800000)]
  ) "must be finite and non-negative")

  -- 7. [S-04] peReduce: reject zero, negative, NaN, and Inf peRedScale
  tasks := tasks.push (fun () => checkErr "s04 neg tamper: peReduce zero peRedScale (0x00000000) rejected" (do
    verifyTamperedWithFootprints peRedScale.hwx peRedScale.info #[(regPeRedScale, 0x00000000)]
  ) "must be finite and positive")

  tasks := tasks.push (fun () => checkErr "s04 neg tamper: peReduce negative peRedScale (0xbf800000) rejected" (do
    verifyTamperedWithFootprints peRedScale.hwx peRedScale.info #[(regPeRedScale, 0xbf800000)]
  ) "must be finite and positive")

  tasks := tasks.push (fun () => checkErr "s04 neg tamper: peReduce NaN peRedScale (0x7fc00000) rejected" (do
    verifyTamperedWithFootprints peRedScale.hwx peRedScale.info #[(regPeRedScale, 0x7fc00000)]
  ) "must be finite and positive")

  tasks := tasks.push (fun () => checkErr "s04 neg tamper: peReduce Inf peRedScale (0x7f800000) rejected" (do
    verifyTamperedWithFootprints peRedScale.hwx peRedScale.info #[(regPeRedScale, 0x7f800000)]
  ) "must be finite and positive")

  -- 8. [S-05] neView: reject output DMA outRowStride < alignUp (2*rw) 64 (rw=64 -> rowW=128, tampered outRowStride=64)
  tasks := tasks.push (fun () => checkErr "s05 neg tamper: neView outRowStride=64 < rowW=128 (rw=64) rejected" (do
    verifyTamperedWithFootprints viewW64.hwx viewW64.info #[(regResDmaRowStride, 64)]
  ) "output DMA strides overlap or undercut rowW=128")

  -- 9. [S-05] neView: reject overlapping output DMA strides (outRowStride == outPlaneStride == rowW with h>1, rch>1)
  tasks := tasks.push (fun () => checkErr "s05 neg tamper: neView overlapping outRowStride=64 == outPlaneStride=64 rejected" (do
    verifyTamperedWithFootprints viewW32.hwx viewW32.info #[
      (regResDmaRowStride, 64),
      (regResDmaPlaneStride, 64)
    ]
  ) "output DMA strides overlap or undercut")

  -- 10. [S-05] neView: reject overlapping output DMA outNStride with batchN > 1
  tasks := tasks.push (fun () => checkErr "s05 neg tamper: neView overlapping outNStride=256 with batchN=2 rejected" (do
    verifyTamperedWithFootprints viewN2W32.hwx viewN2W32.info #[(regResDmaNStride, 256)]
  ) "output DMA strides overlap or undercut")

  -- 11. [S-05] neView: reject Din=2, Dout=2 in direct-mode neView
  tasks := tasks.push (fun () => checkErr "s05 neg tamper: direct-mode neView with Din=2, Dout=2 rejected" (do
    let textBytes ← readSlice viewW32.hwx viewW32.info.textSection.offset.toNat viewW32.info.textSection.size.toNat
    let decoded ← decodeTaskStream .h17 textBytes
    let td ← rebuildTaskWithExtraWrites decoded[0]! 1 #[
      { byteAddr := regDin, value := 2 },
      { byteAddr := regDout, value := 2 }
    ]
    let inSurf ← makeFp16Surface .h17 "x" "input_x" .input 4 4 32
    let outSurf ← makeFp16Surface .h17 "y" "output_y" .output 4 4 32
    let em ← emitProgram {
      target := .h17, surfaces := #[inSurf, outSurf], tasks := #[td],
      kernel := none, scratch := none, constants := zeroBytes textConstBytes, ident := some "vane"
    }
    let _ ← verifyHwxTasksWithFootprints em.hwx em.info (requireKnownTask := true)
    pure ()
  ) "NE view requires D=1")

  -- 12. [S-05] neView: positive check — valid NCHW and NHCW non-overlapping outputs pass
  tasks := tasks.push (fun () => checkOk "s05 pos: valid NCHW, NHCW, and T-mode non-overlapping neView outputs pass" (do
    let cases : Array (Shape4D × Array Nat) := #[
      ({ n := 2, c := 4, h := 6, w := 32 }, #[0, 1, 2, 3]),  -- NCHW (.hcn)
      ({ n := 2, c := 4, h := 6, w := 32 }, #[0, 2, 1, 3]),  -- NHCW (.chn)
      ({ n := 2, c := 16, h := 4, w := 32 }, #[0, 3, 2, 1])  -- T-mode C<->W
    ]
    for tgt in #[Target.h16, Target.h17] do
      for (sh, perm) in cases do
        let vp ← planTranspose sh perm
        let c ← compileView tgt vp
        let (s, fps) ← verifyHwxTasksWithFootprints c.hwx c.info (requireKnownTask := true)
        if s.neView != 1 || fps.size != 1 then
          throw s!"{tgt.name} perm={repr perm}: expected 1 verified neView task, got summary={repr s}"
    pure ()
  ))

  runTasks parallel tasks

end VerifyPeReduceViewHardeningTests
