module

public import Test.Harness
import Vane.Cli.Inspect

namespace CompareSurfaceTests

open Vane.Cli
open Vane.Float16

private def packStridedFP16 (vals : Array UInt16) (n c h w bs ps rs : Nat)
    (padByte : UInt8 := 0x00) : ByteArray := Id.run do
  let totalBytes := n * bs
  let mut buf := ByteArray.mk (Array.replicate totalBytes padByte)
  let mut idx : Nat := 0
  for ni in [:n] do
    let bOff := ni * bs
    for ci in [:c] do
      let pOff := bOff + ci * ps
      for hi in [:h] do
        let rOff := pOff + hi * rs
        for wi in [:w] do
          let v := vals[idx]!
          let off := rOff + 2 * wi
          buf := buf.set! off (v &&& 0xff).toUInt8
          buf := buf.set! (off + 1) ((v >>> 8) &&& 0xff).toUInt8
          idx := idx + 1
  return buf

public def runCompareSurfaceTests (parallel : Bool) : IO (Array TestResult) := do
  let mut tasks : Array (Unit → TestResult) := #[]

  -- 1. Exact match including +0.0 / -0.0, +Inf / -Inf, and NaN == NaN
  tasks := tasks.push (fun () => checkOk "compare-surface: exact match with signed zeros, Inf, and NaN" (do
    let vals : Array UInt16 := #[f16PosZero, f16NegZero, f16PosOne, f16NegOne, f16PosInf, f16NegInf, f16QNaN]
    let res ← compareFP16Arrays vals vals 0.0 0.0 (some 0)
    if !res.passed || res.exactFp16Count != vals.size || res.totalElements != vals.size ||
       res.maxUlpErr != 0 || res.nonfiniteMismatches != 0 || res.maxAbsErr != 0.0 || res.rmse != 0.0 then
      throw s!"unexpected exact result: {repr res}"
    -- Signed zero equivalence: +0.0 vs -0.0 is 0 ULP and exact.
    let zRes ← compareFP16Arrays #[f16PosZero] #[f16NegZero] 0.0 0.0 (some 0)
    if !zRes.passed || zRes.maxUlpErr != 0 || zRes.exactFp16Count != 1 then
      throw s!"signed zero mismatch: {repr zRes}"
  ))

  -- 2. 1-ULP pass vs fail under --max-ulp
  tasks := tasks.push (fun () => checkOk "compare-surface: 1-ULP and max-ULP pass/fail" (do
    let act : Array UInt16 := #[0x3c01] -- 1.0 + 2^-10
    let exp : Array UInt16 := #[0x3c00] -- 1.0
    let fail0 ← compareFP16Arrays act exp 1.0 1.0 (some 0)
    if fail0.passed || fail0.maxUlpErr != 1 then
      throw s!"expected max-ulp=0 failure with ulp=1, got {repr fail0}"
    let pass1 ← compareFP16Arrays act exp 1.0 1.0 (some 1)
    if !pass1.passed || pass1.maxUlpErr != 1 then
      throw s!"expected max-ulp=1 pass with ulp=1, got {repr pass1}"
    -- Cross-zero ULP distance: +minsub (0x0001) vs -minsub (0x8001) = 2 ULPs
    let cross ← compareFP16Arrays #[0x0001] #[0x8001] 1.0 1.0 (some 1)
    if cross.passed || cross.maxUlpErr != 2 then
      throw s!"expected cross-zero ulp=2 failure, got {repr cross}"
    let crossOk ← compareFP16Arrays #[0x0001] #[0x8001] 1.0 1.0 (some 2)
    if !crossOk.passed || crossOk.maxUlpErr != 2 then
      throw s!"expected cross-zero ulp=2 pass, got {repr crossOk}"
    -- Subnormal-to-normal boundary: 0x03ff vs 0x0400 = 1 ULP
    let subNorm ← compareFP16Arrays #[0x03ff] #[0x0400] 1.0 1.0 (some 1)
    if !subNorm.passed || subNorm.maxUlpErr != 1 then
      throw s!"expected subnormal-normal ulp=1 pass, got {repr subNorm}"
  ))

  -- 3. atol / rtol pass & fail
  tasks := tasks.push (fun () => checkOk "compare-surface: atol and rtol pass/fail" (do
    -- 1.0 vs 1.0 + 2^-10 (~0.0009765625)
    let act : Array UInt16 := #[0x3c01]
    let exp : Array UInt16 := #[0x3c00]
    let passAtol ← compareFP16Arrays act exp 1e-3 0.0 none
    if !passAtol.passed then
      throw s!"expected atol=1e-3 pass, got {repr passAtol}"
    let failAtol ← compareFP16Arrays act exp 5e-4 0.0 none
    if failAtol.passed then
      throw s!"expected atol=5e-4 fail, got {repr failAtol}"
    let passRtol ← compareFP16Arrays act exp 0.0 1e-3 none
    if !passRtol.passed then
      throw s!"expected rtol=1e-3 pass, got {repr passRtol}"
    let failRtol ← compareFP16Arrays act exp 0.0 5e-4 none
    if failRtol.passed then
      throw s!"expected rtol=5e-4 fail, got {repr failRtol}"
    -- Expected == 0.0 with non-zero actual produces +Infinity max_rel_err (safe JSON encoding).
    let zeroExp ← compareFP16Arrays #[0x3c00] #[0x0000] 0.5 0.0 none
    if zeroExp.passed || !zeroExp.maxRelErr.isInf then
      throw s!"expected +Inf maxRelErr and fail, got {repr zeroExp}"
    let js := formatComparisonJson zeroExp
    if (js.splitOn "\"max_rel_err\": \"Infinity\"").length ≤ 1 then
      throw s!"expected JSON \"Infinity\" for max_rel_err, got:\n{js}"
  ))

  -- 4. NaN and Inf mismatches fail closed even with huge tolerances
  tasks := tasks.push (fun () => checkOk "compare-surface: NaN and Inf mismatches fail closed" (do
    let r1 ← compareFP16Arrays #[f16QNaN] #[f16PosOne] 1e9 1e9 none
    if r1.passed || r1.nonfiniteMismatches != 1 then
      throw s!"expected NaN vs finite failure, got {repr r1}"
    let r2 ← compareFP16Arrays #[f16PosInf] #[f16NegInf] 1e9 1e9 none
    if r2.passed || r2.nonfiniteMismatches != 1 then
      throw s!"expected +Inf vs -Inf failure, got {repr r2}"
    let r3 ← compareFP16Arrays #[f16PosInf] #[0x7bff] 1e9 1e9 none
    if r3.passed || r3.nonfiniteMismatches != 1 then
      throw s!"expected +Inf vs max-finite failure, got {repr r3}"
  ))

  -- 5. Row-stride padding bytes are ignored cleanly
  tasks := tasks.push (fun () => checkOk "compare-surface: row-stride padding bytes ignored cleanly" (do
    let n := 1; let c := 2; let h := 2; let w := 4
    let rs := 64; let ps := h * rs; let bs := c * ps
    let mut vals : Array UInt16 := #[]
    for i in [:(n * c * h * w)] do
      vals := vals.push (floatToF16 (Float.ofNat i * 0.5))
    let actBuf := packStridedFP16 vals n c h w bs ps rs (padByte := 0xfe)
    let expBuf := packStridedFP16 vals n c h w bs ps rs (padByte := 0x00)
    let manifest :=
      "{\"surfaces\":[" ++
      "{\"short_name\":\"x\",\"direction\":\"input\",\"shape\":[1,2,2,4],\"strides\":[256,128,64],\"span\":256}," ++
      "{\"short_name\":\"y\",\"direction\":\"output\",\"shape\":[1,2,2,4],\"strides\":[256,128,64],\"span\":256}]}"
    let res ← compareSurfaceBytes manifest actBuf expBuf 0.0 0.0 (some 0)
    if !res.passed || res.totalElements != 16 || res.exactFp16Count != 16 || res.maxUlpErr != 0 then
      throw s!"expected padding-ignored exact pass, got {repr res}"
    -- Flip an active element byte -> must fail max-ulp=0.
    let badAct := actBuf.set! 0 ((actBuf.get! 0) ^^^ 0x01)
    let badRes ← compareSurfaceBytes manifest badAct expBuf 1.0 1.0 (some 0)
    if badRes.passed || badRes.maxUlpErr != 1 then
      throw s!"expected active-element flip to fail with 1 ULP, got {repr badRes}"
  ))

  -- 6. Multi-output packed manifest handling (distinct offsets + inter-output padding ignored)
  tasks := tasks.push (fun () => checkOk "compare-surface: multi-output packed manifest handling" (do
    let vals0 : Array UInt16 := #[0x3c00, 0x4000, 0x4200, 0x4400] -- 1, 2, 3, 4
    let vals1 : Array UInt16 := #[0xbc00, 0xc000]                 -- -1, -2
    let act0 := packStridedFP16 vals0 1 1 1 4 64 64 64 (padByte := 0xaa)
    let exp0 := packStridedFP16 vals0 1 1 1 4 64 64 64 (padByte := 0x00)
    let gapAct := ByteArray.mk (Array.replicate 64 0xdd)
    let gapExp := ByteArray.mk (Array.replicate 64 0x11)
    let act1 := packStridedFP16 vals1 1 1 1 2 64 64 64 (padByte := 0xbb)
    let exp1 := packStridedFP16 vals1 1 1 1 2 64 64 64 (padByte := 0x22)
    let actBuf := act0 ++ gapAct ++ act1
    let expBuf := exp0 ++ gapExp ++ exp1
    let manifest :=
      "{\"outputs\":[" ++
      "{\"name\":\"y0\",\"n\":1,\"channels\":1,\"height\":1,\"width\":4,\"row_stride\":64,\"plane_stride\":64,\"batch_stride\":64,\"offset\":0,\"bytes\":64}," ++
      "{\"name\":\"y1\",\"n\":1,\"channels\":1,\"height\":1,\"width\":2,\"row_stride\":64,\"plane_stride\":64,\"batch_stride\":64,\"offset\":128,\"bytes\":64}" ++
      "],\"surfaces\":[" ++
      "{\"short_name\":\"out\",\"direction\":\"output\",\"shape\":[1,1,3,32],\"strides\":[192,192,64],\"span\":192}]}"
    let okRes ← compareSurfaceBytes manifest actBuf expBuf 0.0 0.0 (some 0)
    if !okRes.passed || okRes.totalElements != 6 || okRes.exactFp16Count != 6 || okRes.maxUlpErr != 0 then
      throw s!"expected multi-output exact pass (6 elems), got {repr okRes}"
    -- Perturb an active element in the SECOND output (at offset 128 + 2 = 130) -> must detect!
    let badAct := actBuf.set! 130 ((actBuf.get! 130) ^^^ 0x01)
    let badRes ← compareSurfaceBytes manifest badAct expBuf 1.0 1.0 (some 0)
    if badRes.passed || badRes.maxUlpErr != 1 || badRes.exactFp16Count != 5 then
      throw s!"expected second-output perturbation detected, got {repr badRes}"
  ))

  -- 7. Malformed manifest / truncated surface fail closed
  tasks := tasks.push (fun () => checkOk "compare-surface: malformed manifest and truncated surface fail closed" (do
    match compareSurfaceBytes "{\"surfaces\":[]}" ByteArray.empty ByteArray.empty 1e-3 1e-3 none with
    | .error _ => pure ()
    | .ok r => throw s!"expected no-output-surface error, got {repr r}"
    let man := "{\"surfaces\":[{\"short_name\":\"y\",\"direction\":\"output\",\"shape\":[1,1,1,4],\"strides\":[64,64,64],\"span\":64}]}"
    let shortBuf := ByteArray.mk (Array.replicate 16 0)
    match compareSurfaceBytes man shortBuf shortBuf 1e-3 1e-3 none with
    | .error _ => pure ()
    | .ok r => throw s!"expected truncated-surface error, got {repr r}"
  ))

  -- 8. Subnormal FP16 diff formatting (must NOT truncate 2^-24 to 0.000000) & formatComparisonText
  tasks := tasks.push (fun () => checkOk "compare-surface: subnormal scientific formatting and text output" (do
    let subRes ← compareFP16Arrays #[0x0001] #[0x0000] 0.0 0.0 (some 0)
    if subRes.passed || subRes.maxUlpErr != 1 then
      throw s!"expected subnormal diff failure with ulp=1, got {repr subRes}"
    let js := formatComparisonJson subRes
    if (js.splitOn "0.000000").length > 1 then
      throw s!"JSON truncated subnormal diff to 0.000000:\n{js}"
    if (js.splitOn "\"max_abs_err\": 5.960464478e-8").length ≤ 1 ||
       (js.splitOn "\"rmse\": 5.960464478e-8").length ≤ 1 ||
       (js.splitOn "\"max_rel_err\": \"Infinity\"").length ≤ 1 then
      throw s!"unexpected subnormal JSON output:\n{js}"
    let txt := formatComparisonText subRes
    if (txt.splitOn "0.000000").length > 1 then
      throw s!"text truncated subnormal diff to 0.000000: {txt}"
    if (txt.splitOn "passed=false").length ≤ 1 ||
       (txt.splitOn "max_abs=5.96046e-8").length ≤ 1 ||
       (txt.splitOn "rmse=5.96046e-8").length ≤ 1 ||
       (txt.splitOn "max_rel=+Inf").length ≤ 1 ||
       (txt.splitOn "max_ulp=1 exact=0/1 nonfinite_mismatches=0").length ≤ 1 then
      throw s!"unexpected subnormal text output: {txt}"
    -- Exact normal 2^-10 diff (0.0009765625) preserves full precision in JSON
    let oneUlp ← compareFP16Arrays #[0x3c01] #[0x3c00] 1.0 1.0 (some 1)
    let js1 := formatComparisonJson oneUlp
    if (js1.splitOn "\"max_abs_err\": 0.0009765625").length ≤ 1 then
      throw s!"expected exact 0.0009765625 in JSON, got:\n{js1}"
  ))

  -- 9. CLI flag parsing (--atol, --rtol, --max-ulp -1/+1, --flag=val, --json=true/false, invalid inputs)
  tasks := tasks.push (fun () => checkOk "compare-surface: CLI flag parsing positive and negative cases" (do
    let c1 ← parseCompareSurfaceFlags [
      "--manifest", "m.json", "--actual", "a.bin", "--expected", "e.bin",
      "--atol", "1e-4", "--rtol", "2e-3", "--max-ulp", "+1", "--json"
    ]
    if c1.manifestPath? != some "m.json" || c1.actualPath? != some "a.bin" ||
       c1.expectedPath? != some "e.bin" || c1.maxUlp != some 1 || !c1.asJson ||
       Float.abs (c1.atol - 1e-4) > 1e-12 || Float.abs (c1.rtol - 2e-3) > 1e-12 then
      throw s!"unexpected parsed flags c1: {repr c1}"

    let c2 ← parseCompareSurfaceFlags [
      "--manifest=m2.json", "--actual=a2.bin", "--expected=e2.bin",
      "--atol=0", "--rtol=0.5", "--max-ulp=-1", "--json=false"
    ]
    if c2.manifestPath? != some "m2.json" || c2.actualPath? != some "a2.bin" ||
       c2.expectedPath? != some "e2.bin" || c2.maxUlp != none || c2.asJson ||
       c2.atol != 0.0 || c2.rtol != 0.5 then
      throw s!"unexpected parsed flags c2: {repr c2}"

    let c3 ← parseCompareSurfaceFlags ["--json=true", "--max-ulp=+0"]
    if !c3.asJson || c3.maxUlp != some 0 then
      throw s!"unexpected parsed flags c3: {repr c3}"

    -- Negative cases: negative --atol, non-numeric --rtol, invalid --max-ulp (+-1 / abc), unknown flag, positional arg, missing value
    for badArgs in [
      ["--atol", "-1e-3"],
      ["--rtol", "not-a-float"],
      ["--max-ulp", "+-1"],
      ["--max-ulp", "+"],
      ["--max-ulp", "abc"],
      ["--json=maybe"],
      ["--bogus"],
      ["positional.bin"],
      ["--manifest"]
    ] do
      match parseCompareSurfaceFlags badArgs with
      | .error _ => pure ()
      | .ok cfg => throw s!"expected error for args {repr badArgs}, got {repr cfg}"
  ))

  runTasks parallel tasks

end CompareSurfaceTests
