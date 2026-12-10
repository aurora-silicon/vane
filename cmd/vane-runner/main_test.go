package main

import (
	"bytes"
	"encoding/binary"
	"encoding/json"
	"fmt"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"syscall"
	"testing"

	"github.com/aurora-silicon/vane/internal/ane"
	"github.com/aurora-silicon/vane/internal/fp16"
	"github.com/aurora-silicon/vane/internal/ref"
)

func findVaneBin(t *testing.T) string {
	t.Helper()
	if env := os.Getenv("VANE_BIN"); env != "" {
		return env
	}
	_, thisFile, _, _ := runtime.Caller(0)
	repoRoot := filepath.Clean(filepath.Join(filepath.Dir(thisFile), "..", ".."))
	bin := filepath.Join(repoRoot, ".lake", "build", "bin", "vane")
	if _, err := os.Stat(bin); err != nil {
		t.Fatalf("vane binary not found at %s (set VANE_BIN or run lake build): %v", bin, err)
	}
	return bin
}

func findReluModel(t *testing.T) string {
	t.Helper()
	p := filepath.Join("..", "..", "tests", "models", "relu_fp16.onnx")
	if _, err := os.Stat(p); err != nil {
		t.Fatalf("relu_fp16.onnx fixture not found at %s: %v", p, err)
	}
	return p
}

func runVane(t *testing.T, vaneBin string, args ...string) string {
	t.Helper()
	cmd := exec.Command(vaneBin, args...)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("vane %v failed: %v\noutput:\n%s", args, err, string(out))
	}
	return string(out)
}

func makeReluSurfaceFixtures(t *testing.T) (inBytes, wantOutBytes []byte) {
	t.Helper()
	// Matches tests/models/relu_fp16.onnx shape [1, 16, 8, 8] with row_stride=64 (8192 bytes).
	inT, err := ref.NewTensor(1, 16, 8, 8)
	if err != nil {
		t.Fatal(err)
	}
	outT, err := ref.NewTensor(1, 16, 8, 8)
	if err != nil {
		t.Fatal(err)
	}
	for i := range inT.Data {
		v := float64(i%17-8) * 0.25
		inT.Data[i] = fp16.FromFloat64(v)
		if v < 0 {
			v = 0
		}
		outT.Data[i] = fp16.FromFloat64(v)
	}
	rs := ref.AlignUp(8*2, 64)
	inBytes, err = ref.PackSurface(inT, 0, 0, rs, 0)
	if err != nil {
		t.Fatal(err)
	}
	wantOutBytes, err = ref.PackSurface(outT, 0, 0, rs, 0)
	if err != nil {
		t.Fatal(err)
	}
	return inBytes, wantOutBytes
}

func reluSurfaceCompute(inputs [][]byte, _ int) []byte {
	vals, _ := fp16.DecodeLE(inputs[0])
	out := make([]uint16, len(vals))
	for i, v := range vals {
		f := fp16.ToFloat64(v)
		if f < 0 {
			f = 0
		}
		out[i] = fp16.FromFloat64(f)
	}
	return fp16.EncodeLE(out)
}

func TestProbeAndRunSkipWithoutDevice(t *testing.T) {
	vaneBin := findVaneBin(t)
	modelPath := findReluModel(t)
	tmp := t.TempDir()
	outDir := filepath.Join(tmp, "relu_h16")
	runVane(t, vaneBin, "compile-onnx", "--target", "h16", "--model", modelPath, "--out-dir", outDir)

	tr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{}, nil)
	var out, errBuf bytes.Buffer
	if rc := runCLI([]string{"probe"}, tr, &out, &errBuf); rc != ane.ExitSkip {
		t.Fatalf("probe without devices rc=%d, want %d", rc, ane.ExitSkip)
	}
	out.Reset()
	errBuf.Reset()
	rc := runCLI([]string{
		"run",
		"--hwx", filepath.Join(outDir, "program.hwx"),
		"--manifest", filepath.Join(outDir, "manifest.json"),
	}, tr, &out, &errBuf)
	if rc != ane.ExitSkip {
		t.Fatalf("run without devices rc=%d, want %d (stderr=%s)", rc, ane.ExitSkip, errBuf.String())
	}
}

func TestCompiledSectionsBuildAndMockExec(t *testing.T) {
	vaneBin := findVaneBin(t)
	modelPath := findReluModel(t)
	inBytes, expBytes := makeReluSurfaceFixtures(t)

	for _, tc := range []struct {
		target string
		chip   uint32
	}{
		{"h16", ane.ChipH16},
		{"h17", ane.ChipH17},
	} {
		t.Run(tc.target, func(t *testing.T) {
			tmp := t.TempDir()
			compDir := filepath.Join(tmp, "relu_"+tc.target)
			runVane(t, vaneBin, "compile-onnx", "--target", tc.target, "--model", modelPath, "--out-dir", compDir)

			hwxPath := filepath.Join(compDir, "program.hwx")
			manPath := filepath.Join(compDir, "manifest.json")
			chainPath := filepath.Join(compDir, "chain.json")

			valOut := runVane(t, vaneBin, "validate", "--hwx", hwxPath, "--check-tasks")
			if !strings.Contains(valOut, "status: ok") || !strings.Contains(valOut, "target: "+tc.target) || !strings.Contains(valOut, "verified_tasks: 1") {
				t.Fatalf("unexpected vane validate output:\n%s", valOut)
			}

			// Verify pure-Go section builder derives all 4 LOAD sections directly from program.hwx
			hwxBytes, err := os.ReadFile(hwxPath)
			if err != nil {
				t.Fatalf("read hwx: %v", err)
			}
			goSecs, err := ane.BuildSectionsFromHWX(hwxBytes)
			if err != nil {
				t.Fatalf("BuildSectionsFromHWX failed: %v", err)
			}
			for _, kind := range []uint32{ane.SectionGeneric, ane.SectionOperation, ane.SectionProcedure, ane.SectionTextProperties} {
				if len(goSecs[kind]) == 0 {
					t.Fatalf("Go BuildSectionsFromHWX returned empty section kind %d", kind)
				}
			}

			// Verify manifest span matches packed [1,16,8,8] surface and run vane sim-hwx
			var manifest struct {
				Surfaces []struct {
					Span int `json:"span"`
				} `json:"surfaces"`
			}
			mRaw, err := os.ReadFile(manPath)
			if err != nil {
				t.Fatalf("read manifest: %v", err)
			}
			if err := json.Unmarshal(mRaw, &manifest); err != nil {
				t.Fatalf("parse manifest: %v", err)
			}
			if len(manifest.Surfaces) < 2 || manifest.Surfaces[0].Span != len(inBytes) {
				t.Fatalf("unexpected surface spans: %+v (inBytes=%d)", manifest.Surfaces, len(inBytes))
			}

			inPath := filepath.Join(tmp, "in0.bin")
			expPath := filepath.Join(tmp, "exp.bin")
			simOutPath := filepath.Join(tmp, "sim_out.bin")
			outPath := filepath.Join(tmp, "out.bin")
			jsonPath := filepath.Join(tmp, "report.json")
			if err := os.WriteFile(inPath, inBytes, 0o644); err != nil {
				t.Fatal(err)
			}
			if err := os.WriteFile(expPath, expBytes, 0o644); err != nil {
				t.Fatal(err)
			}

			simOut := runVane(t, vaneBin, "sim-hwx", "--hwx", hwxPath, "--input", inPath, "--out", simOutPath)
			if !strings.Contains(simOut, fmt.Sprintf("out=%dB", len(expBytes))) {
				t.Fatalf("unexpected sim-hwx output: %s", simOut)
			}
			var cmpOut, cmpErr bytes.Buffer
			if rc := runCLI([]string{
				"compare-surface", "--manifest", manPath, "--actual", simOutPath, "--expected", expPath,
				"--atol", "0", "--rtol", "0", "--max-ulp", "0",
			}, nil, &cmpOut, &cmpErr); rc != 0 {
				t.Fatalf("sim-hwx output did not match exact FP16 ReLU reference: rc=%d stdout=%s stderr=%s", rc, cmpOut.String(), cmpErr.String())
			}

			// Execute `vane-runner run` against mock transport (with --manifest)
			tr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{
				"/dev/accel/accel0": {GetCapsErr: syscall.ENOTTY},
				"/dev/accel/accel1": {ABIVersion: ane.ABIV3, ChipFamily: tc.chip},
			}, reluSurfaceCompute)

			var stdout, stderr bytes.Buffer
			rc := runCLI([]string{
				"run",
				"--hwx", hwxPath,
				"--manifest", manPath,
				"--input", inPath,
				"--expected", expPath,
				"--runs", "3",
				"--output-out", outPath,
				"--json-out", jsonPath,
			}, tr, &stdout, &stderr)
			if rc != 0 {
				t.Fatalf("vane-runner run failed rc=%d stderr=%s", rc, stderr.String())
			}
			if len(tr.ObservedOutputPoisonOK) != 3 {
				t.Fatalf("expected 3 poison checks, got %d", len(tr.ObservedOutputPoisonOK))
			}
			gotOut, err := os.ReadFile(outPath)
			if err != nil || !bytes.Equal(gotOut, expBytes) {
				t.Fatalf("output bytes mismatch (err=%v)", err)
			}

			// Execute `vane-runner run-chain` against mock transport on emitted chain.json
			trChain := newCLIChainTransport(map[string]ane.MockDeviceSpec{
				"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: tc.chip},
			}, func(_ int, inputs [][]byte) []byte {
				return reluSurfaceCompute(inputs, len(expBytes))
			})
			stdout.Reset()
			stderr.Reset()
			rc = runCLI([]string{
				"run-chain",
				"--chain", chainPath,
				"--input", inPath,
				"--expected", expPath,
				"--runs", "2",
				"--max-ulp", "0",
				"--json",
			}, trChain, &stdout, &stderr)
			if rc != 0 {
				t.Fatalf("vane-runner run-chain failed rc=%d stderr=%s", rc, stderr.String())
			}
			var chainRep ane.ChainReport
			if err := json.Unmarshal(stdout.Bytes(), &chainRep); err != nil {
				t.Fatalf("parse run-chain JSON: %v\nstdout=%s", err, stdout.String())
			}
			if chainRep.Verification != ane.ChainVerificationSemantic || len(chainRep.Outputs) != 1 ||
				chainRep.Outputs[0].Comparison == nil || !chainRep.Outputs[0].Comparison.Passed {
				t.Fatalf("unexpected run-chain report: %+v", chainRep)
			}

			// Probe JSON check
			stdout.Reset()
			stderr.Reset()
			if rc := runCLI([]string{"probe", "--json"}, tr, &stdout, &stderr); rc != 0 {
				t.Fatalf("probe --json failed: %s", stderr.String())
			}
			var probed []ane.DeviceCaps
			if err := json.Unmarshal(stdout.Bytes(), &probed); err != nil || len(probed) != 1 || probed[0].ChipFamily != tc.chip {
				t.Fatalf("unexpected probe JSON: %s (err=%v)", stdout.String(), err)
			}
		})
	}
}

func TestCompileOnnxStripHeightAndSpatialTileEndToEnd(t *testing.T) {
	vaneBin := findVaneBin(t)
	modelPath := findReluModel(t)
	inBytes, expBytes := makeReluSurfaceFixtures(t)
	tmp := t.TempDir()

	inPath := filepath.Join(tmp, "in.bin")
	expPath := filepath.Join(tmp, "exp.bin")
	if err := os.WriteFile(inPath, inBytes, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(expPath, expBytes, 0o644); err != nil {
		t.Fatal(err)
	}

	// 1. --strip-height 4 emits 2 verified tasks and matches ReLU under vane sim-hwx
	stripDir := filepath.Join(tmp, "strip4")
	runVane(t, vaneBin, "compile-onnx", "--target", "h17", "--model", modelPath, "--strip-height", "4", "--out-dir", stripDir)
	valOut := runVane(t, vaneBin, "validate", "--hwx", filepath.Join(stripDir, "program.hwx"), "--check-tasks")
	if !strings.Contains(valOut, "status: ok") || !strings.Contains(valOut, "verified_tasks: 2") {
		t.Fatalf("unexpected validate output for strip-height 4:\n%s", valOut)
	}
	simStripPath := filepath.Join(tmp, "sim_strip.bin")
	runVane(t, vaneBin, "sim-hwx", "--hwx", filepath.Join(stripDir, "program.hwx"), "--input", inPath, "--out", simStripPath)
	simStripBytes, err := os.ReadFile(simStripPath)
	if err != nil || !bytes.Equal(simStripBytes, expBytes) {
		t.Fatalf("strip-height 4 sim-hwx output mismatch (err=%v)", err)
	}

	// 2. --spatial-tile 2x2 emits semantic spatial_tile chain.json with border_mode="zero"
	//    and stitches exact full-frame ReLU output through vane-runner run-chain.
	tileDir := filepath.Join(tmp, "tile2x2")
	runVane(t, vaneBin, "compile-onnx", "--target", "h17", "--model", modelPath, "--spatial-tile", "2x2", "--out-dir", tileDir)
	tileValOut := runVane(t, vaneBin, "validate", "--hwx", filepath.Join(tileDir, "prog_0", "program.hwx"), "--check-tasks")
	if !strings.Contains(tileValOut, "status: ok") || !strings.Contains(tileValOut, "verified_tasks: 1") {
		t.Fatalf("unexpected validate output for spatial-tile prog_0:\n%s", tileValOut)
	}
	trTile := newCLIChainTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, func(_ int, inputs [][]byte) []byte {
		return reluSurfaceCompute(inputs, len(inputs[0]))
	})
	var stdout, stderr bytes.Buffer
	rc := runCLI([]string{
		"run-chain",
		"--chain", filepath.Join(tileDir, "chain.json"),
		"--input", inPath,
		"--expected", expPath,
		"--runs", "2",
		"--max-ulp", "0",
		"--json",
	}, trTile, &stdout, &stderr)
	if rc != 0 {
		t.Fatalf("run-chain spatial-tile 2x2 failed rc=%d stderr=%s", rc, stderr.String())
	}
	var rep ane.ChainReport
	if err := json.Unmarshal(stdout.Bytes(), &rep); err != nil {
		t.Fatalf("parse spatial-tile ChainReport: %v\nstdout=%s", err, stdout.String())
	}
	if rep.Kind != ane.ChainKindSpatialTile || rep.Verification != ane.ChainVerificationSemantic ||
		rep.TileCount != 4 || len(rep.Outputs) != 1 || rep.Outputs[0].Comparison == nil || !rep.Outputs[0].Comparison.Passed {
		t.Fatalf("unexpected spatial-tile ChainReport: %+v", rep)
	}
}

func TestRunAltInputMockTransport(t *testing.T) {
	vaneBin := findVaneBin(t)
	modelPath := findReluModel(t)
	tmp := t.TempDir()
	outDir := filepath.Join(tmp, "relu_alt")
	runVane(t, vaneBin, "compile-onnx", "--target", "h17", "--model", modelPath, "--out-dir", outDir)

	var manifest struct {
		Surfaces []struct {
			Span int `json:"span"`
		} `json:"surfaces"`
	}
	mRaw, err := os.ReadFile(filepath.Join(outDir, "manifest.json"))
	if err != nil {
		t.Fatalf("read manifest: %v", err)
	}
	if err := json.Unmarshal(mRaw, &manifest); err != nil {
		t.Fatalf("parse manifest: %v", err)
	}
	inSpan := manifest.Surfaces[0].Span
	inA := make([]uint16, inSpan/2)
	inB := make([]uint16, inSpan/2)
	for i := range inA {
		inA[i] = fp16.FromFloat64(float64(i%7+1) * 0.25)
		inB[i] = fp16.FromFloat64(float64(i%5+2) * 0.5)
	}
	inAPath := filepath.Join(tmp, "inA.bin")
	inBPath := filepath.Join(tmp, "inB.bin")
	_ = os.WriteFile(inAPath, fp16.EncodeLE(inA), 0o644)
	_ = os.WriteFile(inBPath, fp16.EncodeLE(inB), 0o644)

	// 1. Copy mode and in-place mode with --alt-input --runs 4
	for _, inPlace := range []bool{false, true} {
		var observed [][]byte
		tr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{
			"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
		}, func(inputs [][]byte, _ int) []byte {
			cp := make([]byte, len(inputs[0]))
			copy(cp, inputs[0])
			observed = append(observed, cp)
			// Return deterministic transform of input (XOR low byte with 0x55)
			out := make([]byte, len(inputs[0]))
			for i, b := range inputs[0] {
				out[i] = b ^ 0x55
			}
			return out
		})

		args := []string{
			"run",
			"--hwx", filepath.Join(outDir, "program.hwx"),
			"--manifest", filepath.Join(outDir, "manifest.json"),
			"--input", inAPath,
			"--alt-input", inBPath,
			"--runs", "4",
			"--json",
		}
		if inPlace {
			args = append(args, "--in-place")
		}
		var stdout, stderr bytes.Buffer
		if rc := runCLI(args, tr, &stdout, &stderr); rc != 0 {
			t.Fatalf("run --alt-input (inPlace=%t) failed rc=%d stderr=%s", inPlace, rc, stderr.String())
		}
		if len(observed) != 4 {
			t.Fatalf("expected 4 runs, got %d", len(observed))
		}
		rawA := fp16.EncodeLE(inA)
		rawB := fp16.EncodeLE(inB)
		if !bytes.Equal(observed[0], rawA) || !bytes.Equal(observed[1], rawB) ||
			!bytes.Equal(observed[2], rawA) || !bytes.Equal(observed[3], rawB) {
			t.Fatalf("inputs did not alternate A, B, A, B (inPlace=%t)", inPlace)
		}
		var rep ane.RunReport
		if err := json.Unmarshal(stdout.Bytes(), &rep); err != nil {
			t.Fatalf("parse run report: %v", err)
		}
		if !rep.Repeatable || rep.AltOutputSHA256 == "" || rep.OutputSHA256 == rep.AltOutputSHA256 {
			t.Fatalf("unexpected alt-input report: repeatable=%t sha=%s alt_sha=%s",
				rep.Repeatable, rep.OutputSHA256, rep.AltOutputSHA256)
		}
	}

	// 2. Non-deterministic alt-input run (run 4 disagrees with run 2) must fail
	callIdx := 0
	badTr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, func(inputs [][]byte, _ int) []byte {
		callIdx++
		out := make([]byte, len(inputs[0]))
		copy(out, inputs[0])
		if callIdx == 4 {
			out[0] ^= 0xff // corrupt 2nd execution of alt-input
		}
		return out
	})
	var stdout, stderr bytes.Buffer
	rc := runCLI([]string{
		"run",
		"--hwx", filepath.Join(outDir, "program.hwx"),
		"--manifest", filepath.Join(outDir, "manifest.json"),
		"--input", inAPath,
		"--alt-input", inBPath,
		"--runs", "4",
	}, badTr, &stdout, &stderr)
	if rc == 0 || !strings.Contains(stderr.String(), "non-deterministic alt-input") {
		t.Fatalf("expected non-deterministic alt-input failure, got rc=%d stderr=%s", rc, stderr.String())
	}

	// 3. --alt-input with --runs 1 must fail cleanly instead of silently skipping alt input
	stdout.Reset()
	stderr.Reset()
	rc = runCLI([]string{
		"run",
		"--hwx", filepath.Join(outDir, "program.hwx"),
		"--manifest", filepath.Join(outDir, "manifest.json"),
		"--input", inAPath,
		"--alt-input", inBPath,
		"--runs", "1",
	}, badTr, &stdout, &stderr)
	if rc == 0 || !strings.Contains(stderr.String(), "--alt-input requires --runs >= 2") {
		t.Fatalf("expected --alt-input --runs 1 failure, got rc=%d stderr=%s", rc, stderr.String())
	}
}

func TestGraphCliValidationGuards(t *testing.T) {
	tmp := t.TempDir()

	// gen-graph rejects mismatched explicit cin on conv1x1/conv3x3
	badCinSpec := filepath.Join(tmp, "bad_cin.json")
	_ = os.WriteFile(badCinSpec, []byte(`{
		"target": "h17",
		"inputs": [{"name": "x", "c": 8, "h": 4, "w": 8}],
		"nodes": [{"id": "c1", "op": "conv1x1", "inputs": ["x"], "cin": 16, "cout": 8}]
	}`), 0o644)
	var stdout, stderr bytes.Buffer
	if rc := runCLI([]string{"gen-graph", "--spec", badCinSpec, "--out-dir", filepath.Join(tmp, "out_cin")}, nil, &stdout, &stderr); rc == 0 || !strings.Contains(stderr.String(), "cin 16 != input channels 8") {
		t.Fatalf("expected gen-graph cin mismatch error, got rc=%d stderr=%s", rc, stderr.String())
	}

	// gen-graph rejects incompatible PE broadcast dimensions
	badBcastSpec := filepath.Join(tmp, "bad_bcast.json")
	_ = os.WriteFile(badBcastSpec, []byte(`{
		"target": "h17",
		"inputs": [
			{"name": "x", "c": 8, "h": 4, "w": 8},
			{"name": "z", "c": 4, "h": 4, "w": 8}
		],
		"nodes": [{"id": "p1", "op": "pe", "pe_op": "add", "inputs": ["x", "z"]}]
	}`), 0o644)
	stderr.Reset()
	if rc := runCLI([]string{"gen-graph", "--spec", badBcastSpec, "--out-dir", filepath.Join(tmp, "out_bcast")}, nil, &stdout, &stderr); rc == 0 || !strings.Contains(stderr.String(), "incompatible broadcast") {
		t.Fatalf("expected gen-graph broadcast mismatch error, got rc=%d stderr=%s", rc, stderr.String())
	}
}

func TestRunWarmupAndLatencyStatsCLI(t *testing.T) {
	vaneBin := findVaneBin(t)
	modelPath := findReluModel(t)
	tmp := t.TempDir()
	outDir := filepath.Join(tmp, "relu_warmup")
	runVane(t, vaneBin, "compile-onnx", "--target", "h17", "--model", modelPath, "--out-dir", outDir)

	var calls int
	tr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, func(inputs [][]byte, _ int) []byte {
		calls++
		cp := make([]byte, len(inputs[0]))
		copy(cp, inputs[0])
		return cp
	})

	// JSON output includes warmup, min_ms, median_ms, p95_ms, mean_ms and exact timed count
	var stdout, stderr bytes.Buffer
	rc := runCLI([]string{
		"run",
		"--hwx", filepath.Join(outDir, "program.hwx"),
		"--manifest", filepath.Join(outDir, "manifest.json"),
		"--warmup", "2",
		"--runs", "4",
		"--json",
	}, tr, &stdout, &stderr)
	if rc != 0 {
		t.Fatalf("run --warmup 2 --runs 4 --json failed rc=%d stderr=%s", rc, stderr.String())
	}
	if calls != 6 {
		t.Fatalf("expected 6 total mock calls (2 warmup + 4 timed), got %d", calls)
	}
	var rep ane.RunReport
	if err := json.Unmarshal(stdout.Bytes(), &rep); err != nil {
		t.Fatalf("unmarshal RunReport: %v", err)
	}
	if rep.Warmup != 2 || rep.Runs != 4 || len(rep.LatenciesMS) != 4 {
		t.Fatalf("unexpected report counts: warmup=%d runs=%d len(latencies)=%d", rep.Warmup, rep.Runs, len(rep.LatenciesMS))
	}
	if rep.MinMS > rep.MedianMS || rep.MedianMS > rep.P95MS {
		t.Fatalf("unexpected stats ordering: min=%v median=%v p95=%v", rep.MinMS, rep.MedianMS, rep.P95MS)
	}

	// Human-readable output prints warmup=, min_ms=, median_ms=, p95_ms=, mean_ms=
	stdout.Reset()
	stderr.Reset()
	rc = runCLI([]string{
		"run",
		"--hwx", filepath.Join(outDir, "program.hwx"),
		"--manifest", filepath.Join(outDir, "manifest.json"),
		"--warmup", "1",
		"--runs", "3",
	}, tr, &stdout, &stderr)
	if rc != 0 {
		t.Fatalf("run text output failed rc=%d stderr=%s", rc, stderr.String())
	}
	txt := stdout.String()
	for _, want := range []string{"warmup=1", "min_ms=", "median_ms=", "p95_ms=", "mean_ms="} {
		if !strings.Contains(txt, want) {
			t.Fatalf("expected %q in run text output, got: %s", want, txt)
		}
	}

	// Negative --warmup rejected cleanly
	stdout.Reset()
	stderr.Reset()
	if rc := runCLI([]string{
		"run",
		"--hwx", filepath.Join(outDir, "program.hwx"),
		"--warmup", "-1",
	}, tr, &stdout, &stderr); rc == 0 || !strings.Contains(stderr.String(), "--warmup must be >= 0") {
		t.Fatalf("expected negative --warmup error, got rc=%d stderr=%s", rc, stderr.String())
	}
}

func makeTestAnecBytes(t *testing.T) []byte {
	t.Helper()
	payload := make([]byte, 0x200)
	binary.LittleEndian.PutUint32(payload[0:4], 0x00001234)
	buf := make([]byte, ane.AnecHeaderSize+len(payload))
	binary.LittleEndian.PutUint64(buf[0x000:0x008], uint64(len(payload)))
	binary.LittleEndian.PutUint32(buf[0x008:0x00c], 0x100) // td_size
	binary.LittleEndian.PutUint32(buf[0x00c:0x010], 1)     // td_count
	binary.LittleEndian.PutUint64(buf[0x010:0x018], 0x100) // tsk_size
	binary.LittleEndian.PutUint64(buf[0x018:0x020], 0x100) // krn_size
	binary.LittleEndian.PutUint32(buf[0x020:0x024], 1)     // src_count
	binary.LittleEndian.PutUint32(buf[0x024:0x028], 1)     // dst_count
	binary.LittleEndian.PutUint32(buf[0x028+4*0:], 1)      // tiles[0] = 16 KiB
	binary.LittleEndian.PutUint32(buf[0x028+4*4:], 1)      // tiles[4] (dst0) = 16 KiB
	binary.LittleEndian.PutUint32(buf[0x028+4*5:], 1)      // tiles[5] (src0) = 16 KiB
	copy(buf[ane.AnecHeaderSize:], payload)
	return buf
}

func TestMultiABIProbeAndRunAnecCLI(t *testing.T) {
	mixedTr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {GetCapsErr: syscall.ENOTTY},
		"/dev/accel/accel1": {ABIVersion: ane.ABIV1, ChipFamily: ane.ChipH13},
		"/dev/accel/accel2": {ABIVersion: ane.ABIV2, ChipFamily: ane.ChipH14, SectionSize: 24, BindSize: 24, ExecIOSize: 32},
		"/dev/accel/accel3": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH16},
		"/dev/accel/accel4": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, nil)

	// 1. probe without --abi lists all 4 ANE devices (v1, v2, v3/H16, v3/H17)
	var stdout, stderr bytes.Buffer
	if rc := runCLI([]string{"probe"}, mixedTr, &stdout, &stderr); rc != 0 {
		t.Fatalf("probe failed rc=%d stderr=%s", rc, stderr.String())
	}
	text := stdout.String()
	for _, want := range []string{
		"device=/dev/accel/accel1 abi=v1 chip=H13 caps_size=32\n",
		"device=/dev/accel/accel2 abi=v2 chip=H14 caps_size=32 section_size=24 bind_size=24 exec_io_size=32\n",
		"device=/dev/accel/accel3 abi=v3 chip=H16 caps_size=32\n",
		"device=/dev/accel/accel4 abi=v3 chip=H17 caps_size=32\n",
	} {
		if !strings.Contains(text, want) {
			t.Fatalf("probe text missing %q:\n%s", want, text)
		}
	}

	// 2. probe --abi 1 filters to H13 only
	stdout.Reset()
	stderr.Reset()
	if rc := runCLI([]string{"probe", "--abi", "1", "--json"}, mixedTr, &stdout, &stderr); rc != 0 {
		t.Fatalf("probe --abi 1 --json failed rc=%d stderr=%s", rc, stderr.String())
	}
	var devs []ane.DeviceCaps
	if err := json.Unmarshal(stdout.Bytes(), &devs); err != nil || len(devs) != 1 || devs[0].ABIVersion != ane.ABIV1 || devs[0].ChipFamily != ane.ChipH13 {
		t.Fatalf("unexpected probe --abi 1 JSON: %s (err=%v)", stdout.String(), err)
	}

	// 3. probe --json reports all 4 devices including v2 sizes
	stdout.Reset()
	stderr.Reset()
	if rc := runCLI([]string{"probe", "--json"}, mixedTr, &stdout, &stderr); rc != 0 {
		t.Fatalf("probe --json failed rc=%d stderr=%s", rc, stderr.String())
	}
	devs = nil
	if err := json.Unmarshal(stdout.Bytes(), &devs); err != nil || len(devs) != 4 {
		t.Fatalf("unexpected probe --json: %s (err=%v)", stdout.String(), err)
	}
	if devs[1].SectionSize != 24 || devs[1].BindSize != 24 || devs[1].ExecIOSize != 32 {
		t.Fatalf("expected ABI v2 size fields in JSON, got %+v", devs[1])
	}

	// 4. run-anec end-to-end on mock H13 ABI v1 device
	tmp := t.TempDir()
	anecPath := filepath.Join(tmp, "model.anec")
	inPath := filepath.Join(tmp, "in.bin")
	expPath := filepath.Join(tmp, "exp.bin")
	outPath := filepath.Join(tmp, "out.bin")
	jsonPath := filepath.Join(tmp, "report.json")

	if err := os.WriteFile(anecPath, makeTestAnecBytes(t), 0o644); err != nil {
		t.Fatal(err)
	}
	elemCount := ane.PageSize16K / 2
	inVals := make([]uint16, elemCount)
	expVals := make([]uint16, elemCount)
	for i := range inVals {
		v := float64(i%19-9) * 0.25
		inVals[i] = fp16.FromFloat64(v)
		if v < 0 {
			v = 0
		}
		expVals[i] = fp16.FromFloat64(v)
	}
	if err := os.WriteFile(inPath, fp16.EncodeLE(inVals), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(expPath, fp16.EncodeLE(expVals), 0o644); err != nil {
		t.Fatal(err)
	}

	h13Tr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
		"/dev/accel/accel1": {ABIVersion: ane.ABIV1, ChipFamily: ane.ChipH13},
	}, reluSurfaceCompute)

	stdout.Reset()
	stderr.Reset()
	rc := runCLI([]string{
		"run-anec",
		"--anec", anecPath,
		"--input", inPath,
		"--expected", expPath,
		"--runs", "3",
		"--warmup", "1",
		"--output-out", outPath,
		"--json-out", jsonPath,
		"--json",
	}, h13Tr, &stdout, &stderr)
	if rc != 0 {
		t.Fatalf("run-anec failed rc=%d stderr=%s", rc, stderr.String())
	}
	var rep ane.RunReport
	if err := json.Unmarshal(stdout.Bytes(), &rep); err != nil {
		t.Fatalf("parse run-anec JSON: %v\n%s", err, stdout.String())
	}
	if rep.Mode != "abi-v1" || rep.ABIVersion != ane.ABIV1 || rep.ChipFamily != ane.ChipH13 || rep.Runs != 3 || rep.Warmup != 1 || !rep.Repeatable {
		t.Fatalf("unexpected run-anec report: %+v", rep)
	}
	if rep.Comparison == nil || !rep.Comparison.Passed {
		t.Fatalf("expected comparison passed, got %+v", rep.Comparison)
	}
	if h13Tr.SubmitCalls != 4 || h13Tr.ActiveBOCount() != 0 || h13Tr.TotalAllocatedBOs == 0 || h13Tr.TotalAllocatedBOs != h13Tr.TotalFreedBOs {
		t.Fatalf("expected 4 submits and leak-free BO lifecycle, got submits=%d activeBOs=%d alloc=%d freed=%d",
			h13Tr.SubmitCalls, h13Tr.ActiveBOCount(), h13Tr.TotalAllocatedBOs, h13Tr.TotalFreedBOs)
	}
	gotOut, err := os.ReadFile(outPath)
	if err != nil || !bytes.Equal(gotOut, fp16.EncodeLE(expVals)) {
		t.Fatalf("run-anec --output-out mismatch (err=%v)", err)
	}
	if _, err := os.Stat(jsonPath); err != nil {
		t.Fatalf("run-anec --json-out missing: %v", err)
	}

	// 5. run-anec returns ExitSkip (4) when only H17/v3 or no device is present
	h17OnlyTr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, nil)
	stdout.Reset()
	stderr.Reset()
	if rc := runCLI([]string{"run-anec", "--anec", anecPath}, h17OnlyTr, &stdout, &stderr); rc != ane.ExitSkip {
		t.Fatalf("run-anec on H17-only device rc=%d, want %d", rc, ane.ExitSkip)
	}

	emptyTr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{}, nil)
	stdout.Reset()
	stderr.Reset()
	if rc := runCLI([]string{"run-anec", "--anec", anecPath}, emptyTr, &stdout, &stderr); rc != ane.ExitSkip {
		t.Fatalf("run-anec on empty device set rc=%d, want %d", rc, ane.ExitSkip)
	}
}

func TestValidatePackedRange(t *testing.T) {
	alignedMax := (math.MaxInt / 64) * 64

	validCases := []struct {
		name            string
		offset, size    int
		bufLen, wantEnd int
	}{
		{"full_buffer", 0, 64, 64, 64},
		{"second_slice", 64, 64, 128, 128},
		{"max_int_boundary", math.MaxInt - 64, 64, math.MaxInt, math.MaxInt},
	}
	for _, tc := range validCases {
		t.Run("valid_"+tc.name, func(t *testing.T) {
			end, err := ane.CheckedSliceRange(tc.offset, tc.size, tc.bufLen)
			if err != nil {
				t.Fatalf("CheckedSliceRange(%d, %d, %d) unexpected error: %v", tc.offset, tc.size, tc.bufLen, err)
			}
			if end != tc.wantEnd {
				t.Fatalf("CheckedSliceRange(%d, %d, %d) = %d, want %d", tc.offset, tc.size, tc.bufLen, end, tc.wantEnd)
			}
		})
	}

	invalidCases := []struct {
		name                 string
		offset, size, bufLen int
		wantSub              string
	}{
		{"negative_offset", -64, 64, 256, "invalid slice"},
		{"zero_size", 0, 0, 256, "invalid slice"},
		{"negative_size", 0, -64, 256, "invalid slice"},
		{"negative_buflen", 0, 64, -1, "exceeds output size"},
		{"offset_gt_buflen", 320, 64, 256, "exceeds output size"},
		{"size_gt_remaining", 192, 128, 256, "exceeds output size"},
		{"overflow_max_minus_63_plus_128", math.MaxInt - 63, 128, 256, "overflows int"},
		{"overflow_aligned_max_plus_64", alignedMax, 64, math.MaxInt, "overflows int"},
		{"overflow_small_offset_max_size", 64, math.MaxInt, 256, "overflows int"},
		{"overflow_max_offset_plus_1", math.MaxInt, 1, math.MaxInt, "overflows int"},
	}
	for _, tc := range invalidCases {
		t.Run("invalid_"+tc.name, func(t *testing.T) {
			if end, err := ane.CheckedSliceRange(tc.offset, tc.size, tc.bufLen); err == nil {
				t.Fatalf("CheckedSliceRange(%d, %d, %d) unexpectedly succeeded with end=%d", tc.offset, tc.size, tc.bufLen, end)
			} else if !strings.Contains(err.Error(), tc.wantSub) {
				t.Fatalf("CheckedSliceRange(%d, %d, %d) err=%q, want substring %q", tc.offset, tc.size, tc.bufLen, err.Error(), tc.wantSub)
			}
		})
	}
}

func TestPackedOutputManifestOverflowAndBounds(t *testing.T) {
	tmp := t.TempDir()
	const inSpan = 256
	const outSpan = 256

	hwxPath := filepath.Join(tmp, "program.hwx")
	if err := os.WriteFile(hwxPath, makeCLISyntheticHWX(ane.ChipH17, []cliTestSurface{
		{dir: 1, size: inSpan},
		{dir: 2, size: outSpan},
	}), 0o644); err != nil {
		t.Fatal(err)
	}
	manifestPath := filepath.Join(tmp, "manifest.json")
	validManifest := `{"verification":"semantic","outputs":[{"name":"y0","offset":0,"bytes":128},{"name":"y1","offset":128,"bytes":128}]}`
	if err := os.WriteFile(manifestPath, []byte(validManifest), 0o644); err != nil {
		t.Fatal(err)
	}

	inBytes := make([]byte, inSpan)
	altInBytes := make([]byte, inSpan)
	for i := range inBytes {
		inBytes[i] = byte(i & 0x3f)
		altInBytes[i] = byte((i + 17) & 0x3f)
	}
	packedOut := make([]byte, outSpan)
	altPackedOut := make([]byte, outSpan)
	for i := range packedOut {
		packedOut[i] = byte((i + 3) & 0x7f)
		altPackedOut[i] = packedOut[i] ^ 0x55
	}
	inPath := filepath.Join(tmp, "in.bin")
	altInPath := filepath.Join(tmp, "alt_in.bin")
	if err := os.WriteFile(inPath, inBytes, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(altInPath, altInBytes, 0o644); err != nil {
		t.Fatal(err)
	}

	tr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, func(inputs [][]byte, _ int) []byte {
		cp := make([]byte, outSpan)
		if bytes.Equal(inputs[0], altInBytes) {
			copy(cp, altPackedOut)
		} else {
			copy(cp, packedOut)
		}
		return cp
	})

	alignedMax := (math.MaxInt / 64) * 64
	badCases := []struct {
		name     string
		manifest string
		wantErr  string
		withAlt  bool
	}{
		{
			name:     "single_overflow_aligned_max_plus_64",
			manifest: fmt.Sprintf(`{"verification":"semantic","outputs":[{"name":"y0","offset":%d,"bytes":64}]}`, alignedMax),
			wantErr:  "overflows int",
		},
		{
			name:     "single_overflow_max_minus_63_plus_128",
			manifest: fmt.Sprintf(`{"verification":"semantic","outputs":[{"name":"y0","offset":%d,"bytes":128}]}`, math.MaxInt-63),
			wantErr:  "overflows int",
		},
		{
			name:     "multi_overflow_second_entry_before_overlap",
			manifest: fmt.Sprintf(`{"verification":"semantic","outputs":[{"name":"y0","offset":0,"bytes":64},{"name":"y1","offset":%d,"bytes":64}]}`, alignedMax),
			wantErr:  "overflows int",
			withAlt:  true,
		},
		{
			name:     "multi_overflow_small_offset_max_bytes",
			manifest: fmt.Sprintf(`{"verification":"semantic","outputs":[{"name":"y0","offset":64,"bytes":%d},{"name":"y1","offset":0,"bytes":64}]}`, math.MaxInt),
			wantErr:  "overflows int",
			withAlt:  true,
		},
		{
			name:     "offset_exceeds_out_bytes",
			manifest: fmt.Sprintf(`{"verification":"semantic","outputs":[{"name":"y0","offset":0,"bytes":64},{"name":"y1","offset":%d,"bytes":64}]}`, outSpan+64),
			wantErr:  "exceeds output size",
			withAlt:  true,
		},
		{
			name:     "bytes_exceeds_remaining_out_bytes",
			manifest: fmt.Sprintf(`{"verification":"semantic","outputs":[{"name":"y0","offset":0,"bytes":64},{"name":"y1","offset":64,"bytes":%d}]}`, outSpan),
			wantErr:  "exceeds output size",
			withAlt:  true,
		},
	}

	for _, tc := range badCases {
		t.Run(tc.name, func(t *testing.T) {
			badPath := filepath.Join(tmp, tc.name+".json")
			if err := os.WriteFile(badPath, []byte(tc.manifest), 0o644); err != nil {
				t.Fatal(err)
			}
			args := []string{"run", "--hwx", hwxPath, "--manifest", badPath, "--input", inPath}
			if tc.withAlt {
				args = append(args, "--alt-input", altInPath, "--runs", "2")
			}
			var stdout, stderr bytes.Buffer
			rc := runCLI(args, tr, &stdout, &stderr)
			if rc == 0 {
				t.Fatalf("expected non-zero exit code for %s, got 0 (stdout=%s)", tc.name, stdout.String())
			}
			if !strings.Contains(stderr.String(), tc.wantErr) {
				t.Fatalf("expected stderr containing %q for %s, got %q", tc.wantErr, tc.name, stderr.String())
			}
		})
	}

	// Verify valid packed multi-output with alt-inputs passes cleanly.
	var stdout, stderr bytes.Buffer
	rc := runCLI([]string{
		"run",
		"--hwx", hwxPath,
		"--manifest", manifestPath,
		"--input", inPath,
		"--alt-input", altInPath,
		"--runs", "2",
		"--json",
	}, tr, &stdout, &stderr)
	if rc != 0 {
		t.Fatalf("valid packed multi-output with alt-input failed rc=%d stderr=%s", rc, stderr.String())
	}
	var rep ane.RunReport
	if err := json.Unmarshal(stdout.Bytes(), &rep); err != nil {
		t.Fatalf("parse RunReport: %v\nstdout=%s", err, stdout.String())
	}
	if len(rep.Outputs) != 2 ||
		rep.Outputs[0].AltOutputSHA256 == "" || rep.Outputs[1].AltOutputSHA256 == "" ||
		rep.Outputs[0].AltOutputSHA256 == rep.Outputs[0].OutputSHA256 ||
		rep.Outputs[1].AltOutputSHA256 == rep.Outputs[1].OutputSHA256 {
		t.Fatalf("unexpected valid packed multi-output report: %+v", rep)
	}
}

func TestCmdRunManifestHardening(t *testing.T) {
	tmp := t.TempDir()
	const surfBytes = 64

	hwxPath := filepath.Join(tmp, "program.hwx")
	if err := os.WriteFile(hwxPath, makeCLISyntheticHWX(ane.ChipH17, []cliTestSurface{
		{dir: 1, size: surfBytes},
		{dir: 2, size: surfBytes},
	}), 0o644); err != nil {
		t.Fatal(err)
	}

	writeInput := func(name string, firstElem uint16) string {
		vals := make([]uint16, surfBytes/2)
		vals[0] = firstElem
		for i := 1; i < len(vals); i++ {
			vals[i] = fp16.FromFloat64(1.0)
		}
		p := filepath.Join(tmp, name)
		if err := os.WriteFile(p, fp16.EncodeLE(vals), 0o644); err != nil {
			t.Fatal(err)
		}
		return p
	}
	cleanPath := writeInput("clean.bin", fp16.FromFloat64(0.5))
	negZeroPath := writeInput("neg_zero.bin", 0x8000)
	nanPath := writeInput("nan.bin", 0x7e00)

	tr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, func(inputs [][]byte, _ int) []byte {
		cp := make([]byte, len(inputs[0]))
		copy(cp, inputs[0])
		return cp
	})

	// 1. cmdRun rejects manifests without verification == "semantic"
	verifRejectCases := []struct {
		name     string
		manifest string
	}{
		{"omitted_verification", `{"outputs":[{"name":"y","offset":0,"bytes":64}]}`},
		{"empty_verification", `{"verification":"","outputs":[{"name":"y","offset":0,"bytes":64}]}`},
		{"semantic_post_ptq", `{"verification":"semantic_post_ptq","outputs":[{"name":"y","offset":0,"bytes":64}]}`},
		{"hwx_only", `{"verification":"hwx_only","outputs":[{"name":"y","offset":0,"bytes":64}]}`},
		{"unknown", `{"verification":"unverified","outputs":[{"name":"y","offset":0,"bytes":64}]}`},
	}
	for _, tc := range verifRejectCases {
		t.Run("reject_"+tc.name, func(t *testing.T) {
			mp := filepath.Join(tmp, tc.name+".json")
			if err := os.WriteFile(mp, []byte(tc.manifest), 0o644); err != nil {
				t.Fatal(err)
			}
			var stdout, stderr bytes.Buffer
			rc := runCLI([]string{"run", "--hwx", hwxPath, "--manifest", mp, "--input", cleanPath}, tr, &stdout, &stderr)
			if rc == 0 || !strings.Contains(stderr.String(), "invalid verification") {
				t.Fatalf("cmdRun(%s) rc=%d stderr=%q, want non-zero with invalid verification", tc.name, rc, stderr.String())
			}
		})
	}

	// 2. cmdRun enforces requires_non_nan_inputs and requires_ne_norm_inputs on --input and --alt-input
	nonNaNMan := filepath.Join(tmp, "non_nan.json")
	neNormMan := filepath.Join(tmp, "ne_norm.json")
	if err := os.WriteFile(nonNaNMan, []byte(`{"verification":"semantic","requires_non_nan_inputs":true,"outputs":[{"name":"y","offset":0,"bytes":64}]}`), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(neNormMan, []byte(`{"verification":"semantic","requires_ne_norm_inputs":true,"outputs":[{"name":"y","offset":0,"bytes":64}]}`), 0o644); err != nil {
		t.Fatal(err)
	}

	fp16RejectCases := []struct {
		name    string
		manPath string
		inPath  string
		altPath string
		wantSub string
	}{
		{"non_nan_rejects_nan_primary", nonNaNMan, nanPath, "", "FP16 NaN"},
		{"non_nan_rejects_nan_alt", nonNaNMan, cleanPath, nanPath, "alt-input[0] contains FP16 NaN"},
		{"ne_norm_rejects_neg_zero_primary", neNormMan, negZeroPath, "", "FP16 -0.0"},
		{"ne_norm_rejects_nan_primary", neNormMan, nanPath, "", "FP16 NaN"},
		{"ne_norm_rejects_neg_zero_alt", neNormMan, cleanPath, negZeroPath, "alt-input[0] contains FP16 -0.0"},
	}
	for _, tc := range fp16RejectCases {
		t.Run(tc.name, func(t *testing.T) {
			args := []string{"run", "--hwx", hwxPath, "--manifest", tc.manPath, "--input", tc.inPath}
			if tc.altPath != "" {
				args = append(args, "--alt-input", tc.altPath, "--runs", "2")
			}
			var stdout, stderr bytes.Buffer
			rc := runCLI(args, tr, &stdout, &stderr)
			if rc == 0 || !strings.Contains(stderr.String(), tc.wantSub) {
				t.Fatalf("cmdRun(%s) rc=%d stderr=%q, want non-zero with %q", tc.name, rc, stderr.String(), tc.wantSub)
			}
		})
	}

	// Positive control: -0.0 is allowed when only requires_non_nan_inputs is true, and +0.0/finite is allowed for requires_ne_norm_inputs
	var stdout, stderr bytes.Buffer
	if rc := runCLI([]string{"run", "--hwx", hwxPath, "--manifest", nonNaNMan, "--input", negZeroPath}, tr, &stdout, &stderr); rc != 0 {
		t.Fatalf("expected -0.0 to pass when only requires_non_nan_inputs=true, rc=%d stderr=%s", rc, stderr.String())
	}
	stdout.Reset()
	stderr.Reset()
	if rc := runCLI([]string{"run", "--hwx", hwxPath, "--manifest", neNormMan, "--input", cleanPath}, tr, &stdout, &stderr); rc != 0 {
		t.Fatalf("expected clean input to pass when requires_ne_norm_inputs=true, rc=%d stderr=%s", rc, stderr.String())
	}
}

func TestSealCliCompilerInvariants(t *testing.T) {
	vaneBin := findVaneBin(t)
	modelPath := findReluModel(t)
	tmp := t.TempDir()

	// 1. Removed legacy subcommands must fail as unknown subcommands
	for _, deletedCmd := range []string{
		"emit-demo", "sections",
		"compile-pe", "compile-conv1x1", "compile-conv3x3",
		"compile-lut", "compile-graph", "compile-view",
		"compile-linear", "compile-matmul",
	} {
		cmd := exec.Command(vaneBin, deletedCmd)
		outBytes, err := cmd.CombinedOutput()
		if err == nil || !strings.Contains(string(outBytes), "unknown subcommand") {
			t.Fatalf("expected %s to be removed (unknown subcommand), err=%v out=%s", deletedCmd, err, string(outBytes))
		}
	}

	// 2. compile-onnx emits program.hwx + manifest.json + chain.json (NO on-disk LOAD section .bin files),
	//    stamps verification="semantic" + requires_non_nan_inputs=true, and passes default `vane validate`!
	onnxDir := filepath.Join(tmp, "onnx_ok")
	runVane(t, vaneBin, "compile-onnx", "--target", "h17", "--model", modelPath, "--out-dir", onnxDir)
	for _, secFile := range []string{"generic.bin", "operation.bin", "procedure.bin", "text-properties.bin"} {
		if _, statErr := os.Stat(filepath.Join(onnxDir, secFile)); !os.IsNotExist(statErr) {
			t.Fatalf("unexpected on-disk section file %s in %s", secFile, onnxDir)
		}
	}
	valOut := runVane(t, vaneBin, "validate", "--hwx", filepath.Join(onnxDir, "program.hwx"))
	if !strings.Contains(valOut, "status: ok") || !strings.Contains(valOut, "verified_tasks: 1") {
		t.Fatalf("expected default vane validate on compiled ONNX to verify tasks, got:\n%s", valOut)
	}
	meta, err := ane.LoadStageManifestMeta(filepath.Join(onnxDir, "manifest.json"))
	if err != nil {
		t.Fatalf("load manifest.json: %v", err)
	}
	if meta.Verification != ane.ChainVerificationSemantic || !meta.RequiresNonNaNInputs || meta.RequiresNeNormInputs {
		t.Fatalf("unexpected compile-onnx manifest meta: %+v", meta)
	}

	// 3. Default `vane validate` rejects tampered HWX
	rawHwx, err := os.ReadFile(filepath.Join(onnxDir, "program.hwx"))
	if err != nil {
		t.Fatalf("read hwx: %v", err)
	}
	tampered := append([]byte(nil), rawHwx...)
	tampered[0] ^= 0xff
	tamperedPath := filepath.Join(tmp, "tampered.hwx")
	if err := os.WriteFile(tamperedPath, tampered, 0o644); err != nil {
		t.Fatal(err)
	}
	valTamperCmd := exec.Command(vaneBin, "validate", "--hwx", tamperedPath)
	if outBytes, err := valTamperCmd.CombinedOutput(); err == nil {
		t.Fatalf("expected vane validate to reject tampered HWX, got ok:\n%s", string(outBytes))
	}
}
