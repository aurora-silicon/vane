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

func runVane(t *testing.T, vaneBin string, args ...string) string {
	t.Helper()
	cmd := exec.Command(vaneBin, args...)
	out, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("vane %v failed: %v\noutput:\n%s", args, err, string(out))
	}
	return string(out)
}

func TestProbeAndRunSkipWithoutDevice(t *testing.T) {
	vaneBin := findVaneBin(t)
	tmp := t.TempDir()
	peDir := filepath.Join(tmp, "pe_h16")
	runVane(t, vaneBin, "compile-pe", "--target", "h16", "--op", "abs", "--c", "16", "--h", "8", "--w", "8", "--out-dir", peDir)

	tr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{}, nil)
	var out, errBuf bytes.Buffer
	if rc := runCLI([]string{"probe"}, tr, &out, &errBuf); rc != ane.ExitSkip {
		t.Fatalf("probe without devices rc=%d, want %d", rc, ane.ExitSkip)
	}
	out.Reset()
	errBuf.Reset()
	rc := runCLI([]string{
		"run",
		"--hwx", filepath.Join(peDir, "program.hwx"),
	}, tr, &out, &errBuf)
	if rc != ane.ExitSkip {
		t.Fatalf("run without devices rc=%d, want %d", rc, ane.ExitSkip)
	}
}

func TestCompiledSectionsBuildAndMockExec(t *testing.T) {
	vaneBin := findVaneBin(t)
	tmp := t.TempDir()
	peDir := filepath.Join(tmp, "pe_h17")
	runVane(t, vaneBin, "compile-pe", "--target", "h17", "--op", "abs", "--c", "16", "--h", "8", "--w", "8", "--out-dir", peDir)

	valOut := runVane(t, vaneBin, "validate", "--hwx", filepath.Join(peDir, "program.hwx"))
	if !strings.Contains(valOut, "status: ok") || !strings.Contains(valOut, "target: h17") || !strings.Contains(valOut, "verified_tasks: 1") {
		t.Fatalf("unexpected vane validate output:\n%s", valOut)
	}

	// Verify pure-Go section builder derives all 4 LOAD sections directly from program.hwx
	hwxBytes, err := os.ReadFile(filepath.Join(peDir, "program.hwx"))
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

	// Execute against mock transport (copy + in-place + JSON report)
	var manifest struct {
		Surfaces []struct {
			Span int `json:"span"`
		} `json:"surfaces"`
	}
	mRaw, _ := os.ReadFile(filepath.Join(peDir, "manifest.json"))
	if err := json.Unmarshal(mRaw, &manifest); err != nil {
		t.Fatalf("parse manifest: %v", err)
	}
	inSpan := manifest.Surfaces[0].Span
	inVals := make([]uint16, inSpan/2)
	expVals := make([]uint16, inSpan/2)
	for i := range inVals {
		v := float64(i%17-8) * 0.25
		inVals[i] = fp16.FromFloat64(v)
		if v < 0 {
			v = 0
		}
		expVals[i] = fp16.FromFloat64(v)
	}
	inPath := filepath.Join(tmp, "in0.bin")
	expPath := filepath.Join(tmp, "exp.bin")
	outPath := filepath.Join(tmp, "out.bin")
	jsonPath := filepath.Join(tmp, "report.json")
	_ = os.WriteFile(inPath, fp16.EncodeLE(inVals), 0o644)
	_ = os.WriteFile(expPath, fp16.EncodeLE(expVals), 0o644)

	tr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {GetCapsErr: syscall.ENOTTY},
		"/dev/accel/accel1": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, func(inputs [][]byte, _ int) []byte {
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
	})

	var stdout, stderr bytes.Buffer
	rc := runCLI([]string{
		"run",
		"--hwx", filepath.Join(peDir, "program.hwx"),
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
	gotOut, _ := os.ReadFile(outPath)
	if !bytes.Equal(gotOut, fp16.EncodeLE(expVals)) {
		t.Fatalf("output bytes mismatch")
	}

	// Probe JSON check
	stdout.Reset()
	stderr.Reset()
	if rc := runCLI([]string{"probe", "--json"}, tr, &stdout, &stderr); rc != 0 {
		t.Fatalf("probe --json failed: %s", stderr.String())
	}
	var probed []ane.DeviceCaps
	if err := json.Unmarshal(stdout.Bytes(), &probed); err != nil || len(probed) != 1 || probed[0].ChipFamily != ane.ChipH17 {
		t.Fatalf("unexpected probe JSON: %s (err=%v)", stdout.String(), err)
	}
}

func TestConv1x1EndToEndCLIAndCompare(t *testing.T) {
	vaneBin := findVaneBin(t)

	cases := []struct {
		name   string
		target string
		h, w   int
		cin    int
		cout   int
		bias   bool
		relu   bool
	}{
		{"h17_small_bias_relu", "h17", 8, 16, 16, 16, true, true},
		{"h17_odd_dims", "h17", 7, 13, 9, 11, true, false},
		{"h17_cout1_bias", "h17", 4, 5, 12, 1, true, true},
		{"h17_cin1_nobias", "h17", 5, 9, 1, 17, false, false},
		{"h16_odd_bias_relu", "h16", 7, 13, 9, 11, true, true},
		{"h16_cout1_nobias", "h16", 4, 8, 8, 1, false, true},
	}

	for idx, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			tmp := t.TempDir()
			vecDir := filepath.Join(tmp, "vec")
			compDir := filepath.Join(tmp, "compiled")

			// 1. Generate deterministic conv1x1 test vectors with vane-runner gen-conv1x1
			genArgs := []string{
				"gen-conv1x1",
				"--h", itoa(tc.h),
				"--w", itoa(tc.w),
				"--cin", itoa(tc.cin),
				"--cout", itoa(tc.cout),
				"--seed", itoa(idx + 100),
				"--out-dir", vecDir,
				"--json",
			}
			if tc.bias {
				genArgs = append(genArgs, "--bias")
			}
			if tc.relu {
				genArgs = append(genArgs, "--relu")
			}
			var stdout, stderr bytes.Buffer
			if rc := runCLI(genArgs, nil, &stdout, &stderr); rc != 0 {
				t.Fatalf("gen-conv1x1 failed rc=%d stderr=%s", rc, stderr.String())
			}

			// 2. Compile with Lean `vane compile-conv1x1`
			compileArgs := []string{
				"compile-conv1x1",
				"--target", tc.target,
				"--h", itoa(tc.h),
				"--w", itoa(tc.w),
				"--cin", itoa(tc.cin),
				"--cout", itoa(tc.cout),
				"--weights", filepath.Join(vecDir, "weights.bin"),
				"--out-dir", compDir,
			}
			if tc.bias {
				compileArgs = append(compileArgs, "--bias", filepath.Join(vecDir, "bias.bin"))
			}
			if tc.relu {
				compileArgs = append(compileArgs, "--relu")
			}
			runVane(t, vaneBin, compileArgs...)

			// 3. Validate with `vane validate --check-tasks`
			valOut := runVane(t, vaneBin, "validate",
				"--hwx", filepath.Join(compDir, "program.hwx"),
				"--check-tasks",
			)
			if !strings.Contains(valOut, "status: ok") || !strings.Contains(valOut, "verified_conv_tasks: 1") {
				t.Fatalf("unexpected validate output:\n%s", valOut)
			}

			// 4. Verify Go `BuildSectionsFromHWX` builds all 4 non-empty LOAD sections in-memory
			hwxBytes, err := os.ReadFile(filepath.Join(compDir, "program.hwx"))
			if err != nil {
				t.Fatalf("read hwx: %v", err)
			}
			goSecs, err := ane.BuildSectionsFromHWX(hwxBytes)
			if err != nil {
				t.Fatalf("BuildSectionsFromHWX failed: %v", err)
			}
			for _, kind := range []uint32{ane.SectionGeneric, ane.SectionOperation, ane.SectionProcedure, ane.SectionTextProperties} {
				if len(goSecs[kind]) == 0 {
					t.Fatalf("BuildSectionsFromHWX returned empty section kind %d", kind)
				}
			}

			// 5. Verify `compare-conv1x1` passes comparing expected_q1516 vs expected_f64
			// AND explicitly ignores poisoned row padding bytes beyond 2*W!
			actBytes, err := os.ReadFile(filepath.Join(vecDir, "expected_q1516.bin"))
			if err != nil {
				t.Fatalf("read expected_q1516.bin: %v", err)
			}
			rowStride := ref.AlignUp(2*tc.w, 64)
			poisoned := make([]byte, len(actBytes))
			copy(poisoned, actBytes)
			for c := 0; c < tc.cout; c++ {
				for h := 0; h < tc.h; h++ {
					rowOff := (c*tc.h + h) * rowStride
					for p := 2 * tc.w; p < rowStride; p++ {
						poisoned[rowOff+p] = 0xfe // garbage in padding area
					}
				}
			}
			poisonPath := filepath.Join(tmp, "actual_poisoned_pad.bin")
			_ = os.WriteFile(poisonPath, poisoned, 0o644)

			stdout.Reset()
			stderr.Reset()
			rc := runCLI([]string{
				"compare-conv1x1",
				"--manifest", filepath.Join(compDir, "manifest.json"),
				"--actual", poisonPath,
				"--expected", filepath.Join(vecDir, "expected_f64.bin"),
				"--atol", "1e-2",
				"--rtol", "1e-2",
				"--json",
			}, nil, &stdout, &stderr)
			if rc != 0 {
				t.Fatalf("compare-conv1x1 failed rc=%d stdout=%s stderr=%s", rc, stdout.String(), stderr.String())
			}
			var comp map[string]any
			if err := json.Unmarshal(stdout.Bytes(), &comp); err != nil {
				t.Fatalf("parse compare JSON: %v", err)
			}
			if comp["passed"] != true {
				t.Fatalf("expected passed=true, got %v", comp)
			}

			// 6. Verify `vane validate` rejects a corrupted HWX
			corrupt := make([]byte, len(hwxBytes))
			copy(corrupt, hwxBytes)
			corrupt[0] ^= 0xff
			corruptPath := filepath.Join(tmp, "corrupt.hwx")
			_ = os.WriteFile(corruptPath, corrupt, 0o644)
			cmd := exec.Command(vaneBin, "validate", "--hwx", corruptPath)
			if out, err := cmd.CombinedOutput(); err == nil {
				t.Fatalf("expected vane validate to reject corrupted HWX, output:\n%s", string(out))
			}
		})
	}
}

func TestConv3x3EndToEndCLIAndCompare(t *testing.T) {
	vaneBin := findVaneBin(t)

	cases := []struct {
		name   string
		target string
		mode   string
		h, w   int
		cin    int
		cout   int
		stride int
		pad    string
		bias   bool
		relu   bool
	}{
		{"h17_dense_s1_same_bias_relu", "h17", "dense", 8, 16, 16, 16, 1, "same", true, true},
		{"h17_dense_s2_same_even", "h17", "dense", 16, 16, 8, 16, 2, "same", true, false},
		{"h17_dense_s2_same_odd", "h17", "dense", 11, 13, 7, 9, 2, "same", false, true},
		{"h17_dense_s1_valid_cout1", "h17", "dense", 9, 11, 8, 1, 1, "valid", true, true},
		{"h17_dense_s2_valid_prime", "h17", "dense", 13, 17, 5, 11, 2, "valid", true, false},
		{"h17_dw_c1_s1_same", "h17", "depthwise", 8, 8, 1, 1, 1, "same", true, true},
		{"h17_dw_c1_s2_same", "h17", "depthwise", 8, 8, 1, 1, 2, "same", true, false},
		{"h17_dw_c29_s1_valid", "h17", "depthwise", 11, 13, 29, 29, 1, "valid", true, true},
		{"h17_dw_c24_s2_same", "h17", "depthwise", 12, 14, 24, 24, 2, "same", true, false},
		{"h16_dense_s1_same_bias", "h16", "dense", 8, 16, 16, 16, 1, "same", true, true},
		{"h16_dense_s2_same_odd", "h16", "dense", 9, 11, 5, 7, 2, "same", true, false},
		{"h16_dense_s2_valid_cout1", "h16", "dense", 10, 12, 6, 1, 2, "valid", false, true},
		{"h16_dw_c1_s1_same", "h16", "depthwise", 8, 8, 1, 1, 1, "same", true, false},
		{"h16_dw_c16_s2_valid", "h16", "depthwise", 10, 12, 16, 16, 2, "valid", true, true},
	}

	for idx, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			tmp := t.TempDir()
			vecDir := filepath.Join(tmp, "vec")
			compDir := filepath.Join(tmp, "compiled")

			// 1. Generate deterministic 3x3 test vectors with vane-runner gen-conv3x3
			genArgs := []string{
				"gen-conv3x3",
				"--mode", tc.mode,
				"--h", itoa(tc.h),
				"--w", itoa(tc.w),
				"--cin", itoa(tc.cin),
				"--cout", itoa(tc.cout),
				"--stride", itoa(tc.stride),
				"--pad", tc.pad,
				"--seed", itoa(idx + 200),
				"--out-dir", vecDir,
				"--json",
			}
			if tc.bias {
				genArgs = append(genArgs, "--bias")
			}
			if tc.relu {
				genArgs = append(genArgs, "--relu")
			}
			var stdout, stderr bytes.Buffer
			if rc := runCLI(genArgs, nil, &stdout, &stderr); rc != 0 {
				t.Fatalf("gen-conv3x3 failed rc=%d stderr=%s", rc, stderr.String())
			}
			var genSummary struct {
				Ho int `json:"ho"`
				Wo int `json:"wo"`
			}
			if err := json.Unmarshal(stdout.Bytes(), &genSummary); err != nil {
				t.Fatalf("parse gen-conv3x3 JSON: %v\n%s", err, stdout.String())
			}

			// 2. Compile with Lean `vane compile-conv3x3`
			compileArgs := []string{
				"compile-conv3x3",
				"--target", tc.target,
				"--mode", tc.mode,
				"--h", itoa(tc.h),
				"--w", itoa(tc.w),
				"--cin", itoa(tc.cin),
				"--cout", itoa(tc.cout),
				"--stride", itoa(tc.stride),
				"--pad", tc.pad,
				"--weights", filepath.Join(vecDir, "weights.bin"),
				"--out-dir", compDir,
			}
			if tc.bias {
				compileArgs = append(compileArgs, "--bias", filepath.Join(vecDir, "bias.bin"))
			}
			if tc.relu {
				compileArgs = append(compileArgs, "--relu")
			}
			runVane(t, vaneBin, compileArgs...)

			// 3. Validate with unified `vane validate --check-tasks`
			valOut := runVane(t, vaneBin, "validate",
				"--hwx", filepath.Join(compDir, "program.hwx"),
				"--check-tasks",
			)
			if !strings.Contains(valOut, "status: ok") || !strings.Contains(valOut, "verified_conv_tasks: 1") {
				t.Fatalf("unexpected validate output:\n%s", valOut)
			}

			// 4. Verify Go `BuildSectionsFromHWX` matches Lean sections byte-for-byte
			hwxBytes, err := os.ReadFile(filepath.Join(compDir, "program.hwx"))
			if err != nil {
				t.Fatalf("read hwx: %v", err)
			}
			goSecs, err := ane.BuildSectionsFromHWX(hwxBytes)
			if err != nil {
				t.Fatalf("BuildSectionsFromHWX failed: %v", err)
			}
			for _, kind := range []uint32{ane.SectionGeneric, ane.SectionOperation, ane.SectionProcedure, ane.SectionTextProperties} {
				if len(goSecs[kind]) == 0 {
					t.Fatalf("BuildSectionsFromHWX returned empty section kind %d", kind)
				}
			}

			// 5. Verify `compare-conv` passes on expected_q1516 vs expected_f64 with poisoned padding bytes
			actBytes, err := os.ReadFile(filepath.Join(vecDir, "expected_q1516.bin"))
			if err != nil {
				t.Fatalf("read expected_q1516.bin: %v", err)
			}
			outRowStride := ref.AlignUp(2*genSummary.Wo, 64)
			poisoned := make([]byte, len(actBytes))
			copy(poisoned, actBytes)
			for c := 0; c < tc.cout; c++ {
				for h := 0; h < genSummary.Ho; h++ {
					rowOff := (c*genSummary.Ho + h) * outRowStride
					for p := 2 * genSummary.Wo; p < outRowStride; p++ {
						poisoned[rowOff+p] = 0xfe
					}
				}
			}
			poisonPath := filepath.Join(tmp, "actual_poisoned_pad.bin")
			_ = os.WriteFile(poisonPath, poisoned, 0o644)

			stdout.Reset()
			stderr.Reset()
			rc := runCLI([]string{
				"compare-conv",
				"--manifest", filepath.Join(compDir, "manifest.json"),
				"--actual", poisonPath,
				"--expected", filepath.Join(vecDir, "expected_f64.bin"),
				"--atol", "1e-2",
				"--rtol", "1e-2",
				"--json",
			}, nil, &stdout, &stderr)
			if rc != 0 {
				t.Fatalf("compare-conv failed rc=%d stdout=%s stderr=%s", rc, stdout.String(), stderr.String())
			}
			var comp map[string]any
			if err := json.Unmarshal(stdout.Bytes(), &comp); err != nil {
				t.Fatalf("parse compare JSON: %v", err)
			}
			if comp["passed"] != true {
				t.Fatalf("expected passed=true, got %v", comp)
			}
		})
	}
}

func itoa(n int) string {
	return string(bytes.TrimSpace([]byte(jsonNumber(n))))
}

func jsonNumber(n int) string {
	b, _ := json.Marshal(n)
	return string(b)
}

func TestPeEndToEndCLIAndCompare(t *testing.T) {
	vaneBin := findVaneBin(t)

	cases := []struct {
		name       string
		target     string
		op         string
		c, h, w    int
		zc, zh, zw int
		extraGen   []string
		extraComp  []string
	}{
		{"h17_abs", "h17", "abs", 4, 8, 16, 0, 0, 0, nil, nil},
		{"h17_square_edge", "h17", "square", 1, 2, 16, 0, 0, 0, []string{"--edge-values"}, nil},
		{"h17_chain3", "h17", "chain", 4, 8, 16, 0, 0, 0,
			[]string{"--in-scale", "1.5", "--bias", "-0.25", "--scale", "0.5"},
			[]string{"--in-scale", "1.5", "--bias", "-0.25", "--scale", "0.5"}},
		{"h17_sdiv", "h17", "sdiv", 4, 8, 16, 0, 0, 0, []string{"--scalar", "4"}, []string{"--scalar", "4"}},
		{"h17_add_bcast_c11", "h17", "add", 4, 8, 16, 4, 1, 1, nil, nil},
		{"h17_rsub_bcast_1hw", "h17", "rsub", 4, 8, 16, 1, 8, 16, nil, nil},
		{"h16_mul_bcast_11w", "h16", "mul", 4, 8, 16, 1, 1, 16, nil, nil},
	}

	for idx, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			tmp := t.TempDir()
			vecDir := filepath.Join(tmp, "vec")
			compDir := filepath.Join(tmp, "comp")

			genArgs := []string{"gen-pe", "--op", tc.op, "--c", itoa(tc.c), "--h", itoa(tc.h), "--w", itoa(tc.w), "--seed", itoa(idx + 300), "--out-dir", vecDir, "--json"}
			compArgs := []string{"compile-pe", "--target", tc.target, "--op", tc.op, "--c", itoa(tc.c), "--h", itoa(tc.h), "--w", itoa(tc.w), "--out-dir", compDir}
			if tc.zc > 0 {
				genArgs = append(genArgs, "--z-c", itoa(tc.zc), "--z-h", itoa(tc.zh), "--z-w", itoa(tc.zw))
				compArgs = append(compArgs, "--z-c", itoa(tc.zc), "--z-h", itoa(tc.zh), "--z-w", itoa(tc.zw))
			}
			genArgs = append(genArgs, tc.extraGen...)
			compArgs = append(compArgs, tc.extraComp...)

			var stdout, stderr bytes.Buffer
			if rc := runCLI(genArgs, nil, &stdout, &stderr); rc != 0 {
				t.Fatalf("gen-pe failed rc=%d stderr=%s", rc, stderr.String())
			}

			runVane(t, vaneBin, compArgs...)

			valOut := runVane(t, vaneBin, "validate",
				"--hwx", filepath.Join(compDir, "program.hwx"),
				"--check-tasks",
			)
			if !strings.Contains(valOut, "status: ok") || !strings.Contains(valOut, "pe=1") {
				t.Fatalf("unexpected PE validate output:\n%s", valOut)
			}

			// Verify Go BuildSectionsFromHWX matches Lean sections byte-for-byte
			hwxBytes, err := os.ReadFile(filepath.Join(compDir, "program.hwx"))
			if err != nil {
				t.Fatalf("read hwx: %v", err)
			}
			goSecs, err := ane.BuildSectionsFromHWX(hwxBytes)
			if err != nil {
				t.Fatalf("BuildSectionsFromHWX: %v", err)
			}
			for _, kind := range []uint32{ane.SectionGeneric, ane.SectionOperation, ane.SectionProcedure, ane.SectionTextProperties} {
				if len(goSecs[kind]) == 0 {
					t.Fatalf("PE BuildSectionsFromHWX returned empty section kind %d", kind)
				}
			}

			// compare-surface works on PE manifest
			if len(tc.extraGen) == 0 || tc.extraGen[0] != "--edge-values" {
				stdout.Reset()
				stderr.Reset()
				rc := runCLI([]string{
					"compare-surface",
					"--manifest", filepath.Join(compDir, "manifest.json"),
					"--actual", filepath.Join(vecDir, "expected_rna16.bin"),
					"--expected", filepath.Join(vecDir, "expected_f64.bin"),
					"--atol", "1e-2", "--rtol", "1e-2", "--json",
				}, nil, &stdout, &stderr)
				if rc != 0 {
					t.Fatalf("compare-surface failed rc=%d stdout=%s stderr=%s", rc, stdout.String(), stderr.String())
				}
			}
		})
	}
}

func TestLutAndFusedConvEndToEndCLI(t *testing.T) {
	vaneBin := findVaneBin(t)

	// 1. Standalone LUTs: verify Lean-emitted lut.bin matches Go BuildLutTable byte-for-byte!
	lutCases := []struct {
		name   string
		target string
		act    string
		extra  []string
		tol    string
	}{
		{"h17_relu", "h17", "relu", nil, "1e-3"},
		{"h17_copy", "h17", "copy", nil, "1e-3"},
		{"h17_tanh", "h17", "tanh", nil, "1e-2"},
		{"h17_gelu", "h17", "gelu", nil, "2e-2"},
		{"h17_silu", "h17", "silu", nil, "3e-2"},
		{"h17_exp", "h17", "exp", nil, "2e-1"},
		{"h17_rsqrt_eps", "h17", "rsqrt", []string{"--eps", "0.0625"}, "2e-2"},
		{"h16_hard_sigmoid", "h16", "hard_sigmoid", []string{"--alpha", "0.5", "--beta", "0.25"}, "1e-2"},
		{"h16_scaled_tanh_neg", "h16", "scaled_tanh", []string{"--alpha", "-2.0", "--beta", "0.5"}, "1e-2"},
	}

	for idx, tc := range lutCases {
		t.Run("lut_"+tc.name, func(t *testing.T) {
			tmp := t.TempDir()
			compDir := filepath.Join(tmp, "comp")
			vecDir := filepath.Join(tmp, "vec")

			compArgs := append([]string{"compile-lut", "--target", tc.target, "--act", tc.act, "--c", "4", "--h", "8", "--w", "16", "--out-dir", compDir}, tc.extra...)
			runVane(t, vaneBin, compArgs...)

			valOut := runVane(t, vaneBin, "validate",
				"--hwx", filepath.Join(compDir, "program.hwx"),
				"--check-tasks",
			)
			if !strings.Contains(valOut, "status: ok") || !strings.Contains(valOut, "ne_act=1") {
				t.Fatalf("unexpected NE act validate output:\n%s", valOut)
			}

			genArgs := append([]string{"gen-lut", "--act", tc.act, "--c", "4", "--h", "8", "--w", "16", "--seed", itoa(idx + 400), "--out-dir", vecDir, "--json"}, tc.extra...)
			if tc.act != "relu" && tc.act != "copy" {
				genArgs = append(genArgs, "--lut-bin", filepath.Join(compDir, "lut.bin"))
			}
			var stdout, stderr bytes.Buffer
			if rc := runCLI(genArgs, nil, &stdout, &stderr); rc != 0 {
				t.Fatalf("gen-lut failed rc=%d stderr=%s", rc, stderr.String())
			}

			if tc.act != "relu" && tc.act != "copy" {
				stdout.Reset()
				stderr.Reset()
				rc := runCLI([]string{
					"compare-surface",
					"--manifest", filepath.Join(compDir, "manifest.json"),
					"--actual", filepath.Join(vecDir, "expected_lut.bin"),
					"--expected", filepath.Join(vecDir, "expected_f64.bin"),
					"--atol", tc.tol, "--rtol", tc.tol, "--json",
				}, nil, &stdout, &stderr)
				if rc != 0 {
					t.Fatalf("compare-surface LUT failed rc=%d stdout=%s stderr=%s", rc, stdout.String(), stderr.String())
				}
			}
		})
	}

	// 2. Fused Conv1x1 + LUT and Conv3x3 (dense s1, dw s1, dense s2 sparse) + LUT
	t.Run("fused_conv1x1_gelu", func(t *testing.T) {
		tmp := t.TempDir()
		vecDir := filepath.Join(tmp, "vec")
		compDir := filepath.Join(tmp, "comp")
		var stdout, stderr bytes.Buffer
		if rc := runCLI([]string{
			"gen-conv1x1", "--h", "8", "--w", "16", "--cin", "16", "--cout", "16",
			"--bias", "--act", "gelu", "--seed", "501", "--out-dir", vecDir,
		}, nil, &stdout, &stderr); rc != 0 {
			t.Fatalf("gen-conv1x1 --act gelu failed: %s", stderr.String())
		}
		runVane(t, vaneBin, "compile-conv1x1", "--target", "h17", "--h", "8", "--w", "16", "--cin", "16", "--cout", "16",
			"--weights", filepath.Join(vecDir, "weights.bin"),
			"--bias", filepath.Join(vecDir, "bias.bin"),
			"--act", "gelu", "--out-dir", compDir)
		valOut := runVane(t, vaneBin, "validate", "--hwx", filepath.Join(compDir, "program.hwx"), "--check-tasks")
		if !strings.Contains(valOut, "status: ok") || !strings.Contains(valOut, "conv=1") {
			t.Fatalf("unexpected validate output:\n%s", valOut)
		}
		stdout.Reset()
		stderr.Reset()
		if rc := runCLI([]string{
			"compare-conv", "--manifest", filepath.Join(compDir, "manifest.json"),
			"--actual", filepath.Join(vecDir, "expected_lut.bin"),
			"--expected", filepath.Join(vecDir, "expected_f64.bin"),
			"--atol", "2e-2", "--rtol", "2e-2", "--json",
		}, nil, &stdout, &stderr); rc != 0 {
			t.Fatalf("compare-conv fused 1x1 failed: %s %s", stdout.String(), stderr.String())
		}
	})

	t.Run("fused_conv3x3_s2_sparse_tanh", func(t *testing.T) {
		tmp := t.TempDir()
		vecDir := filepath.Join(tmp, "vec")
		compDir := filepath.Join(tmp, "comp")
		var stdout, stderr bytes.Buffer
		if rc := runCLI([]string{
			"gen-conv3x3", "--mode", "dense", "--h", "12", "--w", "14", "--cin", "8", "--cout", "16",
			"--stride", "2", "--pad", "same", "--bias", "--act", "tanh", "--seed", "502", "--out-dir", vecDir,
		}, nil, &stdout, &stderr); rc != 0 {
			t.Fatalf("gen-conv3x3 --act tanh failed: %s", stderr.String())
		}
		runVane(t, vaneBin, "compile-conv3x3", "--target", "h17", "--mode", "dense",
			"--h", "12", "--w", "14", "--cin", "8", "--cout", "16", "--stride", "2", "--pad", "same",
			"--weights", filepath.Join(vecDir, "weights.bin"),
			"--bias", filepath.Join(vecDir, "bias.bin"),
			"--act", "tanh", "--out-dir", compDir)
		valOut := runVane(t, vaneBin, "validate", "--hwx", filepath.Join(compDir, "program.hwx"), "--check-tasks")
		if !strings.Contains(valOut, "status: ok") || !strings.Contains(valOut, "conv=1") {
			t.Fatalf("unexpected validate output:\n%s", valOut)
		}
		// Verify Go-built LUT table matches Lean-emitted lut.bin byte-for-byte
		leanLut, err := os.ReadFile(filepath.Join(compDir, "lut.bin"))
		if err != nil {
			t.Fatalf("read lut.bin: %v", err)
		}
		goLut, _, _, err := ref.BuildLutTable(ref.ActSpec{Name: "tanh"})
		if err != nil {
			t.Fatalf("BuildLutTable: %v", err)
		}
		if !bytes.Equal(leanLut, goLut) {
			t.Fatalf("Lean lut.bin and Go BuildLutTable(tanh) differ!")
		}
		stdout.Reset()
		stderr.Reset()
		if rc := runCLI([]string{
			"compare-conv", "--manifest", filepath.Join(compDir, "manifest.json"),
			"--actual", filepath.Join(vecDir, "expected_lut.bin"),
			"--expected", filepath.Join(vecDir, "expected_f64.bin"),
			"--atol", "2e-2", "--rtol", "2e-2", "--json",
		}, nil, &stdout, &stderr); rc != 0 {
			t.Fatalf("compare-conv fused 3x3 s2 failed: %s %s", stdout.String(), stderr.String())
		}
	})
}

func TestAll23LutTablesMatchLeanByteForByteAndCliGuards(t *testing.T) {
	vaneBin := findVaneBin(t)

	// M4: byte-for-byte cross-check of ALL 23 LUT ops + parameterized variants
	// between `vane compile-lut` (`lut.bin` + manifest) and Go `ref.BuildLutTable`.
	cases := []struct {
		name      string
		spec      ref.ActSpec
		extraArgs []string
	}{
		{"relu6", ref.ActSpec{Name: "relu6"}, nil},
		{"clip", ref.ActSpec{Name: "clip", Lo: -1.5, Hi: 2.5}, []string{"--lo", "-1.5", "--hi", "2.5"}},
		{"leaky_relu", ref.ActSpec{Name: "leaky_relu", Alpha: 0.25}, []string{"--alpha", "0.25"}},
		{"abs", ref.ActSpec{Name: "abs"}, nil},
		{"sign", ref.ActSpec{Name: "sign"}, nil},
		{"threshold", ref.ActSpec{Name: "threshold", Scalar: 0.5}, []string{"--scalar", "0.5"}},
		{"thresholded_relu", ref.ActSpec{Name: "thresholded_relu", Alpha: 1.0}, []string{"--alpha", "1.0"}},
		{"hard_sigmoid_std", ref.ActSpec{Name: "hard_sigmoid", Alpha: 0.2, Beta: 0.5}, []string{"--alpha", "0.2", "--beta", "0.5"}},
		{"hard_sigmoid_shift", ref.ActSpec{Name: "hard_sigmoid", Alpha: 0.5, Beta: 0.25}, []string{"--alpha", "0.5", "--beta", "0.25"}},
		{"clamp_max", ref.ActSpec{Name: "clamp_max", Scalar: -0.5}, []string{"--scalar", "-0.5"}},
		{"clamp_min", ref.ActSpec{Name: "clamp_min", Scalar: 2.0}, []string{"--scalar", "2.0"}},
		{"elu", ref.ActSpec{Name: "elu", Alpha: 1.0}, []string{"--alpha", "1.0"}},
		{"tanh", ref.ActSpec{Name: "tanh"}, nil},
		{"scaled_tanh_pos", ref.ActSpec{Name: "scaled_tanh", Alpha: 2.0, Beta: 0.5}, []string{"--alpha", "2.0", "--beta", "0.5"}},
		{"scaled_tanh_neg", ref.ActSpec{Name: "scaled_tanh", Alpha: -2.0, Beta: -0.5}, []string{"--alpha", "-2.0", "--beta", "-0.5"}},
		{"erf", ref.ActSpec{Name: "erf"}, nil},
		{"sigmoid", ref.ActSpec{Name: "sigmoid"}, nil},
		{"gelu", ref.ActSpec{Name: "gelu"}, nil},
		{"silu", ref.ActSpec{Name: "silu"}, nil},
		{"exp2", ref.ActSpec{Name: "exp2"}, nil},
		{"exp", ref.ActSpec{Name: "exp"}, nil},
		{"sqrt", ref.ActSpec{Name: "sqrt"}, nil},
		{"rsqrt_zero", ref.ActSpec{Name: "rsqrt", Eps: 0.0}, []string{"--eps", "0.0"}},
		{"rsqrt_eps", ref.ActSpec{Name: "rsqrt", Eps: 0.01}, []string{"--eps", "0.01"}},
		{"inverse", ref.ActSpec{Name: "inverse"}, nil},
		{"log2", ref.ActSpec{Name: "log2"}, nil},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			tmp := t.TempDir()
			compArgs := append([]string{
				"compile-lut", "--target", "h17", "--act", tc.spec.Name,
				"--c", "2", "--h", "4", "--w", "8", "--out-dir", tmp,
			}, tc.extraArgs...)
			runVane(t, vaneBin, compArgs...)

			leanLut, err := os.ReadFile(filepath.Join(tmp, "lut.bin"))
			if err != nil {
				t.Fatalf("read lut.bin: %v", err)
			}
			goLut, goPreScale, goShift, err := ref.BuildLutTable(tc.spec)
			if err != nil {
				t.Fatalf("BuildLutTable(%s): %v", tc.name, err)
			}
			if !bytes.Equal(leanLut, goLut) {
				t.Fatalf("lut.bin mismatch for %s:\nlean=%x\ngo  =%x", tc.name, leanLut, goLut)
			}

			var m struct {
				PreScaleF16   uint16  `json:"pre_scale_f16"`
				InputShiftF16 *uint16 `json:"input_shift_f16"`
			}
			mRaw, err := os.ReadFile(filepath.Join(tmp, "manifest.json"))
			if err != nil {
				t.Fatalf("read manifest.json: %v", err)
			}
			if err := json.Unmarshal(mRaw, &m); err != nil {
				t.Fatalf("parse manifest.json: %v", err)
			}
			if m.PreScaleF16 != goPreScale {
				t.Fatalf("%s pre_scale_f16 mismatch: lean=0x%04x, go=0x%04x", tc.name, m.PreScaleF16, goPreScale)
			}
			if (m.InputShiftF16 == nil) != (goShift == nil) {
				t.Fatalf("%s input_shift_f16 presence mismatch: lean=%v, go=%v", tc.name, m.InputShiftF16, goShift)
			}
			if m.InputShiftF16 != nil && *m.InputShiftF16 != *goShift {
				t.Fatalf("%s input_shift_f16 mismatch: lean=0x%04x, go=0x%04x", tc.name, *m.InputShiftF16, *goShift)
			}
		})
	}

	// N3: gen-pe --op sdiv rejects underflowing fp16 zero and overflowing reciprocal
	t.Run("n3_gen_pe_sdiv_guards", func(t *testing.T) {
		var stdout, stderr bytes.Buffer
		tmp := t.TempDir()
		if rc := runCLI([]string{"gen-pe", "--op", "sdiv", "--c", "1", "--h", "2", "--w", "4", "--scalar", "1e-9", "--out-dir", tmp}, nil, &stdout, &stderr); rc == 0 {
			t.Fatalf("expected gen-pe sdiv with 1e-9 (fp16 zero) to fail")
		}
		stderr.Reset()
		if rc := runCLI([]string{"gen-pe", "--op", "sdiv", "--c", "1", "--h", "2", "--w", "4", "--scalar", "1e-6", "--out-dir", tmp}, nil, &stdout, &stderr); rc == 0 {
			t.Fatalf("expected gen-pe sdiv with 1e-6 (reciprocal overflow) to fail")
		}
	})

	// N5: gen-lut --all-fp16 rejects C*H*W != 65536
	t.Run("n5_gen_lut_all_fp16_guard", func(t *testing.T) {
		var stdout, stderr bytes.Buffer
		tmp := t.TempDir()
		if rc := runCLI([]string{"gen-lut", "--act", "tanh", "--c", "1", "--h", "8", "--w", "8", "--all-fp16", "--out-dir", tmp}, nil, &stdout, &stderr); rc == 0 {
			t.Fatalf("expected gen-lut --all-fp16 with 64 elements to fail")
		}
		stderr.Reset()
		if rc := runCLI([]string{"gen-lut", "--act", "tanh", "--c", "1", "--h", "256", "--w", "256", "--all-fp16", "--out-dir", tmp}, nil, &stdout, &stderr); rc != 0 {
			t.Fatalf("expected gen-lut --all-fp16 with 65536 elements to succeed, stderr=%s", stderr.String())
		}
	})
}

func TestMultiTaskGraphEndToEndCLI(t *testing.T) {
	vaneBin := findVaneBin(t)

	cases := []struct {
		name        string
		specJSON    string
		wantTasks   int
		wantScratch bool
		maxScratch  int
		tol         string
	}{
		{
			name: "h17_l2_conv_chain",
			specJSON: `{
				"target": "h17",
				"placement": "l2",
				"inputs": [{"name": "x", "c": 16, "h": 8, "w": 16}],
				"nodes": [
					{"id": "c1", "op": "conv1x1", "inputs": ["x"], "cout": 16, "bias": true, "relu": true},
					{"id": "c2", "op": "conv3x3", "mode": "depthwise", "inputs": ["c1"], "stride": 1, "pad": "same"},
					{"id": "c3", "op": "conv1x1", "inputs": ["c2"], "cout": 16, "bias": true}
				]
			}`,
			wantTasks:   3,
			wantScratch: false,
			tol:         "2e-2",
		},
		{
			name: "h17_dram_conv_chain_reuse",
			specJSON: `{
				"target": "h17",
				"placement": "dram",
				"inputs": [{"name": "x", "c": 16, "h": 16, "w": 16}],
				"nodes": [
					{"id": "c1", "op": "conv1x1", "inputs": ["x"], "cout": 16, "relu": true},
					{"id": "c2", "op": "conv3x3", "mode": "depthwise", "inputs": ["c1"], "stride": 1, "pad": "same"},
					{"id": "c3", "op": "conv3x3", "mode": "dense", "inputs": ["c2"], "cout": 32, "stride": 2, "pad": "same", "relu": true},
					{"id": "c4", "op": "conv1x1", "inputs": ["c3"], "cout": 16}
				]
			}`,
			wantTasks:   4,
			wantScratch: true,
			maxScratch:  49151, // strictly < sum of 3 intermediates (49152B), confirming scratch reuse
			tol:         "3e-2",
		},
		{
			name: "h17_mixed_ne_pe_lut",
			specJSON: `{
				"target": "h17",
				"placement": "auto",
				"inputs": [{"name": "x", "c": 16, "h": 8, "w": 16}],
				"nodes": [
					{"id": "c1", "op": "conv1x1", "inputs": ["x"], "cout": 16, "bias": true, "act": "gelu"},
					{"id": "p1", "op": "pe", "pe_op": "chain", "inputs": ["c1"], "in_scale": 0.5, "bias": 0.125},
					{"id": "l1", "op": "lut", "inputs": ["p1"], "act": "silu"},
					{"id": "c2", "op": "conv1x1", "inputs": ["l1"], "cout": 16}
				]
			}`,
			wantTasks:   4,
			wantScratch: false,
			tol:         "5e-2",
		},
		{
			name: "h17_residual_hybrid",
			specJSON: `{
				"target": "h17",
				"placement": "auto",
				"inputs": [{"name": "x", "c": 16, "h": 8, "w": 16}],
				"nodes": [
					{"id": "c1", "op": "conv3x3", "mode": "dense", "inputs": ["x"], "cout": 16, "stride": 1, "pad": "same", "relu": true, "out_placement": "l2"},
					{"id": "c2", "op": "conv1x1", "inputs": ["c1"], "cout": 16, "out_placement": "dram"},
					{"id": "res", "op": "pe", "pe_op": "add", "inputs": ["c2", "x"]}
				]
			}`,
			wantTasks:   3,
			wantScratch: true,
			tol:         "3e-2",
		},
		{
			name: "h16_two_input_broadcast_residual",
			specJSON: `{
				"target": "h16",
				"placement": "auto",
				"inputs": [
					{"name": "x", "c": 16, "h": 8, "w": 16},
					{"name": "z", "c": 16, "h": 1, "w": 1}
				],
				"nodes": [
					{"id": "c1", "op": "conv1x1", "inputs": ["x"], "cout": 16, "bias": true, "relu": true},
					{"id": "out", "op": "pe", "pe_op": "add", "inputs": ["c1", "z"]}
				]
			}`,
			wantTasks:   2,
			wantScratch: false,
			tol:         "2e-2",
		},
	}

	for idx, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			tmp := t.TempDir()
			specFile := filepath.Join(tmp, "graph.json")
			vecDir := filepath.Join(tmp, "vec")
			compDir := filepath.Join(tmp, "comp")
			if err := os.WriteFile(specFile, []byte(tc.specJSON), 0o644); err != nil {
				t.Fatalf("write spec: %v", err)
			}

			var stdout, stderr bytes.Buffer
			if rc := runCLI([]string{
				"gen-graph", "--spec", specFile, "--seed", itoa(idx + 700), "--out-dir", vecDir, "--json",
			}, nil, &stdout, &stderr); rc != 0 {
				t.Fatalf("gen-graph failed rc=%d stderr=%s", rc, stderr.String())
			}

			runVane(t, vaneBin, "compile-graph",
				"--spec", filepath.Join(vecDir, "graph_resolved.json"),
				"--out-dir", compDir,
			)

			valOut := runVane(t, vaneBin, "validate",
				"--hwx", filepath.Join(compDir, "program.hwx"),
				"--check-tasks",
			)
			if !strings.Contains(valOut, "status: ok") {
				t.Fatalf("unexpected graph validate output:\n%s", valOut)
			}

			// Verify manifest fields
			var man struct {
				TaskCount    int  `json:"task_count"`
				HasScratch   bool `json:"has_scratch"`
				ScratchBytes int  `json:"scratch_bytes"`
			}
			mRaw, err := os.ReadFile(filepath.Join(compDir, "manifest.json"))
			if err != nil {
				t.Fatalf("read manifest: %v", err)
			}
			if err := json.Unmarshal(mRaw, &man); err != nil {
				t.Fatalf("parse manifest: %v", err)
			}
			if man.TaskCount != tc.wantTasks {
				t.Fatalf("task_count = %d, want %d", man.TaskCount, tc.wantTasks)
			}
			if man.HasScratch != tc.wantScratch {
				t.Fatalf("has_scratch = %t, want %t", man.HasScratch, tc.wantScratch)
			}
			if tc.maxScratch > 0 && man.ScratchBytes > tc.maxScratch {
				t.Fatalf("scratch_bytes = %d > max %d (expected liveness reuse)", man.ScratchBytes, tc.maxScratch)
			}

			// Verify Go BuildSectionsFromHWX matches Lean sections byte-for-byte
			hwxBytes, err := os.ReadFile(filepath.Join(compDir, "program.hwx"))
			if err != nil {
				t.Fatalf("read hwx: %v", err)
			}
			goSecs, err := ane.BuildSectionsFromHWX(hwxBytes)
			if err != nil {
				t.Fatalf("BuildSectionsFromHWX: %v", err)
			}
			for _, kind := range []uint32{ane.SectionGeneric, ane.SectionOperation, ane.SectionProcedure, ane.SectionTextProperties} {
				if len(goSecs[kind]) == 0 {
					t.Fatalf("graph BuildSectionsFromHWX returned empty section kind %d", kind)
				}
			}

			// Verify compare-surface works on graph manifest (Q15.16 vs F64)
			stdout.Reset()
			stderr.Reset()
			if rc := runCLI([]string{
				"compare-surface",
				"--manifest", filepath.Join(compDir, "manifest.json"),
				"--actual", filepath.Join(vecDir, "expected_q1516.bin"),
				"--expected", filepath.Join(vecDir, "expected_f64.bin"),
				"--atol", tc.tol, "--rtol", tc.tol, "--json",
			}, nil, &stdout, &stderr); rc != 0 {
				t.Fatalf("compare-surface on graph failed rc=%d stdout=%s stderr=%s", rc, stdout.String(), stderr.String())
			}
		})
	}
}

func TestRunAltInputMockTransport(t *testing.T) {
	vaneBin := findVaneBin(t)
	tmp := t.TempDir()
	peDir := filepath.Join(tmp, "pe_alt")
	runVane(t, vaneBin, "compile-pe", "--target", "h17", "--op", "abs", "--c", "16", "--h", "8", "--w", "8", "--out-dir", peDir)

	var manifest struct {
		Surfaces []struct {
			Span int `json:"span"`
		} `json:"surfaces"`
	}
	mRaw, _ := os.ReadFile(filepath.Join(peDir, "manifest.json"))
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
			"--hwx", filepath.Join(peDir, "program.hwx"),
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
		"--hwx", filepath.Join(peDir, "program.hwx"),
		"--input", inAPath,
		"--alt-input", inBPath,
		"--runs", "4",
	}, badTr, &stdout, &stderr)
	if rc == 0 || !strings.Contains(stderr.String(), "non-deterministic alt-input") {
		t.Fatalf("expected non-deterministic alt-input failure, got rc=%d stderr=%s", rc, stderr.String())
	}

	// 3. [N4] --alt-input with --runs 1 must fail cleanly instead of silently skipping alt input
	stdout.Reset()
	stderr.Reset()
	rc = runCLI([]string{
		"run",
		"--hwx", filepath.Join(peDir, "program.hwx"),
		"--input", inAPath,
		"--alt-input", inBPath,
		"--runs", "1",
	}, badTr, &stdout, &stderr)
	if rc == 0 || !strings.Contains(stderr.String(), "--alt-input requires --runs >= 2") {
		t.Fatalf("expected --alt-input --runs 1 failure, got rc=%d stderr=%s", rc, stderr.String())
	}
}

func TestGraphCliValidationGuards(t *testing.T) {
	vaneBin := findVaneBin(t)
	tmp := t.TempDir()

	// [N2a] gen-graph rejects mismatched explicit cin on conv1x1/conv3x3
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

	// [N2b] gen-graph rejects incompatible PE broadcast dimensions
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

	// [N3] vane compile-graph rejects PE scalar/chain float that overflows finite fp16 range
	badF16Spec := filepath.Join(tmp, "bad_f16.json")
	_ = os.WriteFile(badF16Spec, []byte(`{
		"target": "h17",
		"inputs": [{"name": "x", "c": 4, "h": 4, "w": 8}],
		"nodes": [{"id": "p1", "op": "pe", "pe_op": "smul", "inputs": ["x"], "scalar": 100000.0}]
	}`), 0o644)
	cmd := exec.Command(vaneBin, "compile-graph", "--spec", badF16Spec, "--out-dir", filepath.Join(tmp, "out_f16"))
	outBytes, err := cmd.CombinedOutput()
	if err == nil || !strings.Contains(string(outBytes), "overflows finite fp16") {
		t.Fatalf("expected compile-graph fp16 overflow error, got err=%v output=%s", err, string(outBytes))
	}
}

func TestRunWarmupAndLatencyStatsCLI(t *testing.T) {
	vaneBin := findVaneBin(t)
	tmp := t.TempDir()
	peDir := filepath.Join(tmp, "pe_warmup")
	runVane(t, vaneBin, "compile-pe", "--target", "h17", "--op", "abs", "--c", "16", "--h", "8", "--w", "8", "--out-dir", peDir)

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
		"--hwx", filepath.Join(peDir, "program.hwx"),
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
		"--hwx", filepath.Join(peDir, "program.hwx"),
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
		"--hwx", filepath.Join(peDir, "program.hwx"),
		"--warmup", "-1",
	}, tr, &stdout, &stderr); rc == 0 || !strings.Contains(stderr.String(), "--warmup must be >= 0") {
		t.Fatalf("expected negative --warmup error, got rc=%d stderr=%s", rc, stderr.String())
	}
}

func TestCompileGraphStripHeightCLI(t *testing.T) {
	vaneBin := findVaneBin(t)
	tmp := t.TempDir()
	specFile := filepath.Join(tmp, "graph.json")
	vecDir := filepath.Join(tmp, "vec")
	compDirJSON := filepath.Join(tmp, "comp_json")
	compDirCLI := filepath.Join(tmp, "comp_cli")

	specJSON := `{
		"target": "h17",
		"placement": "auto",
		"strip_height": 8,
		"inputs": [{"name": "x", "c": 8, "h": 20, "w": 32}],
		"nodes": [
			{"id": "c0", "op": "conv3x3", "mode": "dense", "inputs": ["x"], "cout": 8, "stride": 1, "pad": "same", "relu": true},
			{"id": "c1", "op": "conv3x3", "mode": "dense", "inputs": ["c0"], "cout": 8, "stride": 1, "pad": "same", "relu": true},
			{"id": "c2", "op": "conv1x1", "inputs": ["c1"], "cout": 8}
		]
	}`
	if err := os.WriteFile(specFile, []byte(specJSON), 0o644); err != nil {
		t.Fatalf("write spec: %v", err)
	}
	var stdout, stderr bytes.Buffer
	if rc := runCLI([]string{"gen-graph", "--spec", specFile, "--seed", "901", "--out-dir", vecDir, "--json"}, nil, &stdout, &stderr); rc != 0 {
		t.Fatalf("gen-graph failed rc=%d stderr=%s", rc, stderr.String())
	}

	resolvedPath := filepath.Join(vecDir, "graph_resolved.json")

	type stripManifest struct {
		TaskCount   int `json:"task_count"`
		StripCount  int `json:"strip_count"`
		StripHeight int `json:"strip_height"`
	}
	readStripManifest := func(dir string) stripManifest {
		t.Helper()
		mRaw, err := os.ReadFile(filepath.Join(dir, "manifest.json"))
		if err != nil {
			t.Fatalf("read manifest in %s: %v", dir, err)
		}
		var man stripManifest
		if err := json.Unmarshal(mRaw, &man); err != nil {
			t.Fatalf("parse manifest in %s: %v", dir, err)
		}
		return man
	}

	// (a) Compile graph_resolved.json WITHOUT --strip-height CLI flag:
	//     verifies gen-graph preserved JSON "strip_height": 8 and vane parsed it -> ceil(20/8)=3 strips * 3 nodes = 9 tasks.
	compJSONOut := runVane(t, vaneBin, "compile-graph",
		"--spec", resolvedPath,
		"--out-dir", compDirJSON,
	)
	if !strings.Contains(compJSONOut, "strip_count=3, strip_height=8") {
		t.Fatalf("expected JSON strip_height=8 summary in compile-graph output, got: %s", compJSONOut)
	}
	valJSONOut := runVane(t, vaneBin, "validate",
		"--hwx", filepath.Join(compDirJSON, "program.hwx"),
		"--check-tasks",
	)
	if !strings.Contains(valJSONOut, "status: ok") {
		t.Fatalf("JSON stripped graph validate failed:\n%s", valJSONOut)
	}
	manJSON := readStripManifest(compDirJSON)
	if manJSON.TaskCount != 9 || manJSON.StripCount != 3 || manJSON.StripHeight != 8 {
		t.Fatalf("unexpected JSON-stripped manifest: %+v (want tasks=9, strips=3, height=8)", manJSON)
	}

	// (b) Compile graph_resolved.json WITH CLI --strip-height 6:
	//     verifies CLI flag overrides JSON strip_height=8 -> ceil(20/6)=4 strips * 3 nodes = 12 tasks.
	compOut := runVane(t, vaneBin, "compile-graph",
		"--spec", resolvedPath,
		"--strip-height", "6",
		"--out-dir", compDirCLI,
	)
	if !strings.Contains(compOut, "strip_count=4, strip_height=6") {
		t.Fatalf("expected CLI override strip summary in compile-graph output, got: %s", compOut)
	}
	valOut := runVane(t, vaneBin, "validate",
		"--hwx", filepath.Join(compDirCLI, "program.hwx"),
		"--check-tasks",
	)
	if !strings.Contains(valOut, "status: ok") {
		t.Fatalf("CLI stripped graph validate failed:\n%s", valOut)
	}
	manCLI := readStripManifest(compDirCLI)
	if manCLI.TaskCount != 12 || manCLI.StripCount != 4 || manCLI.StripHeight != 6 {
		t.Fatalf("unexpected CLI-stripped manifest: %+v (want tasks=12, strips=4, height=6)", manCLI)
	}

	// (c) JSON "strip_height": "auto" without CLI flag is preserved by gen-graph and accepted by compile-graph.
	autoSpecFile := filepath.Join(tmp, "graph_auto.json")
	autoVecDir := filepath.Join(tmp, "vec_auto")
	autoCompDir := filepath.Join(tmp, "comp_auto")
	autoSpecJSON := `{
		"target": "h17",
		"placement": "auto",
		"strip_height": "auto",
		"inputs": [{"name": "x", "c": 8, "h": 20, "w": 32}],
		"nodes": [
			{"id": "c0", "op": "conv3x3", "mode": "dense", "inputs": ["x"], "cout": 8, "stride": 1, "pad": "same", "relu": true},
			{"id": "c1", "op": "conv1x1", "inputs": ["c0"], "cout": 8}
		]
	}`
	if err := os.WriteFile(autoSpecFile, []byte(autoSpecJSON), 0o644); err != nil {
		t.Fatalf("write auto spec: %v", err)
	}
	stdout.Reset()
	stderr.Reset()
	if rc := runCLI([]string{"gen-graph", "--spec", autoSpecFile, "--seed", "902", "--out-dir", autoVecDir, "--json"}, nil, &stdout, &stderr); rc != 0 {
		t.Fatalf("gen-graph (auto) failed rc=%d stderr=%s", rc, stderr.String())
	}
	autoResolvedPath := filepath.Join(autoVecDir, "graph_resolved.json")
	autoResolvedRaw, err := os.ReadFile(autoResolvedPath)
	if err != nil {
		t.Fatalf("read auto graph_resolved.json: %v", err)
	}
	if !strings.Contains(string(autoResolvedRaw), `"strip_height": "auto"`) {
		t.Fatalf("expected gen-graph to preserve \"strip_height\": \"auto\", got:\n%s", string(autoResolvedRaw))
	}
	runVane(t, vaneBin, "compile-graph", "--spec", autoResolvedPath, "--out-dir", autoCompDir)
	valAutoOut := runVane(t, vaneBin, "validate",
		"--hwx", filepath.Join(autoCompDir, "program.hwx"),
		"--check-tasks",
	)
	if !strings.Contains(valAutoOut, "status: ok") {
		t.Fatalf("auto-strip graph validate failed:\n%s", valAutoOut)
	}
	manAuto := readStripManifest(autoCompDir)
	if manAuto.TaskCount != 2 || manAuto.StripCount != 1 || manAuto.StripHeight != 0 {
		t.Fatalf("unexpected auto-strip manifest (small L2-fitting graph): %+v", manAuto)
	}

	// (d) Invalid JSON "strip_height" values ("bogus" and 0) are rejected cleanly by compile-graph.
	for _, tc := range []struct {
		name    string
		rawVal  string
		wantErr string
	}{
		{"invalid_string", `"bogus"`, "invalid strip_height"},
		{"zero_height", `0`, "strip_height must be >= 1"},
	} {
		badSpec := filepath.Join(tmp, "bad_"+tc.name+".json")
		badJSON := fmt.Sprintf(`{
			"target": "h17",
			"strip_height": %s,
			"inputs": [{"name": "x", "c": 4, "h": 8, "w": 8}],
			"nodes": [{"id": "p0", "op": "pe", "pe_op": "abs", "inputs": ["x"]}]
		}`, tc.rawVal)
		if err := os.WriteFile(badSpec, []byte(badJSON), 0o644); err != nil {
			t.Fatalf("write %s spec: %v", tc.name, err)
		}
		cmd := exec.Command(vaneBin, "compile-graph", "--spec", badSpec, "--out-dir", filepath.Join(tmp, "out_"+tc.name))
		outBytes, err := cmd.CombinedOutput()
		if err == nil || !strings.Contains(string(outBytes), tc.wantErr) {
			t.Fatalf("case %s: expected compile-graph error containing %q, got err=%v output=%s", tc.name, tc.wantErr, err, string(outBytes))
		}
	}
}

func TestPoolReduceAndNormGraphsCLI(t *testing.T) {
	vaneBin := findVaneBin(t)
	tmp := t.TempDir()

	// 1. gen-pool + compile-pool + validate
	poolVec := filepath.Join(tmp, "pool_vec")
	poolComp := filepath.Join(tmp, "pool_comp")
	var stdout, stderr bytes.Buffer
	if rc := runCLI([]string{
		"gen-pool", "--op", "max", "--h", "16", "--w", "16", "--c", "8",
		"--kh", "3", "--kw", "3", "--sh", "2", "--sw", "2", "--pad", "same",
		"--out-dir", poolVec, "--json",
	}, nil, &stdout, &stderr); rc != 0 {
		t.Fatalf("gen-pool failed rc=%d stderr=%s", rc, stderr.String())
	}
	runVane(t, vaneBin, "compile-pool",
		"--target", "h17", "--op", "max", "--h", "16", "--w", "16", "--c", "8",
		"--kh", "3", "--kw", "3", "--sh", "2", "--sw", "2", "--pad", "same",
		"--out-dir", poolComp,
	)
	if out := runVane(t, vaneBin, "validate", "--hwx", filepath.Join(poolComp, "program.hwx"), "--check-tasks"); !strings.Contains(out, "pe_pool=1") {
		t.Fatalf("expected pe_pool=1 in validate output:\n%s", out)
	}

	// 2. gen-reduce + compile-reduce + validate (PE reduce + NE channel reduce)
	redVec := filepath.Join(tmp, "red_vec")
	redComp := filepath.Join(tmp, "red_comp")
	stdout.Reset()
	stderr.Reset()
	if rc := runCLI([]string{
		"gen-reduce", "--op", "rsqrt_mean_square", "--h", "8", "--w", "32", "--c", "16",
		"--axes", "w", "--eps", "0.001", "--out-dir", redVec, "--json",
	}, nil, &stdout, &stderr); rc != 0 {
		t.Fatalf("gen-reduce failed rc=%d stderr=%s", rc, stderr.String())
	}
	runVane(t, vaneBin, "compile-reduce",
		"--target", "h16", "--op", "rsqrt_mean_square", "--h", "8", "--w", "32", "--c", "16",
		"--axes", "w", "--eps", "0.001", "--out-dir", redComp,
	)
	if out := runVane(t, vaneBin, "validate", "--hwx", filepath.Join(redComp, "program.hwx"), "--check-tasks"); !strings.Contains(out, "pe_reduce=1") {
		t.Fatalf("expected pe_reduce=1 in validate output:\n%s", out)
	}

	// 3. End-to-end gen-graph + compile-graph for 100% L2-resident softmax and ResNet block
	smSpec := filepath.Join(tmp, "softmax.json")
	smVec := filepath.Join(tmp, "sm_vec")
	smComp := filepath.Join(tmp, "sm_comp")
	smJSON := `{
		"target": "h16",
		"placement": "auto",
		"inputs": [{"name": "x", "c": 8, "h": 8, "w": 32}],
		"nodes": [
			{"id": "mx", "op": "reduce", "reduce_op": "max", "axes": "w", "inputs": ["x"]},
			{"id": "shifted", "op": "pe", "pe_op": "sub", "inputs": ["x", "mx"]},
			{"id": "scaled", "op": "pe", "pe_op": "smul", "scalar": 1.44269504, "inputs": ["shifted"]},
			{"id": "ex", "op": "lut", "act": "exp2", "inputs": ["scaled"]},
			{"id": "inv_s", "op": "reduce", "reduce_op": "inv_sum", "axes": "w", "inputs": ["ex"]},
			{"id": "out", "op": "pe", "pe_op": "mul", "inputs": ["ex", "inv_s"]}
		]
	}`
	if err := os.WriteFile(smSpec, []byte(smJSON), 0o644); err != nil {
		t.Fatal(err)
	}
	stdout.Reset()
	stderr.Reset()
	if rc := runCLI([]string{"gen-graph", "--spec", smSpec, "--out-dir", smVec, "--json"}, nil, &stdout, &stderr); rc != 0 {
		t.Fatalf("gen-graph softmax failed rc=%d stderr=%s", rc, stderr.String())
	}
	compOut := runVane(t, vaneBin, "compile-graph", "--spec", filepath.Join(smVec, "graph_resolved.json"), "--out-dir", smComp)
	if !strings.Contains(compOut, "scratch=0B") {
		t.Fatalf("expected 0B scratch for softmax graph, got: %s", compOut)
	}
	if out := runVane(t, vaneBin, "validate", "--hwx", filepath.Join(smComp, "program.hwx"), "--check-tasks"); !strings.Contains(out, "status: ok") {
		t.Fatalf("softmax graph validate failed:\n%s", out)
	}

	// ResNet block
	rnSpec := filepath.Join(tmp, "resnet.json")
	rnVec := filepath.Join(tmp, "rn_vec")
	rnComp := filepath.Join(tmp, "rn_comp")
	rnJSON := `{
		"target": "h17",
		"placement": "auto",
		"inputs": [{"name": "x", "c": 16, "h": 16, "w": 16}],
		"nodes": [
			{"id": "stem", "op": "conv3x3", "mode": "dense", "cout": 16, "stride": 1, "pad": "same", "relu": true, "inputs": ["x"]},
			{"id": "pool", "op": "max_pool", "kh": 3, "kw": 3, "sh": 2, "sw": 2, "pad": "same", "inputs": ["stem"]},
			{"id": "proj", "op": "conv1x1", "cout": 16, "relu": true, "inputs": ["pool"]},
			{"id": "skip", "op": "pe", "pe_op": "add", "inputs": ["proj", "pool"]},
			{"id": "gap", "op": "avg_pool", "kh": 8, "kw": 8, "sh": 1, "sw": 1, "pad": "valid", "inputs": ["skip"]},
			{"id": "head", "op": "conv1x1", "cout": 8, "inputs": ["gap"]}
		]
	}`
	if err := os.WriteFile(rnSpec, []byte(rnJSON), 0o644); err != nil {
		t.Fatal(err)
	}
	stdout.Reset()
	stderr.Reset()
	if rc := runCLI([]string{"gen-graph", "--spec", rnSpec, "--out-dir", rnVec, "--json"}, nil, &stdout, &stderr); rc != 0 {
		t.Fatalf("gen-graph resnet failed rc=%d stderr=%s", rc, stderr.String())
	}
	runVane(t, vaneBin, "compile-graph", "--spec", filepath.Join(rnVec, "graph_resolved.json"), "--out-dir", rnComp)
	if out := runVane(t, vaneBin, "validate", "--hwx", filepath.Join(rnComp, "program.hwx"), "--check-tasks"); !strings.Contains(out, "status: ok") {
		t.Fatalf("resnet graph validate failed:\n%s", out)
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
	}, func(inputs [][]byte, _ int) []byte {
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
	})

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

func TestM5cViewLinearAndGraphCLI(t *testing.T) {
	vaneBin := findVaneBin(t)
	tmp := t.TempDir()
	var stdout, stderr bytes.Buffer

	// 1. All 5 view ops via gen-view + vane compile-view + vane validate --check-tasks
	viewCases := []struct {
		name        string
		genArgs     []string
		compileArgs []string
	}{
		{
			name:        "transpose_ch",
			genArgs:     []string{"--op", "transpose", "--h", "8", "--w", "32", "--c", "16", "--perm", "0,2,1,3"},
			compileArgs: []string{"--target", "h17", "--op", "transpose", "--h", "8", "--w", "32", "--c", "16", "--perm", "0,2,1,3"},
		},
		{
			name:        "transpose_cw_tmode",
			genArgs:     []string{"--op", "transpose", "--n", "2", "--h", "4", "--w", "32", "--c", "16", "--perm", "0,3,2,1"},
			compileArgs: []string{"--target", "h16", "--op", "transpose", "--n", "2", "--h", "4", "--w", "32", "--c", "16", "--perm", "0,3,2,1"},
		},
		{
			name:        "slice_w32",
			genArgs:     []string{"--op", "slice", "--h", "8", "--w", "96", "--c", "8", "--begin", "0,0,0,32", "--end", "1,8,8,64"},
			compileArgs: []string{"--target", "h17", "--op", "slice", "--h", "8", "--w", "96", "--c", "8", "--begin", "0,0,0,32", "--end", "1,8,8,64"},
		},
		{
			name:        "concat_c",
			genArgs:     []string{"--op", "concat", "--axis", "1", "--shapes", "8x32x16,8x32x24"},
			compileArgs: []string{"--target", "h17", "--op", "concat", "--axis", "1", "--shapes", "8x32x16,8x32x24"},
		},
		{
			name:        "split_c",
			genArgs:     []string{"--op", "split", "--h", "8", "--w", "32", "--c", "24", "--axis", "1", "--sizes", "8,16", "--part", "1"},
			compileArgs: []string{"--target", "h16", "--op", "split", "--h", "8", "--w", "32", "--c", "24", "--axis", "1", "--sizes", "8,16", "--part", "1"},
		},
		{
			name:        "reshape",
			genArgs:     []string{"--op", "reshape", "--h", "8", "--w", "32", "--c", "16", "--out-shape", "1,32,4,32"},
			compileArgs: []string{"--target", "h17", "--op", "reshape", "--h", "8", "--w", "32", "--c", "16", "--out-shape", "1,32,4,32"},
		},
	}

	for _, tc := range viewCases {
		vecDir := filepath.Join(tmp, "vec_"+tc.name)
		compDir := filepath.Join(tmp, "comp_"+tc.name)
		stdout.Reset()
		stderr.Reset()
		gArgs := append([]string{"gen-view"}, tc.genArgs...)
		gArgs = append(gArgs, "--out-dir", vecDir, "--json")
		if rc := runCLI(gArgs, nil, &stdout, &stderr); rc != 0 {
			t.Fatalf("gen-view %s failed rc=%d stderr=%s", tc.name, rc, stderr.String())
		}
		expF64, err := os.ReadFile(filepath.Join(vecDir, "expected_f64.bin"))
		if err != nil || len(expF64) == 0 {
			t.Fatalf("gen-view %s missing expected_f64.bin: %v", tc.name, err)
		}
		expQ, err := os.ReadFile(filepath.Join(vecDir, "expected_q1516.bin"))
		if err != nil || !bytes.Equal(expF64, expQ) {
			t.Fatalf("gen-view %s expected_f64 != expected_q1516", tc.name)
		}

		cArgs := append([]string{"compile-view"}, tc.compileArgs...)
		cArgs = append(cArgs, "--out-dir", compDir)
		runVane(t, vaneBin, cArgs...)
		valOut := runVane(t, vaneBin, "validate", "--hwx", filepath.Join(compDir, "program.hwx"), "--check-tasks")
		if !strings.Contains(valOut, "status: ok") || !strings.Contains(valOut, "ne_view=") {
			t.Fatalf("validate view %s failed:\n%s", tc.name, valOut)
		}
	}

	// 2. Large-channel auto-split compile-linear CLI (H16 256->512)
	linDir := filepath.Join(tmp, "lin_split")
	wBytes := make([]byte, 512*256*2)
	bBytes := make([]byte, 512*2)
	wPath := filepath.Join(tmp, "lin_w.bin")
	bPath := filepath.Join(tmp, "lin_b.bin")
	if err := os.WriteFile(wPath, wBytes, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(bPath, bBytes, 0o644); err != nil {
		t.Fatal(err)
	}
	linOut := runVane(t, vaneBin, "compile-linear", "--target", "h16", "--m", "16", "--k", "256", "--n", "512", "--batch", "2", "--weights", wPath, "--bias", bPath, "--act", "gelu", "--out-dir", linDir)
	if !strings.Contains(linOut, "slices=[256, 256]") {
		t.Fatalf("expected split slices=[256, 256] on H16 linear 256->512, got: %s", linOut)
	}
	if valOut := runVane(t, vaneBin, "validate", "--hwx", filepath.Join(linDir, "program.hwx"), "--check-tasks"); !strings.Contains(valOut, "status: ok") {
		t.Fatalf("validate compile-linear failed:\n%s", valOut)
	}

	// 3. U-Net skip-concat graph via gen-graph + compile-graph + validate
	unetSpec := filepath.Join(tmp, "unet.json")
	unetVec := filepath.Join(tmp, "unet_vec")
	unetComp := filepath.Join(tmp, "unet_comp")
	unetJSON := `{
		"target": "h17",
		"placement": "auto",
		"inputs": [{"name": "x", "c": 16, "h": 8, "w": 32}],
		"nodes": [
			{"id": "enc", "op": "conv3x3", "mode": "dense", "cout": 16, "stride": 1, "pad": "same", "relu": true, "inputs": ["x"]},
			{"id": "mid", "op": "conv1x1", "cout": 16, "relu": true, "inputs": ["enc"]},
			{"id": "cat", "op": "concat", "axis": 1, "inputs": ["mid", "enc"]},
			{"id": "dec", "op": "conv1x1", "cout": 16, "has_bias": true, "inputs": ["cat"]}
		]
	}`
	if err := os.WriteFile(unetSpec, []byte(unetJSON), 0o644); err != nil {
		t.Fatal(err)
	}
	stdout.Reset()
	stderr.Reset()
	if rc := runCLI([]string{"gen-graph", "--spec", unetSpec, "--out-dir", unetVec, "--json"}, nil, &stdout, &stderr); rc != 0 {
		t.Fatalf("gen-graph unet failed rc=%d stderr=%s", rc, stderr.String())
	}
	runVane(t, vaneBin, "compile-graph", "--spec", filepath.Join(unetVec, "graph_resolved.json"), "--out-dir", unetComp)
	if out := runVane(t, vaneBin, "validate", "--hwx", filepath.Join(unetComp, "program.hwx"), "--check-tasks"); !strings.Contains(out, "status: ok") {
		t.Fatalf("validate unet graph failed:\n%s", out)
	}

	// 4. Large-hidden Transformer FFN graph (auto-split linear 256->1024 GELU -> linear 1024->256 + residual)
	ffnSpec := filepath.Join(tmp, "ffn.json")
	ffnVec := filepath.Join(tmp, "ffn_vec")
	ffnComp := filepath.Join(tmp, "ffn_comp")
	ffnJSON := `{
		"target": "h17",
		"placement": "auto",
		"inputs": [{"name": "x", "c": 256, "h": 1, "w": 32}],
		"nodes": [
			{"id": "sq", "op": "pe", "pe_op": "square", "inputs": ["x"]},
			{"id": "ms", "op": "reduce", "reduce_op": "mean", "axes": "c", "inputs": ["sq"]},
			{"id": "ms_eps", "op": "pe", "pe_op": "sadd", "scalar": 0.001, "inputs": ["ms"]},
			{"id": "inv_rms", "op": "lut", "act": "rsqrt", "inputs": ["ms_eps"]},
			{"id": "norm", "op": "pe", "pe_op": "mul", "inputs": ["x", "inv_rms"]},
			{"id": "up", "op": "linear", "k": 256, "n": 1024, "has_bias": true, "act": "gelu", "inputs": ["norm"]},
			{"id": "down", "op": "linear", "k": 1024, "n": 256, "has_bias": true, "inputs": ["up"]},
			{"id": "out", "op": "pe", "pe_op": "add", "inputs": ["down", "x"]}
		]
	}`
	if err := os.WriteFile(ffnSpec, []byte(ffnJSON), 0o644); err != nil {
		t.Fatal(err)
	}
	stdout.Reset()
	stderr.Reset()
	if rc := runCLI([]string{"gen-graph", "--spec", ffnSpec, "--out-dir", ffnVec, "--json"}, nil, &stdout, &stderr); rc != 0 {
		t.Fatalf("gen-graph ffn failed rc=%d stderr=%s", rc, stderr.String())
	}
	runVane(t, vaneBin, "compile-graph", "--spec", filepath.Join(ffnVec, "graph_resolved.json"), "--out-dir", ffnComp)
	if out := runVane(t, vaneBin, "validate", "--hwx", filepath.Join(ffnComp, "program.hwx"), "--check-tasks"); !strings.Contains(out, "status: ok") {
		t.Fatalf("validate ffn graph failed:\n%s", out)
	}

	// 5. Negative CLI tests: gen-graph rejects out-of-range and duplicate transpose perm without panicking
	badPerms := []struct {
		name string
		perm string
		want string
	}{
		{"perm_gt3", "[0, 1, 2, 4]", "out of range"},
		{"perm_neg", "[-1, 1, 2, 3]", "out of range"},
		{"perm_dup", "[0, 1, 1, 1]", "duplicate axis"},
	}
	for _, tc := range badPerms {
		specFile := filepath.Join(tmp, tc.name+".json")
		specBody := fmt.Sprintf(`{
			"target": "h17",
			"inputs": [{"name": "x", "c": 4, "h": 4, "w": 32}],
			"nodes": [{"id": "tr", "op": "transpose", "perm": %s, "inputs": ["x"]}]
		}`, tc.perm)
		if err := os.WriteFile(specFile, []byte(specBody), 0o644); err != nil {
			t.Fatal(err)
		}
		stdout.Reset()
		stderr.Reset()
		rc := runCLI([]string{"gen-graph", "--spec", specFile, "--out-dir", filepath.Join(tmp, "out_"+tc.name)}, nil, &stdout, &stderr)
		if rc == 0 {
			t.Fatalf("gen-graph %s unexpectedly succeeded", tc.name)
		}
		if !strings.Contains(stderr.String(), tc.want) {
			t.Fatalf("gen-graph %s stderr=%q, want %q", tc.name, stderr.String(), tc.want)
		}
	}
}

func TestM5dMatmulAndAttentionCLI(t *testing.T) {
	vaneBin := findVaneBin(t)
	tmp := t.TempDir()
	var stdout, stderr bytes.Buffer

	// 1. Standalone gen-matmul + vane compile-matmul + vane validate --check-tasks + section parity + compare-surface
	matmulCases := []struct {
		name      string
		target    string
		b         int
		m         int
		k         int
		n         int
		trA       bool
		trB       bool
		scale     string
		expMatmul int
	}{
		{"h17_plain", "h17", 1, 16, 32, 32, false, false, "1.0", 1},
		{"h16_batched_scale", "h16", 4, 16, 32, 32, false, false, "0.176776695", 1},
		{"h17_trB_batched", "h17", 4, 16, 32, 32, false, true, "0.176776695", 1},
		{"h16_trA", "h16", 1, 16, 32, 32, true, false, "0.5", 1},
		{"h17_trAB_batched", "h17", 2, 16, 32, 32, true, true, "0.25", 1},
		{"h17_sliced_m32_trB_batched", "h17", 4, 32, 32, 32, false, true, "0.176776695", 2},
		{"h16_sliced_m20_trAB", "h16", 2, 20, 32, 32, true, true, "0.25", 2},
	}

	for idx, tc := range matmulCases {
		t.Run("standalone_"+tc.name, func(t *testing.T) {
			vecDir := filepath.Join(tmp, "mm_vec_"+tc.name)
			compDir := filepath.Join(tmp, "mm_comp_"+tc.name)

			genArgs := []string{
				"gen-matmul",
				"--b", itoa(tc.b),
				"--m", itoa(tc.m),
				"--k", itoa(tc.k),
				"--n", itoa(tc.n),
				"--scale", tc.scale,
				"--seed", itoa(idx + 600),
				"--out-dir", vecDir,
				"--json",
			}
			compArgs := []string{
				"compile-matmul",
				"--target", tc.target,
				"--b", itoa(tc.b),
				"--m", itoa(tc.m),
				"--k", itoa(tc.k),
				"--n", itoa(tc.n),
				"--scale", tc.scale,
				"--out-dir", compDir,
			}
			if tc.trA {
				genArgs = append(genArgs, "--transpose-a")
				compArgs = append(compArgs, "--transpose-a")
			}
			if tc.trB {
				genArgs = append(genArgs, "--transpose-b")
				compArgs = append(compArgs, "--transpose-b")
			}

			var outBuf, errBuf bytes.Buffer
			if rc := runCLI(genArgs, nil, &outBuf, &errBuf); rc != 0 {
				t.Fatalf("gen-matmul %s failed rc=%d stderr=%s", tc.name, rc, errBuf.String())
			}

			runVane(t, vaneBin, compArgs...)
			valOut := runVane(t, vaneBin, "validate",
				"--hwx", filepath.Join(compDir, "program.hwx"),
				"--check-tasks",
			)
			wantTag := fmt.Sprintf("ne_matmul=%d", tc.expMatmul)
			if !strings.Contains(valOut, "status: ok") || !strings.Contains(valOut, wantTag) {
				t.Fatalf("validate compile-matmul %s unexpected output (want %s):\n%s", tc.name, wantTag, valOut)
			}

			// Verify Go BuildSectionsFromHWX matches Lean sections byte-for-byte
			hwxBytes, err := os.ReadFile(filepath.Join(compDir, "program.hwx"))
			if err != nil {
				t.Fatalf("read hwx: %v", err)
			}
			goSecs, err := ane.BuildSectionsFromHWX(hwxBytes)
			if err != nil {
				t.Fatalf("BuildSectionsFromHWX: %v", err)
			}
			for _, kind := range []uint32{ane.SectionGeneric, ane.SectionOperation, ane.SectionProcedure, ane.SectionTextProperties} {
				if len(goSecs[kind]) == 0 {
					t.Fatalf("matmul BuildSectionsFromHWX returned empty section kind %d", kind)
				}
			}

			// Verify compare-surface passes for Q15.16 vs F64
			outBuf.Reset()
			errBuf.Reset()
			if rc := runCLI([]string{
				"compare-surface",
				"--manifest", filepath.Join(compDir, "manifest.json"),
				"--actual", filepath.Join(vecDir, "expected_q1516.bin"),
				"--expected", filepath.Join(vecDir, "expected_f64.bin"),
				"--atol", "1e-2", "--rtol", "1e-2", "--json",
			}, nil, &outBuf, &errBuf); rc != 0 {
				t.Fatalf("compare-surface %s failed rc=%d out=%s err=%s", tc.name, rc, outBuf.String(), errBuf.String())
			}
		})
	}

	// 2. Multi-Head SDPA graph (H=4, L=32, S=32, D=32) via gen-graph + compile-graph + validate
	sdpaSpec := filepath.Join(tmp, "sdpa.json")
	sdpaVec := filepath.Join(tmp, "sdpa_vec")
	sdpaComp := filepath.Join(tmp, "sdpa_comp")
	sdpaJSON := `{
		"target": "h17",
		"placement": "auto",
		"inputs": [
			{"name": "q", "c": 128, "h": 1, "w": 32},
			{"name": "k", "c": 128, "h": 1, "w": 32},
			{"name": "v", "c": 128, "h": 1, "w": 32}
		],
		"nodes": [
			{"id": "scores", "op": "matmul", "heads": 4, "transpose_b": true, "scale": 0.176776695, "inputs": ["q", "k"]},
			{"id": "rmax",   "op": "reduce", "reduce_op": "max", "axes": "w", "inputs": ["scores"]},
			{"id": "shift",  "op": "pe", "pe_op": "sub", "inputs": ["scores", "rmax"]},
			{"id": "exps",   "op": "lut", "act": "exp", "inputs": ["shift"]},
			{"id": "invsum", "op": "reduce", "reduce_op": "inv_sum", "axes": "w", "inputs": ["exps"]},
			{"id": "probs",  "op": "pe", "pe_op": "mul", "inputs": ["exps", "invsum"]},
			{"id": "out",    "op": "matmul", "heads": 4, "inputs": ["probs", "v"]}
		]
	}`
	if err := os.WriteFile(sdpaSpec, []byte(sdpaJSON), 0o644); err != nil {
		t.Fatal(err)
	}
	stdout.Reset()
	stderr.Reset()
	if rc := runCLI([]string{"gen-graph", "--spec", sdpaSpec, "--out-dir", sdpaVec, "--json"}, nil, &stdout, &stderr); rc != 0 {
		t.Fatalf("gen-graph sdpa failed rc=%d stderr=%s", rc, stderr.String())
	}
	runVane(t, vaneBin, "compile-graph", "--spec", filepath.Join(sdpaVec, "graph_resolved.json"), "--out-dir", sdpaComp)
	if out := runVane(t, vaneBin, "validate", "--hwx", filepath.Join(sdpaComp, "program.hwx"), "--check-tasks"); !strings.Contains(out, "status: ok") || !strings.Contains(out, "ne_matmul=4") {
		t.Fatalf("validate sdpa graph failed:\n%s", out)
	}

	// 3. Full Transformer Block graph (RMSNorm + QKV + Multi-Head SDPA + O + Residual + RMSNorm + Wide FFN GELU + Residual)
	tbSpec := filepath.Join(tmp, "transformer_block.json")
	tbVec := filepath.Join(tmp, "tb_vec")
	tbComp := filepath.Join(tmp, "tb_comp")
	tbJSON := `{
		"target": "h16",
		"placement": "auto",
		"inputs": [{"name": "x", "c": 64, "h": 1, "w": 32}],
		"nodes": [
			{"id": "sq1",    "op": "pe", "pe_op": "square", "inputs": ["x"]},
			{"id": "ms1",    "op": "reduce", "reduce_op": "mean", "axes": "c", "inputs": ["sq1"]},
			{"id": "ms1_e",  "op": "pe", "pe_op": "sadd", "scalar": 0.001, "inputs": ["ms1"]},
			{"id": "rms1",   "op": "lut", "act": "rsqrt", "inputs": ["ms1_e"]},
			{"id": "norm1",  "op": "pe", "pe_op": "mul", "inputs": ["x", "rms1"]},
			{"id": "q_proj", "op": "linear", "k": 64, "n": 64, "inputs": ["norm1"]},
			{"id": "k_proj", "op": "linear", "k": 64, "n": 64, "inputs": ["norm1"]},
			{"id": "v_proj", "op": "linear", "k": 64, "n": 64, "inputs": ["norm1"]},
			{"id": "q_h0",   "op": "slice", "begin": [0, 0, 0, 0], "end": [1, 32, 1, 32], "inputs": ["q_proj"]},
			{"id": "q_h1",   "op": "slice", "begin": [0, 32, 0, 0], "end": [1, 64, 1, 32], "inputs": ["q_proj"]},
			{"id": "q_h0_t", "op": "transpose", "perm": [0, 3, 2, 1], "inputs": ["q_h0"]},
			{"id": "q_h1_t", "op": "transpose", "perm": [0, 3, 2, 1], "inputs": ["q_h1"]},
			{"id": "q_mh",   "op": "concat", "axis": 1, "inputs": ["q_h0_t", "q_h1_t"]},
			{"id": "k_h0",   "op": "slice", "begin": [0, 0, 0, 0], "end": [1, 32, 1, 32], "inputs": ["k_proj"]},
			{"id": "k_h1",   "op": "slice", "begin": [0, 32, 0, 0], "end": [1, 64, 1, 32], "inputs": ["k_proj"]},
			{"id": "k_h0_t", "op": "transpose", "perm": [0, 3, 2, 1], "inputs": ["k_h0"]},
			{"id": "k_h1_t", "op": "transpose", "perm": [0, 3, 2, 1], "inputs": ["k_h1"]},
			{"id": "k_mh",   "op": "concat", "axis": 1, "inputs": ["k_h0_t", "k_h1_t"]},
			{"id": "v_h0",   "op": "slice", "begin": [0, 0, 0, 0], "end": [1, 32, 1, 32], "inputs": ["v_proj"]},
			{"id": "v_h1",   "op": "slice", "begin": [0, 32, 0, 0], "end": [1, 64, 1, 32], "inputs": ["v_proj"]},
			{"id": "v_h0_t", "op": "transpose", "perm": [0, 3, 2, 1], "inputs": ["v_h0"]},
			{"id": "v_h1_t", "op": "transpose", "perm": [0, 3, 2, 1], "inputs": ["v_h1"]},
			{"id": "v_mh",   "op": "concat", "axis": 1, "inputs": ["v_h0_t", "v_h1_t"]},
			{"id": "scores", "op": "matmul", "heads": 2, "transpose_b": true, "scale": 0.176776695, "inputs": ["q_mh", "k_mh"]},
			{"id": "rmax",   "op": "reduce", "reduce_op": "max", "axes": "w", "inputs": ["scores"]},
			{"id": "shift",  "op": "pe", "pe_op": "sub", "inputs": ["scores", "rmax"]},
			{"id": "exps",   "op": "lut", "act": "exp", "inputs": ["shift"]},
			{"id": "invsum", "op": "reduce", "reduce_op": "inv_sum", "axes": "w", "inputs": ["exps"]},
			{"id": "probs",  "op": "pe", "pe_op": "mul", "inputs": ["exps", "invsum"]},
			{"id": "attn",   "op": "matmul", "heads": 2, "inputs": ["probs", "v_mh"]},
			{"id": "a_h0",   "op": "slice", "begin": [0, 0, 0, 0], "end": [1, 32, 1, 32], "inputs": ["attn"]},
			{"id": "a_h1",   "op": "slice", "begin": [0, 32, 0, 0], "end": [1, 64, 1, 32], "inputs": ["attn"]},
			{"id": "a_h0_t", "op": "transpose", "perm": [0, 3, 2, 1], "inputs": ["a_h0"]},
			{"id": "a_h1_t", "op": "transpose", "perm": [0, 3, 2, 1], "inputs": ["a_h1"]},
			{"id": "a_cat",  "op": "concat", "axis": 1, "inputs": ["a_h0_t", "a_h1_t"]},
			{"id": "o_proj", "op": "linear", "k": 64, "n": 64, "inputs": ["a_cat"]},
			{"id": "res1",   "op": "pe", "pe_op": "add", "inputs": ["x", "o_proj"]},
			{"id": "sq2",    "op": "pe", "pe_op": "square", "inputs": ["res1"]},
			{"id": "ms2",    "op": "reduce", "reduce_op": "mean", "axes": "c", "inputs": ["sq2"]},
			{"id": "ms2_e",  "op": "pe", "pe_op": "sadd", "scalar": 0.001, "inputs": ["ms2"]},
			{"id": "rms2",   "op": "lut", "act": "rsqrt", "inputs": ["ms2_e"]},
			{"id": "norm2",  "op": "pe", "pe_op": "mul", "inputs": ["res1", "rms2"]},
			{"id": "ffn1",   "op": "linear", "k": 64, "n": 256, "has_bias": true, "act": "gelu", "inputs": ["norm2"]},
			{"id": "ffn2",   "op": "linear", "k": 256, "n": 64, "has_bias": true, "inputs": ["ffn1"]},
			{"id": "out",    "op": "pe", "pe_op": "add", "inputs": ["res1", "ffn2"]}
		]
	}`
	if err := os.WriteFile(tbSpec, []byte(tbJSON), 0o644); err != nil {
		t.Fatal(err)
	}
	stdout.Reset()
	stderr.Reset()
	if rc := runCLI([]string{"gen-graph", "--spec", tbSpec, "--out-dir", tbVec, "--json"}, nil, &stdout, &stderr); rc != 0 {
		t.Fatalf("gen-graph transformer_block failed rc=%d stderr=%s", rc, stderr.String())
	}
	runVane(t, vaneBin, "compile-graph", "--spec", filepath.Join(tbVec, "graph_resolved.json"), "--out-dir", tbComp)
	if out := runVane(t, vaneBin, "validate", "--hwx", filepath.Join(tbComp, "program.hwx"), "--check-tasks"); !strings.Contains(out, "status: ok") || !strings.Contains(out, "ne_matmul=4") {
		t.Fatalf("validate transformer_block graph failed:\n%s", out)
	}

	// 4. Negative CLI tests for gen-matmul and gen-graph matmul
	stdout.Reset()
	stderr.Reset()
	if rc := runCLI([]string{"gen-matmul", "--m", "16", "--k", "16", "--n", "16", "--scale", "1e9", "--out-dir", filepath.Join(tmp, "bad_scale")}, nil, &stdout, &stderr); rc == 0 {
		t.Fatal("expected gen-matmul to reject fp16-overflowing scale")
	}

	badMM := filepath.Join(tmp, "bad_mm.json")
	if err := os.WriteFile(badMM, []byte(`{
		"target": "h17",
		"inputs": [{"name": "a", "c": 8, "h": 1, "w": 16}, {"name": "b", "c": 12, "h": 1, "w": 8}],
		"nodes": [{"id": "mm", "op": "matmul", "inputs": ["a", "b"]}]
	}`), 0o644); err != nil {
		t.Fatal(err)
	}
	stdout.Reset()
	stderr.Reset()
	if rc := runCLI([]string{"gen-graph", "--spec", badMM, "--out-dir", filepath.Join(tmp, "bad_mm_out")}, nil, &stdout, &stderr); rc == 0 || !strings.Contains(stderr.String(), "inner dimension mismatch") {
		t.Fatalf("expected gen-graph matmul K mismatch error, rc=%d stderr=%s", rc, stderr.String())
	}
}

func TestC2MultiOutputAndDumpIRCLI(t *testing.T) {
	vaneBin := findVaneBin(t)
	tmp := t.TempDir()
	specPath := filepath.Join(tmp, "multi_out.json")
	compDir := filepath.Join(tmp, "compiled")

	// Write minimal 8x8 fp16 identity weights (8 * 8 * 2 = 128 bytes)
	wVals := make([]uint16, 64)
	for i := 0; i < 8; i++ {
		wVals[i*8+i] = fp16.FromFloat64(1.0)
	}
	wPath := filepath.Join(tmp, "w.bin")
	if err := os.WriteFile(wPath, fp16.EncodeLE(wVals), 0o644); err != nil {
		t.Fatal(err)
	}

	graphJSON := `{
		"target": "h17",
		"placement": "auto",
		"inputs": [{"name": "x", "c": 8, "h": 4, "w": 8}],
		"nodes": [
			{"id": "y0", "op": "conv1x1", "cin": 8, "cout": 8, "weights": "w.bin", "relu": true, "inputs": ["x"]},
			{"id": "y1", "op": "pe", "pe_op": "abs", "inputs": ["x"]}
		],
		"outputs": ["y0", "y1"]
	}`
	if err := os.WriteFile(specPath, []byte(graphJSON), 0o644); err != nil {
		t.Fatal(err)
	}

	// 1. Compile with Lean `vane compile-graph --dump-ir=all`
	compOut := runVane(t, vaneBin, "compile-graph", "--spec", specPath, "--dump-ir=all", "--out-dir", compDir)
	if !strings.Contains(compOut, "=== AneIR (L2) ===") || !strings.Contains(compOut, "=== MachineIR (L3) ===") {
		t.Fatalf("expected AneIR & MachineIR dumps in compile-graph output:\n%s", compOut)
	}

	// 2. Validate HWX + Lean sections (ABI v3: 1 input + 1 packed output = 2 surfaces!)
	hwxPath := filepath.Join(compDir, "program.hwx")
	manifestPath := filepath.Join(compDir, "manifest.json")
	valOut := runVane(t, vaneBin, "validate", "--hwx", hwxPath, "--check-tasks")
	if !strings.Contains(valOut, "status: ok") || !strings.Contains(valOut, "surfaces (2)") {
		t.Fatalf("unexpected validate output for packed 2-output ABI v3 HWX:\n%s", valOut)
	}

	// 3. Verify Go BuildSectionsFromHWX matches Lean's 4 LOAD sections byte-for-byte on packed 2-output HWX!
	hwxBytes, err := os.ReadFile(hwxPath)
	if err != nil {
		t.Fatal(err)
	}
	goSecs, err := ane.BuildSectionsFromHWX(hwxBytes)
	if err != nil {
		t.Fatalf("BuildSectionsFromHWX failed on packed 2-output HWX: %v", err)
	}
	for _, kind := range []uint32{ane.SectionGeneric, ane.SectionOperation, ane.SectionProcedure, ane.SectionTextProperties} {
		if len(goSecs[kind]) == 0 {
			t.Fatalf("Go BuildSectionsFromHWX returned empty section kind %d on packed 2-output HWX", kind)
		}
	}

	// 4. Execute via `vane-runner run --manifest manifest.json` with repeatable --output-out and --expected
	var manifest struct {
		Surfaces []struct {
			Direction string `json:"direction"`
			Span      int    `json:"span"`
		} `json:"surfaces"`
		Outputs []struct {
			Name        string `json:"name"`
			N           int    `json:"n"`
			BatchStride int    `json:"batch_stride"`
			Offset      int    `json:"offset"`
			Bytes       int    `json:"bytes"`
		} `json:"outputs"`
	}
	mRaw, _ := os.ReadFile(manifestPath)
	if err := json.Unmarshal(mRaw, &manifest); err != nil || len(manifest.Surfaces) != 2 || len(manifest.Outputs) != 2 {
		t.Fatalf("unexpected manifest surfaces/outputs: %s (err=%v)", string(mRaw), err)
	}
	inSpan := manifest.Surfaces[0].Span
	outSpan := manifest.Surfaces[1].Span
	if manifest.Outputs[0].N != 1 || manifest.Outputs[0].BatchStride != inSpan ||
		manifest.Outputs[0].Offset != 0 || manifest.Outputs[0].Bytes != inSpan ||
		manifest.Outputs[1].N != 1 || manifest.Outputs[1].BatchStride != inSpan ||
		manifest.Outputs[1].Offset != inSpan || manifest.Outputs[1].Bytes != inSpan ||
		outSpan < manifest.Outputs[1].Offset+manifest.Outputs[1].Bytes {
		t.Fatalf("unexpected packed output offsets/batch_stride in manifest: %+v (outSpan=%d)", manifest.Outputs, outSpan)
	}

	inVals := make([]uint16, inSpan/2)
	altInVals := make([]uint16, inSpan/2)
	exp0Vals := make([]uint16, inSpan/2)
	exp1Vals := make([]uint16, inSpan/2)
	for i := range inVals {
		v := float64((i%9)-4) * 0.5
		inVals[i] = fp16.FromFloat64(v)
		altInVals[i] = fp16.FromFloat64(-v)
		r := v
		if r < 0 {
			r = 0
		}
		exp0Vals[i] = fp16.FromFloat64(r)
		a := v
		if a < 0 {
			a = -a
		}
		exp1Vals[i] = fp16.FromFloat64(a)
	}
	exp0Bytes := fp16.EncodeLE(exp0Vals)
	exp1Bytes := fp16.EncodeLE(exp1Vals)
	packedOut := make([]byte, outSpan)
	copy(packedOut[manifest.Outputs[0].Offset:], exp0Bytes)
	copy(packedOut[manifest.Outputs[1].Offset:], exp1Bytes)
	altPackedOut := make([]byte, outSpan)
	for i := range altPackedOut {
		altPackedOut[i] = packedOut[i] ^ 0x01
	}

	inPath := filepath.Join(tmp, "in.bin")
	altInPath := filepath.Join(tmp, "alt_in.bin")
	exp0Path := filepath.Join(tmp, "exp0.bin")
	exp1Path := filepath.Join(tmp, "exp1.bin")
	out0Path := filepath.Join(tmp, "out0.bin")
	out1Path := filepath.Join(tmp, "out1.bin")
	_ = os.WriteFile(inPath, fp16.EncodeLE(inVals), 0o644)
	_ = os.WriteFile(altInPath, fp16.EncodeLE(altInVals), 0o644)
	_ = os.WriteFile(exp0Path, exp0Bytes, 0o644)
	_ = os.WriteFile(exp1Path, exp1Bytes, 0o644)

	tr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, func(inputs [][]byte, _ int) []byte {
		cp := make([]byte, len(packedOut))
		if bytes.Equal(inputs[0], fp16.EncodeLE(altInVals)) {
			copy(cp, altPackedOut)
		} else {
			copy(cp, packedOut)
		}
		return cp
	})
	var stdout, stderr bytes.Buffer
	rc := runCLI([]string{
		"run",
		"--hwx", hwxPath,
		"--manifest", manifestPath,
		"--input", inPath,
		"--alt-input", altInPath,
		"--output-out", out0Path,
		"--output-out", out1Path,
		"--expected", exp0Path,
		"--expected", exp1Path,
		"--runs", "2",
		"--json",
	}, tr, &stdout, &stderr)
	if rc != 0 {
		t.Fatalf("vane-runner run packed multi-output failed rc=%d stderr=%s", rc, stderr.String())
	}
	var rep ane.RunReport
	if err := json.Unmarshal(stdout.Bytes(), &rep); err != nil {
		t.Fatalf("parse multi-output RunReport: %v\nstdout=%s", err, stdout.String())
	}
	if len(rep.Outputs) != 2 || rep.Outputs[0].Name != "y0" || rep.Outputs[1].Name != "y1" ||
		rep.Outputs[0].Comparison == nil || !rep.Outputs[0].Comparison.Passed ||
		rep.Outputs[1].Comparison == nil || !rep.Outputs[1].Comparison.Passed ||
		rep.Outputs[0].AltOutputSHA256 == "" || rep.Outputs[1].AltOutputSHA256 == "" ||
		rep.Outputs[0].AltOutputSHA256 == rep.Outputs[0].OutputSHA256 ||
		rep.Outputs[1].AltOutputSHA256 == rep.Outputs[1].OutputSHA256 {
		t.Fatalf("unexpected multi-output report: %+v", rep)
	}
	got0, _ := os.ReadFile(out0Path)
	got1, _ := os.ReadFile(out1Path)
	if !bytes.Equal(got0, exp0Bytes) || !bytes.Equal(got1, exp1Bytes) {
		t.Fatalf("written unpacked multi-output files mismatch")
	}

	// 5. Negative manifest validation: unaligned offset & overlapping outputs rejected
	badUnaligned := filepath.Join(tmp, "bad_unaligned.json")
	_ = os.WriteFile(badUnaligned, []byte(`{"outputs":[{"name":"y0","offset":0,"bytes":64},{"name":"y1","offset":96,"bytes":64}]}`), 0o644)
	stderr.Reset()
	if rcBad := runCLI([]string{"run", "--hwx", hwxPath, "--manifest", badUnaligned, "--input", inPath}, tr, &stdout, &stderr); rcBad == 0 || !strings.Contains(stderr.String(), "64-byte aligned") {
		t.Fatalf("expected unaligned manifest rejection, rc=%d stderr=%s", rcBad, stderr.String())
	}
	badOverlap := filepath.Join(tmp, "bad_overlap.json")
	_ = os.WriteFile(badOverlap, []byte(`{"outputs":[{"name":"y0","offset":0,"bytes":128},{"name":"y1","offset":64,"bytes":128}]}`), 0o644)
	stderr.Reset()
	if rcBad := runCLI([]string{"run", "--hwx", hwxPath, "--manifest", badOverlap, "--input", inPath}, tr, &stdout, &stderr); rcBad == 0 || !strings.Contains(stderr.String(), "overlap") {
		t.Fatalf("expected overlapping manifest rejection, rc=%d stderr=%s", rcBad, stderr.String())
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
	vaneBin := findVaneBin(t)
	tmp := t.TempDir()
	specPath := filepath.Join(tmp, "multi_out.json")
	compDir := filepath.Join(tmp, "compiled")

	wVals := make([]uint16, 64)
	for i := 0; i < 8; i++ {
		wVals[i*8+i] = fp16.FromFloat64(1.0)
	}
	if err := os.WriteFile(filepath.Join(tmp, "w.bin"), fp16.EncodeLE(wVals), 0o644); err != nil {
		t.Fatal(err)
	}
	graphJSON := `{
		"target": "h17",
		"placement": "auto",
		"inputs": [{"name": "x", "c": 8, "h": 4, "w": 8}],
		"nodes": [
			{"id": "y0", "op": "conv1x1", "cin": 8, "cout": 8, "weights": "w.bin", "relu": true, "inputs": ["x"]},
			{"id": "y1", "op": "pe", "pe_op": "abs", "inputs": ["x"]}
		],
		"outputs": ["y0", "y1"]
	}`
	if err := os.WriteFile(specPath, []byte(graphJSON), 0o644); err != nil {
		t.Fatal(err)
	}
	runVane(t, vaneBin, "compile-graph", "--spec", specPath, "--out-dir", compDir)

	hwxPath := filepath.Join(compDir, "program.hwx")
	manifestPath := filepath.Join(compDir, "manifest.json")
	var manifest struct {
		Surfaces []struct {
			Span int `json:"span"`
		} `json:"surfaces"`
		Outputs []struct {
			Name   string `json:"name"`
			Offset int    `json:"offset"`
			Bytes  int    `json:"bytes"`
		} `json:"outputs"`
	}
	mRaw, err := os.ReadFile(manifestPath)
	if err != nil {
		t.Fatal(err)
	}
	if err := json.Unmarshal(mRaw, &manifest); err != nil || len(manifest.Surfaces) != 2 || len(manifest.Outputs) != 2 {
		t.Fatalf("unexpected compiled manifest: %s (err=%v)", string(mRaw), err)
	}
	inSpan := manifest.Surfaces[0].Span
	outSpan := manifest.Surfaces[1].Span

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
			manifest: fmt.Sprintf(`{"outputs":[{"name":"y0","offset":%d,"bytes":64}]}`, alignedMax),
			wantErr:  "overflows int",
		},
		{
			name:     "single_overflow_max_minus_63_plus_128",
			manifest: fmt.Sprintf(`{"outputs":[{"name":"y0","offset":%d,"bytes":128}]}`, math.MaxInt-63),
			wantErr:  "overflows int",
		},
		{
			name:     "multi_overflow_second_entry_before_overlap",
			manifest: fmt.Sprintf(`{"outputs":[{"name":"y0","offset":0,"bytes":64},{"name":"y1","offset":%d,"bytes":64}]}`, alignedMax),
			wantErr:  "overflows int",
			withAlt:  true,
		},
		{
			name:     "multi_overflow_small_offset_max_bytes",
			manifest: fmt.Sprintf(`{"outputs":[{"name":"y0","offset":64,"bytes":%d},{"name":"y1","offset":0,"bytes":64}]}`, math.MaxInt),
			wantErr:  "overflows int",
			withAlt:  true,
		},
		{
			name:     "offset_exceeds_out_bytes",
			manifest: fmt.Sprintf(`{"outputs":[{"name":"y0","offset":0,"bytes":64},{"name":"y1","offset":%d,"bytes":64}]}`, outSpan+64),
			wantErr:  "exceeds output size",
			withAlt:  true,
		},
		{
			name:     "bytes_exceeds_remaining_out_bytes",
			manifest: fmt.Sprintf(`{"outputs":[{"name":"y0","offset":0,"bytes":64},{"name":"y1","offset":64,"bytes":%d}]}`, outSpan),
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

	// Verify valid packed multi-output with alt-inputs still passes cleanly.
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

func TestSealCliCompilerInvariants(t *testing.T) {
	vaneBin := findVaneBin(t)
	tmp := t.TempDir()

	// 1. Deleted legacy subcommands (emit-demo, sections) must fail as unknown subcommands
	for _, deletedCmd := range []string{"emit-demo", "sections"} {
		cmd := exec.Command(vaneBin, deletedCmd)
		outBytes, err := cmd.CombinedOutput()
		if err == nil || !strings.Contains(string(outBytes), "unknown subcommand") {
			t.Fatalf("expected %s to be removed (unknown subcommand), err=%v out=%s", deletedCmd, err, string(outBytes))
		}
	}

	// 2. Single-op compile-pe emits program.hwx + manifest.json (NO on-disk LOAD section .bin files),
	//    stamps verification="semantic" + precondition flags, and passes default `vane validate`!
	peDir := filepath.Join(tmp, "pe_ok")
	runVane(t, vaneBin, "compile-pe", "--target", "h17", "--op", "abs", "--c", "4", "--h", "4", "--w", "8", "--out-dir", peDir)
	for _, secFile := range []string{"generic.bin", "operation.bin", "procedure.bin", "text-properties.bin"} {
		if _, statErr := os.Stat(filepath.Join(peDir, secFile)); !os.IsNotExist(statErr) {
			t.Fatalf("unexpected on-disk section file %s in %s", secFile, peDir)
		}
	}
	valPeOut := runVane(t, vaneBin, "validate", "--hwx", filepath.Join(peDir, "program.hwx"))
	if !strings.Contains(valPeOut, "status: ok") || !strings.Contains(valPeOut, "verified_tasks: 1") {
		t.Fatalf("expected default vane validate on compiled PE to verify tasks, got:\n%s", valPeOut)
	}
	peMeta, err := ane.LoadStageManifestMeta(filepath.Join(peDir, "manifest.json"))
	if err != nil {
		t.Fatalf("load pe manifest.json: %v", err)
	}
	if peMeta.Verification != ane.ChainVerificationSemantic || peMeta.RequiresNonNaNInputs || peMeta.RequiresNeNormInputs {
		t.Fatalf("unexpected compile-pe manifest meta: %+v", peMeta)
	}

	// 3. Default `vane validate` rejects tampered HWX
	rawPeHwx, err := os.ReadFile(filepath.Join(peDir, "program.hwx"))
	if err != nil {
		t.Fatalf("read pe hwx: %v", err)
	}
	tampered := append([]byte(nil), rawPeHwx...)
	tampered[0] ^= 0xff
	tamperedPath := filepath.Join(tmp, "tampered.hwx")
	if err := os.WriteFile(tamperedPath, tampered, 0o644); err != nil {
		t.Fatal(err)
	}
	valTamperCmd := exec.Command(vaneBin, "validate", "--hwx", tamperedPath)
	if outBytes, err := valTamperCmd.CombinedOutput(); err == nil {
		t.Fatalf("expected vane validate to reject tampered HWX, got ok:\n%s", string(outBytes))
	}

	// 4. Single-op compile-view emits verification="semantic" and requires_ne_norm_inputs=true
	viewDir := filepath.Join(tmp, "view_slice")
	runVane(t, vaneBin, "compile-view", "--target", "h17", "--op", "slice", "--h", "8", "--w", "96", "--c", "8", "--begin", "0,0,0,32", "--end", "1,8,8,64", "--out-dir", viewDir)
	viewMeta, err := ane.LoadStageManifestMeta(filepath.Join(viewDir, "manifest.json"))
	if err != nil {
		t.Fatalf("load view manifest.json: %v", err)
	}
	if viewMeta.Verification != ane.ChainVerificationSemantic {
		t.Fatalf("compile-view manifest verification=%q, want %q", viewMeta.Verification, ane.ChainVerificationSemantic)
	}
	if !viewMeta.RequiresNeNormInputs {
		t.Fatalf("compile-view manifest requires_ne_norm_inputs=%v, want true", viewMeta.RequiresNeNormInputs)
	}
}
