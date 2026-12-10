package main

import (
	"bytes"
	"encoding/json"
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

func TestProbeCLIAndABIPrint(t *testing.T) {
	tr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{
		"/dev/accel/accel0": {GetCapsErr: syscall.ENOTTY},
		"/dev/accel/accel1": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH16},
		"/dev/accel/accel2": {ABIVersion: ane.ABIV3, ChipFamily: ane.ChipH17},
	}, nil)

	var stdout, stderr bytes.Buffer
	rc := runCLI([]string{"probe", "--abi", "3", "--json"}, tr, &stdout, &stderr)
	if rc != 0 {
		t.Fatalf("probe --abi 3 --json rc=%d stderr=%q", rc, stderr.String())
	}
	var devs []ane.DeviceCaps
	if err := json.Unmarshal(stdout.Bytes(), &devs); err != nil {
		t.Fatalf("unmarshal probe json: %v", err)
	}
	if len(devs) != 2 || devs[0].ChipFamily != ane.ChipH16 || devs[1].ChipFamily != ane.ChipH17 {
		t.Fatalf("unexpected probe result: %+v", devs)
	}

	// Empty device list returns ExitSkip (4).
	emptyTr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{}, nil)
	stdout.Reset()
	stderr.Reset()
	rc = runCLI([]string{"probe"}, emptyTr, &stdout, &stderr)
	if rc != ane.ExitSkip {
		t.Fatalf("probe on empty transport rc=%d, want %d", rc, ane.ExitSkip)
	}
}

func TestCompareSurfaceCLI(t *testing.T) {
	dir := t.TempDir()
	ten, err := ref.NewTensor(1, 2, 2, 4)
	if err != nil {
		t.Fatal(err)
	}
	for i := range ten.Data {
		ten.Data[i] = fp16.FromFloat64(float64(i) * 0.5)
	}
	rs := ref.AlignUp(ten.W*2, 64)
	ps := ten.H * rs
	bs := ten.C * ps
	surfBytes, err := ref.PackSurface(ten, bs, ps, rs, bs)
	if err != nil {
		t.Fatal(err)
	}

	manPath := filepath.Join(dir, "manifest.json")
	actPath := filepath.Join(dir, "actual.bin")
	expPath := filepath.Join(dir, "expected.bin")
	badPath := filepath.Join(dir, "bad.bin")

	manJSON := `{"surfaces":[{"short_name":"y","direction":"output","shape":[1,2,2,4],"strides":[256,128,64],"span":256}]}`
	if err := os.WriteFile(manPath, []byte(manJSON), 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(actPath, surfBytes, 0o644); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(expPath, surfBytes, 0o644); err != nil {
		t.Fatal(err)
	}
	badBytes := append([]byte(nil), surfBytes...)
	badBytes[0] ^= 0x01
	if err := os.WriteFile(badPath, badBytes, 0o644); err != nil {
		t.Fatal(err)
	}

	tr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{}, nil)
	var stdout, stderr bytes.Buffer
	rc := runCLI([]string{"compare-surface", "--manifest", manPath, "--actual", actPath, "--expected", expPath, "--max-ulp", "0", "--json"}, tr, &stdout, &stderr)
	if rc != 0 {
		t.Fatalf("compare-surface exact rc=%d stderr=%q", rc, stderr.String())
	}
	if !strings.Contains(stdout.String(), `"passed": true`) || !strings.Contains(stdout.String(), `"max_ulp_err": 0`) {
		t.Fatalf("unexpected compare-surface output: %s", stdout.String())
	}

	stdout.Reset()
	stderr.Reset()
	rc = runCLI([]string{"compare-surface", "--manifest", manPath, "--actual", badPath, "--expected", expPath, "--max-ulp", "0"}, tr, &stdout, &stderr)
	if rc != 1 {
		t.Fatalf("compare-surface mismatch rc=%d, want 1", rc)
	}
}

func TestLegacySubcommandsRemoved(t *testing.T) {
	tr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{}, nil)
	for _, cmd := range []string{"run", "run-tiled", "run-anec", "run-v2", "gen-conv1x1", "gen-graph", "compare-conv"} {
		var stdout, stderr bytes.Buffer
		rc := runCLI([]string{cmd}, tr, &stdout, &stderr)
		if rc != 1 || !strings.Contains(stderr.String(), "unknown subcommand") {
			t.Fatalf("removed subcommand %q: rc=%d stderr=%q, want unknown subcommand error", cmd, rc, stderr.String())
		}
	}
}
