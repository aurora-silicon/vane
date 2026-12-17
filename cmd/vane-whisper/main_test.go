package main

import (
	"bytes"
	"path/filepath"
	"strings"
	"testing"

	"github.com/aurora-silicon/vane/internal/ane"
)

func TestRunCLIArgValidationAndFloat32Helpers(t *testing.T) {
	emptyTr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{}, nil)

	var out, errBuf bytes.Buffer
	if code := runCLI([]string{"-h"}, emptyTr, &out, &errBuf); code != 0 {
		t.Fatalf("runCLI -h exit=%d, want 0 (stderr=%s)", code, errBuf.String())
	}

	errBuf.Reset()
	if code := runCLI([]string{}, emptyTr, &out, &errBuf); code != 1 || !strings.Contains(errBuf.String(), "--model-dir is required") {
		t.Fatalf("missing --model-dir: exit=%d stderr=%q", code, errBuf.String())
	}

	errBuf.Reset()
	if code := runCLI([]string{"--model-dir", "/nonexistent"}, emptyTr, &out, &errBuf); code != 1 || !strings.Contains(errBuf.String(), "one of --wav or --mel-f32") {
		t.Fatalf("missing input: exit=%d stderr=%q", code, errBuf.String())
	}

	errBuf.Reset()
	if code := runCLI([]string{"--model-dir", "/nonexistent", "--wav", "a.wav", "--mel-f32", "b.f32"}, emptyTr, &out, &errBuf); code != 1 {
		t.Fatalf("mutually exclusive flags: exit=%d, want 1", code)
	}

	errBuf.Reset()
	if code := runCLI([]string{"--model-dir", "/nonexistent", "--wav", "a.wav", "--max-tokens", "-1"}, emptyTr, &out, &errBuf); code != 1 {
		t.Fatalf("negative --max-tokens: exit=%d, want 1", code)
	}

	toks, err := parsePromptTokens("50258, 50259, 50360")
	if err != nil || len(toks) != 3 || toks[0] != 50258 || toks[2] != 50360 {
		t.Fatalf("parsePromptTokens = (%v, %v)", toks, err)
	}
	if _, err := parsePromptTokens("-1"); err == nil {
		t.Fatal("expected error for negative prompt token")
	}

	p := filepath.Join(t.TempDir(), "vals.f32")
	want := []float32{-1.25, 0, 3.5}
	if err := writeFloat32LE(p, want); err != nil {
		t.Fatalf("writeFloat32LE: %v", err)
	}
	got, err := readFloat32LE(p)
	if err != nil || len(got) != len(want) || got[0] != want[0] || got[2] != want[2] {
		t.Fatalf("readFloat32LE = (%v, %v), want %v", got, err, want)
	}
}
