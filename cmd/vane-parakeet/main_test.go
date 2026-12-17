package main

import (
	"bytes"
	"strings"
	"testing"

	"github.com/aurora-silicon/vane/internal/ane"
)

func TestRunCLIArgValidationAndHelp(t *testing.T) {
	emptyTr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{}, nil)

	var out, errBuf bytes.Buffer
	if code := runCLI([]string{"-h"}, emptyTr, &out, &errBuf); code != 0 {
		t.Fatalf("runCLI -h exit=%d, want 0 (stderr=%s)", code, errBuf.String())
	}

	errBuf.Reset()
	if code := runCLI([]string{}, emptyTr, &out, &errBuf); code != 1 || !strings.Contains(errBuf.String(), "-model is required") {
		t.Fatalf("missing -model: exit=%d stderr=%q", code, errBuf.String())
	}

	errBuf.Reset()
	if code := runCLI([]string{"-model", "/nonexistent"}, emptyTr, &out, &errBuf); code != 1 || !strings.Contains(errBuf.String(), "-wav is required") {
		t.Fatalf("missing -wav: exit=%d stderr=%q", code, errBuf.String())
	}

	errBuf.Reset()
	if code := runCLI([]string{"-model", "/nonexistent", "-wav", "/nonexistent.wav", "-max-symbols", "-1"}, emptyTr, &out, &errBuf); code != 1 {
		t.Fatalf("negative -max-symbols: exit=%d, want 1", code)
	}

	errBuf.Reset()
	if code := runCLI([]string{"-model", "/nonexistent", "-wav", "/nonexistent.wav", "extra"}, emptyTr, &out, &errBuf); code != 1 {
		t.Fatalf("extra positional arg: exit=%d, want 1", code)
	}
}
