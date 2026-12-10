package main

import (
	"bytes"
	"strings"
	"testing"

	"github.com/aurora-silicon/vane/internal/ane"
)

func TestCmdRejectPositionalArgs(t *testing.T) {
	emptyTr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{}, nil)

	cases := []struct {
		name string
		args []string
	}{
		{"probe_positional", []string{"probe", "extra"}},
		{"run_chain_trailing_arg", []string{"run-chain", "--chain", "chain.json", "extra.bin"}},
		{"run_chain_only_positional", []string{"run-chain", "chain.json"}},
		{"compare_surface_positional", []string{"compare-surface", "--manifest", "m.json", "--actual", "a.bin", "--expected", "e.bin", "extra"}},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			var stdout, stderr bytes.Buffer
			rc := runCLI(tc.args, emptyTr, &stdout, &stderr)
			if rc != 1 {
				t.Fatalf("runCLI(%v) rc=%d, want 1 (stderr=%q)", tc.args, rc, stderr.String())
			}
			if !strings.Contains(stderr.String(), "unexpected positional arguments") {
				t.Fatalf("runCLI(%v) stderr=%q, want substring %q", tc.args, stderr.String(), "unexpected positional arguments")
			}
		})
	}
}
