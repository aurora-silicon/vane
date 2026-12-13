package main

import (
	"bytes"
	"strings"
	"testing"

	"github.com/aurora-silicon/vane/internal/ane"
	"github.com/aurora-silicon/vane/internal/ref"
)

func TestCmdRunAndAnecRejectPositionalArgs(t *testing.T) {
	emptyTr := ane.NewMockTransport(map[string]ane.MockDeviceSpec{}, nil)

	cases := []struct {
		name string
		args []string
	}{
		{"run_trailing_arg", []string{"run", "--hwx", "prog.hwx", "extra.bin"}},
		{"run_only_positional", []string{"run", "prog.hwx"}},
		{"run_anec_trailing_arg", []string{"run-anec", "--anec", "prog.anec", "extra.bin"}},
		{"run_anec_only_positional", []string{"run-anec", "prog.anec"}},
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

func TestBuildActSpecParity(t *testing.T) {
	opt := func(v float64) optFloatFlag {
		return optFloatFlag{set: true, val: v}
	}
	var unset optFloatFlag

	// Verify optFloatFlag.Ptr() returns nil when unset and an independent copy when set.
	if unset.Ptr() != nil {
		t.Fatalf("unset optFloatFlag.Ptr() = %v, want nil", unset.Ptr())
	}
	f := opt(3.5)
	p := f.Ptr()
	if p == nil || *p != 3.5 {
		t.Fatalf("set optFloatFlag.Ptr() = %v, want 3.5", p)
	}
	f.val = 9.0
	if *p != 3.5 {
		t.Fatalf("optFloatFlag.Ptr() aliased receiver value: got %v, want 3.5", *p)
	}

	// Cover all 25 activation names (plus empty string) and parameter priority chains.
	cases := []struct {
		name                             string
		act                              string
		alpha, beta, lo, hi, eps, scalar optFloatFlag
		wantErr                          bool
	}{
		{"empty", "", unset, unset, unset, unset, unset, unset, false},
		{"none", "none", unset, unset, unset, unset, unset, unset, false},
		{"relu", "relu", unset, unset, unset, unset, unset, unset, false},
		{"copy", "copy", unset, unset, unset, unset, unset, unset, false},
		{"relu6", "relu6", unset, unset, unset, unset, unset, unset, false},
		{"abs", "abs", unset, unset, unset, unset, unset, unset, false},
		{"sign", "sign", unset, unset, unset, unset, unset, unset, false},
		{"tanh", "tanh", unset, unset, unset, unset, unset, unset, false},
		{"erf", "erf", unset, unset, unset, unset, unset, unset, false},
		{"sigmoid", "sigmoid", unset, unset, unset, unset, unset, unset, false},
		{"gelu", "GELU", unset, unset, unset, unset, unset, unset, false},
		{"silu", "silu", unset, unset, unset, unset, unset, unset, false},
		{"exp2", "exp2", unset, unset, unset, unset, unset, unset, false},
		{"exp", "exp", unset, unset, unset, unset, unset, unset, false},
		{"sqrt", "sqrt", unset, unset, unset, unset, unset, unset, false},
		{"inverse", "inverse", unset, unset, unset, unset, unset, unset, false},
		{"log2", "log2", unset, unset, unset, unset, unset, unset, false},
		{"clip_valid", "clip", unset, unset, opt(-1.5), opt(2.5), unset, unset, false},
		{"clip_missing_hi", "clip", unset, unset, opt(-1.0), unset, unset, unset, true},
		{"clip_missing_lo", "clip", unset, unset, unset, opt(1.0), unset, unset, true},
		{"leaky_relu_default", "leaky_relu", unset, unset, unset, unset, unset, unset, false},
		{"leaky_relu_custom", "leaky_relu", opt(0.2), unset, unset, unset, unset, unset, false},
		{"threshold_scalar", "threshold", opt(1.0), unset, opt(2.0), unset, unset, opt(0.5), false},
		{"threshold_alpha", "threshold", opt(1.0), unset, opt(2.0), unset, unset, unset, false},
		{"threshold_lo", "threshold", unset, unset, opt(2.0), unset, unset, unset, false},
		{"thresholded_relu_default", "thresholded_relu", unset, unset, unset, unset, unset, unset, false},
		{"thresholded_relu_alpha", "thresholded_relu", opt(0.3), unset, opt(0.9), unset, unset, opt(0.6), false},
		{"thresholded_relu_scalar", "thresholded_relu", unset, unset, opt(0.9), unset, unset, opt(0.6), false},
		{"thresholded_relu_lo", "thresholded_relu", unset, unset, opt(0.9), unset, unset, unset, false},
		{"hard_sigmoid_default", "hard_sigmoid", unset, unset, unset, unset, unset, unset, false},
		{"hard_sigmoid_custom", "hard_sigmoid", opt(0.1), opt(0.4), unset, unset, unset, unset, false},
		{"clamp_max_scalar", "clamp_max", opt(1.0), unset, opt(2.0), unset, unset, opt(3.0), false},
		{"clamp_max_lo", "clamp_max", opt(1.0), unset, opt(2.0), unset, unset, unset, false},
		{"clamp_max_alpha", "clamp_max", opt(1.0), unset, unset, unset, unset, unset, false},
		{"clamp_min_scalar", "clamp_min", opt(1.0), unset, unset, opt(2.0), unset, opt(3.0), false},
		{"clamp_min_hi", "clamp_min", opt(1.0), unset, unset, opt(2.0), unset, unset, false},
		{"clamp_min_alpha", "clamp_min", opt(1.0), unset, unset, unset, unset, unset, false},
		{"elu_default", "elu", unset, unset, unset, unset, unset, unset, false},
		{"elu_custom", "elu", opt(1.5), unset, unset, unset, unset, unset, false},
		{"scaled_tanh_default", "scaled_tanh", unset, unset, unset, unset, unset, unset, false},
		{"scaled_tanh_custom", "scaled_tanh", opt(1.7), opt(0.6), unset, unset, unset, unset, false},
		{"rsqrt_default", "rsqrt", unset, unset, unset, unset, unset, unset, false},
		{"rsqrt_custom", "rsqrt", unset, unset, unset, unset, opt(1e-5), unset, false},
		{"unknown", "swish_v99", unset, unset, unset, unset, unset, unset, true},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			got, err := buildActSpec(tc.act, tc.alpha, tc.beta, tc.lo, tc.hi, tc.eps, tc.scalar)
			want, wantErr := (ref.GraphActSpec{
				Name:   tc.act,
				Alpha:  tc.alpha.Ptr(),
				Beta:   tc.beta.Ptr(),
				Lo:     tc.lo.Ptr(),
				Hi:     tc.hi.Ptr(),
				Eps:    tc.eps.Ptr(),
				Scalar: tc.scalar.Ptr(),
			}).ToActSpec()
			if (err != nil) != tc.wantErr {
				t.Fatalf("buildActSpec(%q) err=%v, wantErr=%t", tc.act, err, tc.wantErr)
			}
			if (err != nil) != (wantErr != nil) {
				t.Fatalf("buildActSpec(%q) err=%v vs GraphActSpec.ToActSpec() err=%v", tc.act, err, wantErr)
			}
			if err == nil && got != want {
				t.Fatalf("buildActSpec(%q) = %+v, want %+v", tc.act, got, want)
			}
		})
	}

	// Verify resolveConvActivation parity with GraphNodeSpec.ResolveConvAct().
	convCases := []struct {
		name     string
		relu     bool
		act      string
		wantSpec ref.ActSpec
		wantLut  bool
		wantErr  bool
	}{
		{"neither", false, "", ref.ActSpec{Name: "none"}, false, false},
		{"relu_flag", true, "", ref.ActSpec{Name: "relu"}, false, false},
		{"act_none", false, "none", ref.ActSpec{Name: "none"}, false, false},
		{"act_relu", false, "relu", ref.ActSpec{Name: "relu"}, false, false},
		{"both_relu", true, "relu", ref.ActSpec{Name: "relu"}, false, false},
		{"act_gelu", false, "gelu", ref.ActSpec{Name: "gelu"}, true, false},
		{"conflict_relu_none", true, "none", ref.ActSpec{}, false, true},
		{"conflict_relu_gelu", true, "gelu", ref.ActSpec{}, false, true},
		{"unknown_act", false, "bogus", ref.ActSpec{}, false, true},
	}
	for _, tc := range convCases {
		t.Run("conv_"+tc.name, func(t *testing.T) {
			gotSpec, gotLut, err := resolveConvActivation(tc.relu, tc.act, unset, unset, unset, unset, unset, unset)
			if (err != nil) != tc.wantErr {
				t.Fatalf("resolveConvActivation(relu=%t, act=%q) err=%v, wantErr=%t", tc.relu, tc.act, err, tc.wantErr)
			}
			if err == nil && (gotSpec != tc.wantSpec || gotLut != tc.wantLut) {
				t.Fatalf("resolveConvActivation(relu=%t, act=%q) = (%+v, %t), want (%+v, %t)",
					tc.relu, tc.act, gotSpec, gotLut, tc.wantSpec, tc.wantLut)
			}
		})
	}
}
