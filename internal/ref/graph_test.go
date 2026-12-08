package ref

import (
	"encoding/json"
	"math"
	"testing"

	"github.com/aurora-silicon/vane/internal/fp16"
)

func makeConstTensor(c, h, w int, vals []float64) Tensor {
	t, _ := NewTensor(1, c, h, w)
	for i := range t.Data {
		t.Data[i] = fp16.FromFloat64(vals[i%len(vals)])
	}
	return t
}

func makeConstWeights(n int, vals []float64) []uint16 {
	out := make([]uint16, n)
	for i := range out {
		out[i] = fp16.FromFloat64(vals[i%len(vals)])
	}
	return out
}

func TestEvalGraphConvChainAndResidual(t *testing.T) {
	// Residual block: x -> c1 (conv3x3 dense + relu) -> c2 (conv1x1) -> add(c2, x)
	spec := GraphSpec{
		Target:    "h17",
		Placement: "auto",
		Inputs:    []GraphInputSpec{{Name: "x", C: 4, H: 4, W: 4}},
		Nodes: []GraphNodeSpec{
			{ID: "c1", Op: "conv3x3", Mode: "dense", Cout: 4, Stride: 1, Pad: "same", Relu: true, Inputs: []string{"x"}},
			{ID: "c2", Op: "conv1x1", Cout: 4, Inputs: []string{"c1"}},
			{ID: "res", Op: "pe", PeOp: "add", Inputs: []string{"c2", "x"}},
		},
	}

	x := makeConstTensor(4, 4, 4, []float64{0.5, -0.25, 0.75, 0.125})
	w1 := makeConstWeights(4*4*9, []float64{0.125, -0.0625, 0.0625})
	b1 := makeConstWeights(4, []float64{0.25, -0.125, 0.0, 0.125})
	w2 := makeConstWeights(4*4, []float64{0.25, -0.125, 0.5, 0.0625})

	nw := map[string]GraphNodeWeights{
		"c1": {Weights: w1, Bias: b1},
		"c2": {Weights: w2},
	}
	inps := map[string]Tensor{"x": x}

	gotQ, envQ, err := EvalGraphQ1516(spec, inps, nw)
	if err != nil {
		t.Fatalf("EvalGraphQ1516: %v", err)
	}
	gotF, _, err := EvalGraphF64(spec, inps, nw)
	if err != nil {
		t.Fatalf("EvalGraphF64: %v", err)
	}

	// Manually step Q15.16 to verify composition identity
	m1, err := Conv2d3x3Q1516(x, w1, 4, b1, 1, "same", 1, true)
	if err != nil {
		t.Fatalf("manual c1: %v", err)
	}
	m2, err := Conv2d1x1Q1516(m1, w2, 4, nil, false)
	if err != nil {
		t.Fatalf("manual c2: %v", err)
	}
	m3, err := PeBinary("add", m2, x, false)
	if err != nil {
		t.Fatalf("manual add: %v", err)
	}

	for i := range gotQ.Data {
		if gotQ.Data[i] != m3.Data[i] {
			t.Fatalf("Q15.16 mismatch at %d: got 0x%04x, want 0x%04x", i, gotQ.Data[i], m3.Data[i])
		}
	}
	if _, ok := envQ["c1"]; !ok {
		t.Fatalf("expected intermediate 'c1' in envQ")
	}

	// Q15.16 and F64 should closely agree on well-scaled inputs
	res, err := CompareFP16(gotQ.Data, gotF.Data, 2e-2, 2e-2, nil)
	if err != nil || !res.Passed {
		t.Fatalf("CompareFP16 Q15.16 vs F64 failed: err=%v passed=%t maxAbs=%g", err, res.Passed, res.MaxAbsErr)
	}
}

func TestEvalGraphMixedNePeLutAndBroadcast(t *testing.T) {
	// 2-input graph: x [4, 4, 8], z [4, 1, 1]
	// c1 = conv1x1(x, act=gelu) -> p1 = pe chain(in_scale=0.5, bias=0.25) -> l1 = lut(silu) -> out = pe add(l1, z)
	rawJSON := `{
		"target": "h17",
		"placement": "auto",
		"inputs": [
			{"name": "x", "c": 4, "h": 4, "w": 8},
			{"name": "z", "c": 4, "h": 1, "w": 1}
		],
		"nodes": [
			{"id": "c1", "op": "conv1x1", "inputs": ["x"], "cout": 4, "act": "gelu"},
			{"id": "p1", "op": "pe", "pe_op": "chain", "inputs": ["c1"], "in_scale": 0.5, "bias": 0.25},
			{"id": "l1", "op": "lut", "inputs": ["p1"], "act": {"name": "hard_sigmoid", "alpha": 0.2, "beta": 0.5}},
			{"id": "out", "op": "pe", "pe_op": "add", "inputs": ["l1", "z"]}
		]
	}`
	var spec GraphSpec
	if err := json.Unmarshal([]byte(rawJSON), &spec); err != nil {
		t.Fatalf("unmarshal graph JSON: %v", err)
	}
	x := makeConstTensor(4, 4, 8, []float64{-1.0, -0.25, 0.5, 1.25, 0.0})
	z := makeConstTensor(4, 1, 1, []float64{0.125, -0.125, 0.25, 0.5})
	w1 := makeConstWeights(4*4, []float64{0.25, -0.125, 0.5, 0.125})

	gotQ, _, err := EvalGraphQ1516(spec, map[string]Tensor{"x": x, "z": z}, map[string]GraphNodeWeights{
		"c1": {Weights: w1},
	})
	if err != nil {
		t.Fatalf("EvalGraphQ1516 mixed: %v", err)
	}
	gotF, _, err := EvalGraphF64(spec, map[string]Tensor{"x": x, "z": z}, map[string]GraphNodeWeights{
		"c1": {Weights: w1},
	})
	if err != nil {
		t.Fatalf("EvalGraphF64 mixed: %v", err)
	}
	if gotQ.C != 4 || gotQ.H != 4 || gotQ.W != 8 {
		t.Fatalf("unexpected output shape (%d,%d,%d)", gotQ.C, gotQ.H, gotQ.W)
	}
	res, err := CompareFP16(gotQ.Data, gotF.Data, 3e-2, 3e-2, nil)
	if err != nil || !res.Passed {
		t.Fatalf("mixed Q15.16 vs F64 mismatch: err=%v passed=%t maxAbs=%g", err, res.Passed, res.MaxAbsErr)
	}
}

func TestResolvePe1ChainSmulSdivPlacementAndGuards(t *testing.T) {
	f2 := 2.0
	inSc, b, sc, err := resolvePe1ChainParams(GraphNodeSpec{ID: "m", Op: "pe", PeOp: "smul", Scalar: &f2})
	if err != nil {
		t.Fatalf("smul failed: %v", err)
	}
	if inSc != nil || b != nil || sc == nil || *sc != fp16.FromFloat64(2.0) {
		t.Fatalf("smul expected scale=2.0 (inScale=nil, bias=nil), got inScale=%v bias=%v scale=%v", inSc, b, sc)
	}

	inSc, b, sc, err = resolvePe1ChainParams(GraphNodeSpec{ID: "d", Op: "pe", PeOp: "sdiv", Scalar: &f2})
	if err != nil {
		t.Fatalf("sdiv failed: %v", err)
	}
	if inSc != nil || b != nil || sc == nil || *sc != fp16.FromFloat64(0.5) {
		t.Fatalf("sdiv expected scale=0.5 (inScale=nil, bias=nil), got inScale=%v bias=%v scale=%v", inSc, b, sc)
	}

	// Non-finite fp16 divisors (+Inf, -Inf, NaN, and finite float64 overflowing fp16) must be rejected
	for _, bad := range []float64{math.Inf(1), math.Inf(-1), math.NaN(), 1e5, -1e5} {
		v := bad
		if _, _, _, err := resolvePe1ChainParams(GraphNodeSpec{ID: "bad", Op: "pe", PeOp: "sdiv", Scalar: &v}); err == nil {
			t.Fatalf("expected sdiv with scalar=%v to fail", bad)
		}
	}
}

func TestEvalGraphSpaceToDepthAndDepthToSpace(t *testing.T) {
	rawJSON := `{
		"target": "h17",
		"inputs": [{"name": "x", "c": 3, "h": 8, "w": 8}],
		"nodes": [
			{"id": "s2d", "op": "space_to_depth", "inputs": ["x"], "blocksize": 2},
			{"id": "c1", "op": "conv1x1", "inputs": ["s2d"], "cout": 12},
			{"id": "d2s", "op": "depth_to_space", "inputs": ["c1"], "blocksize": 2, "mode": "CRD"}
		]
	}`
	var spec GraphSpec
	if err := json.Unmarshal([]byte(rawJSON), &spec); err != nil {
		t.Fatalf("unmarshal graph JSON: %v", err)
	}
	x := makeConstTensor(3, 8, 8, []float64{-0.5, 0.25, 0.75, -0.125, 1.0})
	// Identity 12x12 conv weights so we can compare directly against DepthToSpace(SpaceToDepth(x))
	w := make([]uint16, 12*12)
	for i := 0; i < 12; i++ {
		w[i*12+i] = fp16.FromFloat64(1.0)
	}
	gotQ, envQ, err := EvalGraphQ1516(spec, map[string]Tensor{"x": x}, map[string]GraphNodeWeights{"c1": {Weights: w}})
	if err != nil {
		t.Fatalf("EvalGraphQ1516 s2d->conv->d2s: %v", err)
	}
	gotF, _, err := EvalGraphF64(spec, map[string]Tensor{"x": x}, map[string]GraphNodeWeights{"c1": {Weights: w}})
	if err != nil {
		t.Fatalf("EvalGraphF64 s2d->conv->d2s: %v", err)
	}
	if envQ["s2d"].C != 12 || envQ["s2d"].H != 4 || envQ["s2d"].W != 4 {
		t.Fatalf("unexpected s2d shape: (%d,%d,%d,%d)", envQ["s2d"].N, envQ["s2d"].C, envQ["s2d"].H, envQ["s2d"].W)
	}
	if gotQ.C != 3 || gotQ.H != 8 || gotQ.W != 8 {
		t.Fatalf("unexpected d2s output shape: (%d,%d,%d,%d)", gotQ.N, gotQ.C, gotQ.H, gotQ.W)
	}
	manualS2D, err := SpaceToDepth(x, 2)
	if err != nil {
		t.Fatalf("manual SpaceToDepth: %v", err)
	}
	manualD2S, err := DepthToSpace(manualS2D, 2, "CRD")
	if err != nil {
		t.Fatalf("manual DepthToSpace: %v", err)
	}
	for i := range manualD2S.Data {
		if gotQ.Data[i] != manualD2S.Data[i] || gotF.Data[i] != manualD2S.Data[i] {
			t.Fatalf("mismatch at %d: q=0x%04x f=0x%04x want=0x%04x", i, gotQ.Data[i], gotF.Data[i], manualD2S.Data[i])
		}
	}
}

func TestEvalGraphConvTranspose(t *testing.T) {
	rawJSON := `{
		"target": "h17",
		"inputs": [{"name": "x", "c": 4, "h": 4, "w": 5}],
		"nodes": [
			{
				"id": "up",
				"op": "ConvTranspose",
				"inputs": ["x"],
				"cout": 6,
				"kh": 3,
				"kw": 3,
				"strides": [2, 2],
				"pads": [1, 1, 1, 1],
				"output_padding": [1, 1],
				"group": 2
			},
			{
				"id": "post",
				"op": "conv1x1",
				"inputs": ["up"],
				"cout": 4,
				"relu": true
			}
		]
	}`
	var spec GraphSpec
	if err := json.Unmarshal([]byte(rawJSON), &spec); err != nil {
		t.Fatalf("unmarshal ConvTranspose graph JSON: %v", err)
	}
	x := makeConstTensor(4, 4, 5, []float64{-0.5, 0.25, 0.75, -0.125, 0.5})
	// group=2, cin=4, cout=6 -> coutPerG=3 -> weight len = 4 * 3 * 3 * 3 = 108
	wUp := makeConstWeights(4*3*3*3, []float64{0.125, -0.0625, 0.25, -0.125, 0.0625})
	bUp := makeConstWeights(6, []float64{0.125, -0.25, 0.0, 0.25, -0.125, 0.0625})
	wPost := makeConstWeights(4*6, []float64{0.25, -0.125, 0.125, 0.5})

	nw := map[string]GraphNodeWeights{
		"up":   {Weights: wUp, Bias: bUp},
		"post": {Weights: wPost},
	}
	gotQ, envQ, err := EvalGraphQ1516(spec, map[string]Tensor{"x": x}, nw)
	if err != nil {
		t.Fatalf("EvalGraphQ1516 ConvTranspose failed: %v", err)
	}
	gotF, envF, err := EvalGraphF64(spec, map[string]Tensor{"x": x}, nw)
	if err != nil {
		t.Fatalf("EvalGraphF64 ConvTranspose failed: %v", err)
	}
	if envQ["up"].C != 6 || envQ["up"].H != 8 || envQ["up"].W != 10 {
		t.Fatalf("unexpected up shape: (%d,%d,%d,%d)", envQ["up"].N, envQ["up"].C, envQ["up"].H, envQ["up"].W)
	}
	manualUp, err := ConvTranspose2d(x, wUp, bUp, ConvTransposeSpec{
		Cout: 6, KH: 3, KW: 3, SH: 2, SW: 2, PT: 1, PL: 1, PB: 1, PR: 1, OpH: 1, OpW: 1, Group: 2,
	})
	if err != nil {
		t.Fatalf("manual ConvTranspose2d failed: %v", err)
	}
	for i := range manualUp.Data {
		if envF["up"].Data[i] != manualUp.Data[i] {
			t.Fatalf("graph F64 ConvTranspose mismatch at %d: got 0x%04x, want 0x%04x", i, envF["up"].Data[i], manualUp.Data[i])
		}
	}
	res, err := CompareFP16(gotQ.Data, gotF.Data, 2e-2, 2e-2, nil)
	if err != nil || !res.Passed {
		t.Fatalf("ConvTranspose graph Q15.16 vs F64 mismatch: err=%v res=%+v", err, res)
	}

	// Negative checks: fail-closed validation in EvalGraph for ConvTranspose
	badIn := map[string]Tensor{"x": makeConstTensor(4, 4, 4, []float64{1.0})}
	badW := map[string]GraphNodeWeights{"bad": {Weights: makeConstWeights(4*4*4, []float64{0.1})}}
	badNodes := []struct {
		name string
		node GraphNodeSpec
	}{
		{"invalid_output_padding_len", GraphNodeSpec{ID: "bad", Op: "ConvTranspose", Inputs: []string{"x"}, Cout: 4, KH: 2, KW: 2, OutputPadding: []int{1}}},
		{"zero_stride", GraphNodeSpec{ID: "bad", Op: "ConvTranspose", Inputs: []string{"x"}, Cout: 4, KH: 2, KW: 2, Strides: []int{0, 2}}},
		{"neg_stride", GraphNodeSpec{ID: "bad", Op: "ConvTranspose", Inputs: []string{"x"}, Cout: 4, KH: 2, KW: 2, Strides: []int{2, -1}}},
		{"zero_dilation", GraphNodeSpec{ID: "bad", Op: "ConvTranspose", Inputs: []string{"x"}, Cout: 4, KH: 2, KW: 2, Dilations: []int{0, 1}}},
		{"neg_dilation", GraphNodeSpec{ID: "bad", Op: "ConvTranspose", Inputs: []string{"x"}, Cout: 4, KH: 2, KW: 2, Dilations: []int{1, -1}}},
		{"unsupported_relu", GraphNodeSpec{ID: "bad", Op: "ConvTranspose", Inputs: []string{"x"}, Cout: 4, KH: 2, KW: 2, Relu: true}},
		{"unsupported_act", GraphNodeSpec{ID: "bad", Op: "ConvTranspose", Inputs: []string{"x"}, Cout: 4, KH: 2, KW: 2, Act: &GraphActSpec{Name: "relu"}}},
	}
	for _, tc := range badNodes {
		badSpec := GraphSpec{
			Target: "h17",
			Inputs: []GraphInputSpec{{Name: "x", C: 4, H: 4, W: 4}},
			Nodes:  []GraphNodeSpec{tc.node},
		}
		if _, _, err := EvalGraphF64(badSpec, badIn, badW); err == nil {
			t.Fatalf("expected EvalGraphF64 error for %s", tc.name)
		}
		if _, _, err := EvalGraphQ1516(badSpec, badIn, badW); err == nil {
			t.Fatalf("expected EvalGraphQ1516 error for %s", tc.name)
		}
	}
}

func TestEvalGraphPad(t *testing.T) {
	rawJSON := `{
		"target": "h17",
		"inputs": [{"name": "x", "c": 2, "h": 3, "w": 4}],
		"nodes": [
			{"id": "p_const", "op": "pad", "inputs": ["x"], "pt": 1, "pl": 2, "pb": 1, "pr": 0, "mode": "constant", "constant_value": 0.5},
			{"id": "p_4", "op": "pad", "inputs": ["x"], "pads": [1, 1, 0, 2], "scalar": -0.25},
			{"id": "p_8_edge", "op": "pad", "inputs": ["x"], "pads": [0, 0, 1, 2, 0, 0, 2, 1], "mode": "edge"},
			{"id": "p_refl", "op": "pad", "inputs": ["p_const"], "pads": [1, 1, 2, 2], "mode": "reflect"}
		]
	}`
	var spec GraphSpec
	if err := json.Unmarshal([]byte(rawJSON), &spec); err != nil {
		t.Fatalf("unmarshal pad graph JSON: %v", err)
	}
	x := makeConstTensor(2, 3, 4, []float64{-0.5, 0.25, 0.75, -1.0, 1.5})
	x.Data[0] = fp16.NegZero

	gotQ, envQ, err := EvalGraphQ1516(spec, map[string]Tensor{"x": x}, nil)
	if err != nil {
		t.Fatalf("EvalGraphQ1516 pad failed: %v", err)
	}
	gotF, envF, err := EvalGraphF64(spec, map[string]Tensor{"x": x}, nil)
	if err != nil {
		t.Fatalf("EvalGraphF64 pad failed: %v", err)
	}

	wantConst, _ := Pad2d(x, 1, 2, 1, 0, "constant", 0.5)
	want4, _ := Pad2d(x, 1, 1, 0, 2, "constant", -0.25)
	wantEdge, _ := Pad2d(x, 1, 2, 2, 1, "edge", 0.0)
	wantRefl, _ := Pad2d(wantConst, 1, 1, 2, 2, "reflect", 0.0)

	checkExact := func(name string, got, want Tensor) {
		t.Helper()
		if got.N != want.N || got.C != want.C || got.H != want.H || got.W != want.W {
			t.Fatalf("%s shape (%d,%d,%d,%d) != want (%d,%d,%d,%d)", name, got.N, got.C, got.H, got.W, want.N, want.C, want.H, want.W)
		}
		for i := range want.Data {
			if got.Data[i] != want.Data[i] {
				t.Fatalf("%s[%d] = 0x%04x, want 0x%04x", name, i, got.Data[i], want.Data[i])
			}
		}
	}
	checkExact("p_const(Q)", envQ["p_const"], wantConst)
	checkExact("p_4(Q)", envQ["p_4"], want4)
	checkExact("p_8_edge(Q)", envQ["p_8_edge"], wantEdge)
	checkExact("p_refl(Q)", gotQ, wantRefl)
	checkExact("p_refl(F)", gotF, wantRefl)
	checkExact("p_const(F)", envF["p_const"], wantConst)

	// Negative error checks for pad
	badVal := math.Inf(1)
	badNodes := []struct {
		name string
		node GraphNodeSpec
	}{
		{"wrong_inputs", GraphNodeSpec{ID: "bad", Op: "pad", Inputs: []string{"x", "x"}, Pads: []int{1, 1, 1, 1}}},
		{"bad_pads_len_2", GraphNodeSpec{ID: "bad", Op: "pad", Inputs: []string{"x"}, Pads: []int{1, 1}}},
		{"bad_pads_len_6", GraphNodeSpec{ID: "bad", Op: "pad", Inputs: []string{"x"}, Pads: []int{0, 0, 1, 1, 0, 0}}},
		{"nonzero_N0_pad8", GraphNodeSpec{ID: "bad", Op: "pad", Inputs: []string{"x"}, Pads: []int{1, 0, 0, 0, 0, 0, 0, 0}}},
		{"nonzero_C0_pad8", GraphNodeSpec{ID: "bad", Op: "pad", Inputs: []string{"x"}, Pads: []int{0, 1, 0, 0, 0, 0, 0, 0}}},
		{"nonzero_N1_pad8", GraphNodeSpec{ID: "bad", Op: "pad", Inputs: []string{"x"}, Pads: []int{0, 0, 0, 0, 1, 0, 0, 0}}},
		{"nonzero_C1_pad8", GraphNodeSpec{ID: "bad", Op: "pad", Inputs: []string{"x"}, Pads: []int{0, 0, 0, 0, 0, 1, 0, 0}}},
		{"neg_pad", GraphNodeSpec{ID: "bad", Op: "pad", Inputs: []string{"x"}, PT: -1}},
		{"bad_mode", GraphNodeSpec{ID: "bad", Op: "pad", Inputs: []string{"x"}, PT: 1, Mode: "wrap"}},
		{"reflect_oob", GraphNodeSpec{ID: "bad", Op: "pad", Inputs: []string{"x"}, PT: 3, Mode: "reflect"}},
		{"nonfinite_const", GraphNodeSpec{ID: "bad", Op: "pad", Inputs: []string{"x"}, PT: 1, ConstantValue: &badVal}},
		{"overflow_pad", GraphNodeSpec{ID: "bad", Op: "pad", Inputs: []string{"x"}, PT: math.MaxInt}},
	}
	inMap := map[string]Tensor{"x": x}
	for _, tc := range badNodes {
		badSpec := GraphSpec{
			Target: "h17",
			Inputs: []GraphInputSpec{{Name: "x", C: 2, H: 3, W: 4}},
			Nodes:  []GraphNodeSpec{tc.node},
		}
		if _, _, err := EvalGraphQ1516(badSpec, inMap, nil); err == nil {
			t.Fatalf("expected EvalGraphQ1516 error for pad %s", tc.name)
		}
		if _, _, err := EvalGraphF64(badSpec, inMap, nil); err == nil {
			t.Fatalf("expected EvalGraphF64 error for pad %s", tc.name)
		}
	}
}

func TestEvalGraphResizeAndUpsample(t *testing.T) {
	rawJSON := `{
		"target": "h17",
		"inputs": [{"name": "x", "c": 2, "h": 2, "w": 2}],
		"nodes": [
			{"id": "rn_sizes4", "op": "resize", "inputs": ["x"], "mode": "nearest", "sizes": [1, 2, 4, 4]},
			{"id": "rn_sizes2", "op": "resize", "inputs": ["x"], "sizes": [4, 2], "coord_mode": "asymmetric", "nearest_mode": "floor"},
			{"id": "rn_scales4", "op": "resize", "inputs": ["x"], "scales": [1.0, 1.0, 2.0, 3.0]},
			{"id": "rn_scales2", "op": "resize", "inputs": ["x"], "scales": [1.0, 2.0]},
			{"id": "rn_shsw", "op": "resize", "inputs": ["x"], "sh": 2, "sw": 2},
			{"id": "rn_sh_only", "op": "resize", "inputs": ["x"], "sh": 2},
			{"id": "rl_hp", "op": "resize", "inputs": ["x"], "mode": "linear", "sizes": [4, 4]},
			{"id": "rl_pt", "op": "resize", "inputs": ["x"], "mode": "linear", "sizes": [1, 1], "coord_mode": "pytorch_half_pixel"},
			{"id": "rl_scales", "op": "resize", "inputs": ["x"], "mode": "linear", "scales": [1.0, 1.0, 2.0, 2.0], "coord_mode": "asymmetric"},
			{"id": "rl_scales_exact_frac", "op": "resize", "inputs": ["x"], "mode": "linear", "scales": [1.0, 1.0, 1.5, 2.0]},
			{"id": "rl_shsw", "op": "resize", "inputs": ["x"], "mode": "linear", "sh": 2, "sw": 1},
			{"id": "up_near", "op": "upsample", "inputs": ["x"], "scales": [1.0, 1.0, 2.0, 2.0]},
			{"id": "up_lin", "op": "upsample", "inputs": ["x"], "mode": "linear", "scales": [2.0, 2.0]},
			{"id": "up_lin_exact_frac", "op": "upsample", "inputs": ["x"], "mode": "linear", "scales": [1.0, 1.0, 1.5, 2.0]}
		]
	}`
	var spec GraphSpec
	if err := json.Unmarshal([]byte(rawJSON), &spec); err != nil {
		t.Fatalf("unmarshal resize/upsample graph JSON: %v", err)
	}
	x, _ := NewTensor(1, 2, 2, 2)
	for i, v := range []float64{0, 4, 8, 12, 1, 5, 9, 13} {
		x.Data[i] = fp16.FromFloat64(v)
	}

	_, envQ, err := EvalGraphQ1516(spec, map[string]Tensor{"x": x}, nil)
	if err != nil {
		t.Fatalf("EvalGraphQ1516 resize/upsample failed: %v", err)
	}
	_, envF, err := EvalGraphF64(spec, map[string]Tensor{"x": x}, nil)
	if err != nil {
		t.Fatalf("EvalGraphF64 resize/upsample failed: %v", err)
	}

	mustEqual := func(id string, want Tensor) {
		t.Helper()
		for _, tag := range []struct {
			lbl string
			m   map[string]Tensor
		}{{"Q15.16", envQ}, {"F64", envF}} {
			got := tag.m[id]
			if got.N != want.N || got.C != want.C || got.H != want.H || got.W != want.W {
				t.Fatalf("%s (%s): shape (%d,%d,%d,%d) != (%d,%d,%d,%d)",
					id, tag.lbl, got.N, got.C, got.H, got.W, want.N, want.C, want.H, want.W)
			}
			for i := range want.Data {
				if got.Data[i] != want.Data[i] {
					t.Fatalf("%s (%s)[%d] = 0x%04x, want 0x%04x", id, tag.lbl, i, got.Data[i], want.Data[i])
				}
			}
		}
	}

	w, _ := ResizeNearest(x, 4, 4, "half_pixel", "round_prefer_floor")
	mustEqual("rn_sizes4", w)
	mustEqual("rn_shsw", w)
	w, _ = ResizeNearest(x, 4, 2, "asymmetric", "floor")
	mustEqual("rn_sizes2", w)
	mustEqual("rn_sh_only", w)
	w, _ = ResizeNearest(x, 4, 6, "", "")
	mustEqual("rn_scales4", w)
	w, _ = ResizeNearest(x, 2, 4, "", "")
	mustEqual("rn_scales2", w)
	w, _ = ResizeLinear(x, 4, 4, "half_pixel")
	mustEqual("rl_hp", w)
	w, _ = ResizeLinear(x, 1, 1, "pytorch_half_pixel")
	mustEqual("rl_pt", w)
	w, _ = ResizeLinear(x, 4, 4, "asymmetric")
	mustEqual("rl_scales", w)
	// Upsample defaults coord_mode to asymmetric (distinct from half_pixel)
	mustEqual("up_lin", w)
	w, _ = ResizeLinear(x, 3, 4, "half_pixel")
	mustEqual("rl_scales_exact_frac", w)
	w, _ = ResizeLinear(x, 3, 4, "asymmetric")
	mustEqual("up_lin_exact_frac", w)
	w, _ = ResizeLinear(x, 4, 2, "half_pixel")
	mustEqual("rl_shsw", w)
	w, _ = ResizeNearest(x, 4, 4, "asymmetric", "floor")
	mustEqual("up_near", w)

	// Negative error checks for resize & upsample (on H=2, W=2 input)
	badNodes := []struct {
		name string
		node GraphNodeSpec
	}{
		{"wrong_inputs", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x", "x"}, Sizes: []int{4, 4}}},
		{"sizes_and_scales_mutex", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, Sizes: []int{4, 4}, Scales: []float64{2, 2}}},
		{"sizes_and_sh_mutex", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, Sizes: []int{4, 4}, SH: 2}},
		{"scales_and_sw_mutex", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, Scales: []float64{2, 2}, SW: 2}},
		{"missing_target_size", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}}},
		{"bad_sizes_len", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, Sizes: []int{1, 2, 4}}},
		{"bad_sizes_NC", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, Sizes: []int{1, 3, 4, 4}}},
		{"bad_scales_len", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, Scales: []float64{1, 2, 2}}},
		{"bad_scales_N", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, Scales: []float64{2, 1, 2, 2}}},
		{"bad_scales_C", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, Scales: []float64{1, 0.5, 2, 2}}},
		{"bad_scales_nan", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, Scales: []float64{math.NaN(), 2}}},
		{"bad_scales_inf", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, Scales: []float64{2, math.Inf(1)}}},
		{"bad_scales_zero", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, Scales: []float64{0, 2}}},
		{"bad_scales_huge", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, Scales: []float64{1e30, 1}}},
		{"nearest_non_exact_scale_2_4", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, Mode: "nearest", Scales: []float64{1, 1, 2.4, 2.0}}},
		{"upsample_non_exact_scale_2_4", GraphNodeSpec{ID: "bad", Op: "upsample", Inputs: []string{"x"}, Scales: []float64{1, 1, 2.4, 2.0}}},
		{"nearest_frac_scale_1_5", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, Mode: "nearest", Scales: []float64{1, 1, 1.5, 2.0}}},
		{"nearest_downsample_scale_0_5", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, Mode: "nearest", Scales: []float64{1, 1, 0.5, 1.0}}},
		{"linear_non_exact_scale_2_4", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, Mode: "linear", Scales: []float64{1, 1, 2.4, 2.0}}},
		{"neg_sh", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, SH: -2, SW: 2}},
		{"neg_sw", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, SH: 2, SW: -1}},
		{"overflow_sh_mul", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, SH: math.MaxInt, SW: 1}},
		{"overflow_sw_mul", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, SH: 1, SW: math.MaxInt}},
		{"bad_mode", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, Mode: "cubic", Sizes: []int{4, 4}}},
		{"nearest_non_multiple", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, Mode: "nearest", Sizes: []int{3, 4}}},
		{"nearest_bad_coord", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, Mode: "nearest", Sizes: []int{4, 4}, CoordMode: "asymmetric", NearestMode: "round_prefer_floor"}},
		{"linear_bad_coord", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, Mode: "linear", Sizes: []int{4, 4}, CoordMode: "align_corners"}},
		{"upsample_sizes_and_scales", GraphNodeSpec{ID: "bad", Op: "upsample", Inputs: []string{"x"}, Sizes: []int{4, 4}, Scales: []float64{2, 2}}},
		{"upsample_overflow_sh", GraphNodeSpec{ID: "bad", Op: "upsample", Inputs: []string{"x"}, SH: math.MaxInt}},
	}
	inMap := map[string]Tensor{"x": x}
	for _, tc := range badNodes {
		badSpec := GraphSpec{
			Target: "h17",
			Inputs: []GraphInputSpec{{Name: "x", C: 2, H: 2, W: 2}},
			Nodes:  []GraphNodeSpec{tc.node},
		}
		if _, _, err := EvalGraphQ1516(badSpec, inMap, nil); err == nil {
			t.Fatalf("expected EvalGraphQ1516 error for resize/upsample %s", tc.name)
		}
		if _, _, err := EvalGraphF64(badSpec, inMap, nil); err == nil {
			t.Fatalf("expected EvalGraphF64 error for resize/upsample %s", tc.name)
		}
	}

	// Non-exact scale truncation rejection on H=3 input (e.g., 3*2.3=6.9 -> floor 6, 3*1.5=4.5 -> floor 4)
	x3 := makeConstTensor(2, 3, 2, []float64{1, 2, 3, 4, 5, 6})
	inMap3 := map[string]Tensor{"x": x3}
	badNodesH3 := []struct {
		name string
		node GraphNodeSpec
	}{
		{"nearest_half_pixel_H3_scale_2_3", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, Mode: "nearest", CoordMode: "half_pixel", Scales: []float64{1, 1, 2.3, 1.0}}},
		{"linear_H3_scale_1_5", GraphNodeSpec{ID: "bad", Op: "resize", Inputs: []string{"x"}, Mode: "linear", Scales: []float64{1, 1, 1.5, 1.0}}},
		{"upsample_linear_H3_scale_1_5", GraphNodeSpec{ID: "bad", Op: "upsample", Inputs: []string{"x"}, Mode: "linear", Scales: []float64{1, 1, 1.5, 1.0}}},
	}
	for _, tc := range badNodesH3 {
		badSpec := GraphSpec{
			Target: "h17",
			Inputs: []GraphInputSpec{{Name: "x", C: 2, H: 3, W: 2}},
			Nodes:  []GraphNodeSpec{tc.node},
		}
		if _, _, err := EvalGraphQ1516(badSpec, inMap3, nil); err == nil {
			t.Fatalf("expected EvalGraphQ1516 error for resize/upsample %s", tc.name)
		}
		if _, _, err := EvalGraphF64(badSpec, inMap3, nil); err == nil {
			t.Fatalf("expected EvalGraphF64 error for resize/upsample %s", tc.name)
		}
	}
}

func TestEvalGraphPhaseDCompareLogicalWhereArgExtremumCast(t *testing.T) {
	// End-to-end Phase D graph exercising all 13 operators:
	//   Inputs: a [2, 2, 4], b [1, 1, 4], alt [2, 2, 4]
	//   1. gt  = greater(a, b)           (broadcasting b along C,H)
	//   2. eq  = equal(a, b)
	//   3. lt  = less(a, b)
	//   4. ge  = GreaterOrEqual(a, b)    (PascalCase alias)
	//   5. le  = less_or_equal(a, b)
	//   6. nlt = not(lt)
	//   7. m1  = and(ge, nlt)
	//   8. m2  = or(gt, eq)
	//   9. mx  = xor(m1, lt)
	//  10. sel = where(m2, a, alt)       (alt contains ±Inf/NaN on unselected positions!)
	//  11. ci  = cast(sel, to="int32")   (truncates fractional values toward zero)
	//  12. amx = argmax(ci, axis=-1, select_last_index=true)
	//  13. amn = argmin(ci, axis=3)
	rawJSON := `{
		"target": "h17",
		"inputs": [
			{"name": "a", "c": 2, "h": 2, "w": 4},
			{"name": "b", "c": 1, "h": 1, "w": 4},
			{"name": "alt", "c": 2, "h": 2, "w": 4}
		],
		"nodes": [
			{"id": "gt", "op": "greater", "inputs": ["a", "b"]},
			{"id": "eq", "op": "equal", "inputs": ["a", "b"]},
			{"id": "lt", "op": "less", "inputs": ["a", "b"]},
			{"id": "ge", "op": "GreaterOrEqual", "inputs": ["a", "b"]},
			{"id": "le", "op": "less_or_equal", "inputs": ["a", "b"]},
			{"id": "nlt", "op": "not", "inputs": ["lt"]},
			{"id": "m1", "op": "and", "inputs": ["ge", "nlt"]},
			{"id": "m2", "op": "or", "inputs": ["gt", "eq"]},
			{"id": "mx", "op": "xor", "inputs": ["m1", "lt"]},
			{"id": "sel", "op": "where", "inputs": ["m2", "a", "alt"]},
			{"id": "ci", "op": "cast", "inputs": ["sel"], "to": "int32"},
			{"id": "amn", "op": "argmin", "inputs": ["ci"], "axis": 3},
			{"id": "amx", "op": "argmax", "inputs": ["ci"], "axis": -1, "select_last_index": true}
		]
	}`
	var spec GraphSpec
	if err := json.Unmarshal([]byte(rawJSON), &spec); err != nil {
		t.Fatalf("unmarshal Phase D graph JSON: %v", err)
	}

	a, _ := NewTensor(1, 2, 2, 4)
	aVals := []float64{
		// c=0, h=0: compare vs b=[0, 1, -1, 2] -> >= at idx 0, 2, 3
		0.0, 0.5, 2.75, 2.5,
		// c=0, h=1: >= at idx 1, 2
		-1.5, 3.9, 3.1, -0.5,
		// c=1, h=0: >= at idx 0, 1, 2, 3
		1.25, 1.0, -0.25, 4.75,
		// c=1, h=1: >= at idx 2
		-2.75, 0.25, -1.0, 1.5,
	}
	for i, v := range aVals {
		a.Data[i] = fp16.FromFloat64(v)
	}
	// Put -0.0 at index 0 to test -0.0 == +0.0 through the full graph.
	a.Data[0] = fp16.NegZero

	b := makeConstTensor(1, 1, 4, []float64{0.0, 1.0, -1.0, 2.0})

	// Populate alt with ±Inf and NaN wherever m2 is true (unselected), and finite values wherever m2 is false (selected).
	alt, _ := NewTensor(1, 2, 2, 4)
	for i := range alt.Data {
		alt.Data[i] = fp16.QuietNaN
	}
	// Selected positions of alt (where a < b):
	// c=0,h=0,w=1 (0.5 < 1.0) -> -2.75 (truncates to -2)
	alt.Data[alt.Index(0, 0, 0, 1)] = fp16.FromFloat64(-2.75)
	// c=0,h=1,w=0 (-1.5 < 0.0) -> -5.5 (truncates to -5)
	alt.Data[alt.Index(0, 0, 1, 0)] = fp16.FromFloat64(-5.5)
	// c=0,h=1,w=3 (-0.5 < 2.0) -> 3.8 (truncates to 3, ties with a[0,0,1,1]=3.9 -> 3 and a[0,0,1,2]=3.1 -> 3)
	alt.Data[alt.Index(0, 0, 1, 3)] = fp16.FromFloat64(3.8)
	// c=1,h=1,w=0 (-2.75 < 0.0) -> -3.2 (truncates to -3)
	alt.Data[alt.Index(0, 1, 1, 0)] = fp16.FromFloat64(-3.2)
	// c=1,h=1,w=1 (0.25 < 1.0) -> 0.4 (truncates to 0)
	alt.Data[alt.Index(0, 1, 1, 1)] = fp16.FromFloat64(0.4)
	// c=1,h=1,w=3 (1.5 < 2.0) -> 0.9 (truncates to 0)
	alt.Data[alt.Index(0, 1, 1, 3)] = fp16.FromFloat64(0.9)
	// Also test +Inf in an unselected alt slot
	alt.Data[alt.Index(0, 0, 0, 0)] = fp16.PosInf
	alt.Data[alt.Index(0, 1, 0, 3)] = fp16.NegInf

	inps := map[string]Tensor{"a": a, "b": b, "alt": alt}
	gotQ, envQ, err := EvalGraphQ1516(spec, inps, nil)
	if err != nil {
		t.Fatalf("EvalGraphQ1516 Phase D failed: %v", err)
	}
	gotF, envF, err := EvalGraphF64(spec, inps, nil)
	if err != nil {
		t.Fatalf("EvalGraphF64 Phase D failed: %v", err)
	}

	// Verify exact match between Q15.16 and F64 modes across every intermediate node
	for id, qT := range envQ {
		fT := envF[id]
		assertExactTensor(t, "Phase D Q vs F "+id, qT, fT)
	}

	// Manually verify key outputs:
	// mx = xor(ge & !lt, lt) must be all-true (1.0) because a,b are finite so ge == !lt
	for i, bits := range envQ["mx"].Data {
		if bits != fp16True {
			t.Fatalf("mx[%d] = 0x%04x, want 0x3c00", i, bits)
		}
	}
	// ci rows after Where + Cast(int32):
	// (c=0,h=0): [0, -2, 2, 2] -> argmax(last)=3, argmin(first)=1
	// (c=0,h=1): [-5, 3, 3, 3] -> argmax(last)=3, argmin(first)=0
	// (c=1,h=0): [1, 1, 0, 4]  -> argmax(last)=3, argmin(first)=2
	// (c=1,h=1): [-3, 0, -1, 0] -> argmax(last)=3, argmin(first)=0
	wantAmx := mkF64Tensor(t, 1, 2, 2, 1, []float64{3, 3, 3, 3})
	wantAmn := mkF64Tensor(t, 1, 2, 2, 1, []float64{1, 0, 2, 0})
	assertExactTensor(t, "Phase D amx(Q)", gotQ, wantAmx)
	assertExactTensor(t, "Phase D amx(F)", gotF, wantAmx)
	assertExactTensor(t, "Phase D amn(Q)", envQ["amn"], wantAmn)

	// Fail-closed negative graph tests for Phase D ops
	keepFalse := false
	ax4 := 4
	axNeg5 := -5
	badNodes := []struct {
		name string
		node GraphNodeSpec
	}{
		{"equal_1_input", GraphNodeSpec{ID: "bad", Op: "equal", Inputs: []string{"a"}}},
		{"equal_3_inputs", GraphNodeSpec{ID: "bad", Op: "equal", Inputs: []string{"a", "b", "alt"}}},
		{"greater_unknown_in", GraphNodeSpec{ID: "bad", Op: "greater", Inputs: []string{"a", "missing"}}},
		{"and_1_input", GraphNodeSpec{ID: "bad", Op: "and", Inputs: []string{"a"}}},
		{"not_2_inputs", GraphNodeSpec{ID: "bad", Op: "not", Inputs: []string{"a", "b"}}},
		{"where_2_inputs", GraphNodeSpec{ID: "bad", Op: "where", Inputs: []string{"a", "b"}}},
		{"where_4_inputs", GraphNodeSpec{ID: "bad", Op: "where", Inputs: []string{"a", "b", "alt", "a"}}},
		{"argmax_2_inputs", GraphNodeSpec{ID: "bad", Op: "argmax", Inputs: []string{"a", "b"}}},
		{"argmax_keepdims_false", GraphNodeSpec{ID: "bad", Op: "argmax", Inputs: []string{"a"}, KeepDims: &keepFalse}},
		{"argmax_axis_4", GraphNodeSpec{ID: "bad", Op: "argmax", Inputs: []string{"a"}, Axis: &ax4}},
		{"argmin_axis_neg5", GraphNodeSpec{ID: "bad", Op: "argmin", Inputs: []string{"a"}, Axis: &axNeg5}},
		{"argmax_nan_input", GraphNodeSpec{ID: "bad", Op: "argmax", Inputs: []string{"alt"}}},
		{"cast_missing_to", GraphNodeSpec{ID: "bad", Op: "cast", Inputs: []string{"a"}}},
		{"cast_bad_to", GraphNodeSpec{ID: "bad", Op: "cast", Inputs: []string{"a"}, To: "bfloat16"}},
		{"cast_2_inputs", GraphNodeSpec{ID: "bad", Op: "cast", Inputs: []string{"a", "b"}, To: "bool"}},
		{"cast_nonfinite_to_int", GraphNodeSpec{ID: "bad", Op: "cast", Inputs: []string{"alt"}, To: "int32"}},
		{"cast_neg_to_uint8", GraphNodeSpec{ID: "bad", Op: "cast", Inputs: []string{"a"}, To: "uint8"}},
		{"unsupported_op", GraphNodeSpec{ID: "bad", Op: "not_equal", Inputs: []string{"a", "b"}}},
	}
	for _, tc := range badNodes {
		badSpec := GraphSpec{
			Target: "h17",
			Inputs: spec.Inputs,
			Nodes:  []GraphNodeSpec{tc.node},
		}
		if _, _, err := EvalGraphQ1516(badSpec, inps, nil); err == nil {
			t.Fatalf("expected EvalGraphQ1516 error for Phase D %s", tc.name)
		}
		if _, _, err := EvalGraphF64(badSpec, inps, nil); err == nil {
			t.Fatalf("expected EvalGraphF64 error for Phase D %s", tc.name)
		}
	}
}
