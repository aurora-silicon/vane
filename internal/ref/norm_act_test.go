package ref

import (
	"math"
	"testing"

	"github.com/aurora-silicon/vane/internal/fp16"
)

func fp16Slice(vals ...float64) []uint16 {
	out := make([]uint16, len(vals))
	for i, v := range vals {
		out[i] = fp16.FromFloat64(v)
	}
	return out
}

func TestInstanceNormalization(t *testing.T) {
	// Multi-batch (N=2, C=3, H=2, W=3)
	x := mkF64Tensor(t, 2, 3, 2, 3, []float64{
		// n=0, c=0: mean=2.5, var=2.916666...
		0, 1, 2, 3, 4, 5,
		// n=0, c=1: constant plane (zero variance!)
		3, 3, 3, 3, 3, 3,
		// n=0, c=2: negative + positive
		-4, -2, 0, 2, 4, 0,
		// n=1, c=0: symmetric
		-1, 1, -1, 1, -1, 1,
		// n=1, c=1: mixed
		0.5, 1.5, 2.5, -0.5, -1.5, -2.5,
		// n=1, c=2: all zeros (zero variance)
		0, 0, 0, 0, 0, 0,
	})
	scale := fp16Slice(2.0, -0.5, 1.5)
	bias := fp16Slice(0.25, 1.75, -0.5)
	eps := 1e-5

	got, err := InstanceNormalization(x, scale, bias, eps)
	if err != nil {
		t.Fatalf("InstanceNormalization: %v", err)
	}
	if got.N != 2 || got.C != 3 || got.H != 2 || got.W != 3 {
		t.Fatalf("unexpected shape (%d,%d,%d,%d)", got.N, got.C, got.H, got.W)
	}

	// Verify element-by-element against independent float64 formula
	hw := x.H * x.W
	for n := 0; n < x.N; n++ {
		for c := 0; c < x.C; c++ {
			mean := 0.0
			for h := 0; h < x.H; h++ {
				for w := 0; w < x.W; w++ {
					mean += fp16.ToFloat64(x.Data[x.Index(n, c, h, w)])
				}
			}
			mean /= float64(hw)
			variance := 0.0
			for h := 0; h < x.H; h++ {
				for w := 0; w < x.W; w++ {
					d := fp16.ToFloat64(x.Data[x.Index(n, c, h, w)]) - mean
					variance += d * d
				}
			}
			variance /= float64(hw)
			sc := fp16.ToFloat64(scale[c])
			bi := fp16.ToFloat64(bias[c])
			for h := 0; h < x.H; h++ {
				for w := 0; w < x.W; w++ {
					xv := fp16.ToFloat64(x.Data[x.Index(n, c, h, w)])
					want := fp16.FromFloat64(((xv-mean)/math.Sqrt(variance+eps))*sc + bi)
					idx := got.Index(n, c, h, w)
					if got.Data[idx] != want {
						t.Fatalf("InstanceNorm(%d,%d,%d,%d) = 0x%04x (%g), want 0x%04x (%g)",
							n, c, h, w, got.Data[idx], fp16.ToFloat64(got.Data[idx]), want, fp16.ToFloat64(want))
					}
				}
			}
		}
	}

	// Zero-variance planes must equal bias[c] when eps > 0
	for h := 0; h < 2; h++ {
		for w := 0; w < 3; w++ {
			if got.Data[got.Index(0, 1, h, w)] != bias[1] {
				t.Fatalf("zero-var plane (0,1,%d,%d) = 0x%04x, want bias[1]=0x%04x", h, w, got.Data[got.Index(0, 1, h, w)], bias[1])
			}
			if got.Data[got.Index(1, 2, h, w)] != bias[2] {
				t.Fatalf("zero-var plane (1,2,%d,%d) = 0x%04x, want bias[2]=0x%04x", h, w, got.Data[got.Index(1, 2, h, w)], bias[2])
			}
		}
	}

	// 7x7 (hw = 49) constant-plane regression test for exact division (sum / 49.0):
	// In IEEE-754 float64, (49.0 * 1.0) * (1.0 / 49.0) != 1.0 (and likewise for -3.0),
	// so reciprocal multiplication would leave a 1-ULP residual on constant planes.
	const49, _ := NewTensor(1, 2, 7, 7)
	c0Bits := fp16.FromFloat64(1.0)
	c1Bits := fp16.FromFloat64(-3.0)
	for h := 0; h < 7; h++ {
		for w := 0; w < 7; w++ {
			const49.Data[const49.Index(0, 0, h, w)] = c0Bits
			const49.Data[const49.Index(0, 1, h, w)] = c1Bits
		}
	}
	sc49 := fp16Slice(2.5, -1.5)
	bi49 := fp16Slice(0.75, -0.25)
	got49Zero, err := InstanceNormalization(const49, sc49, bi49, 0.0)
	if err != nil {
		t.Fatalf("InstanceNormalization 7x7 eps=0: %v", err)
	}
	for i, bits := range got49Zero.Data {
		if !fp16.IsNaN(bits) {
			t.Fatalf("InstanceNorm 7x7 constant eps=0 [%d] = 0x%04x, want NaN (exact zero variance)", i, bits)
		}
	}
	got49Tiny, err := InstanceNormalization(const49, sc49, bi49, 1e-35)
	if err != nil {
		t.Fatalf("InstanceNormalization 7x7 eps=1e-35: %v", err)
	}
	for c := 0; c < 2; c++ {
		for h := 0; h < 7; h++ {
			for w := 0; w < 7; w++ {
				if gotBits := got49Tiny.Data[got49Tiny.Index(0, c, h, w)]; gotBits != bi49[c] {
					t.Fatalf("InstanceNorm 7x7 constant eps=1e-35 (c=%d,%d,%d) = 0x%04x, want exact bias 0x%04x",
						c, h, w, gotBits, bi49[c])
				}
			}
		}
	}

	// NaN and ±Inf input elements propagate to NaN in their own plane without contaminating other planes
	specIn := mkBitsTensor(t, 1, 4, 1, 2, []uint16{
		fp16.QuietNaN, fp16.FromFloat64(1.0), // c=0: NaN
		fp16.PosInf, fp16.FromFloat64(1.0), // c=1: +Inf
		fp16.NegInf, fp16.FromFloat64(1.0), // c=2: -Inf
		fp16.FromFloat64(-1.0), fp16.FromFloat64(1.0), // c=3: clean finite
	})
	gotSpec, err := InstanceNormalization(specIn, fp16Slice(1, 1, 1, 1), fp16Slice(0, 0, 0, 0), 0.0)
	if err != nil {
		t.Fatalf("InstanceNormalization specials: %v", err)
	}
	for c := 0; c < 3; c++ {
		for w := 0; w < 2; w++ {
			if !fp16.IsNaN(gotSpec.Data[gotSpec.Index(0, c, 0, w)]) {
				t.Fatalf("InstanceNorm special plane c=%d w=%d = 0x%04x, want NaN", c, w, gotSpec.Data[gotSpec.Index(0, c, 0, w)])
			}
		}
	}
	if gotSpec.Data[gotSpec.Index(0, 3, 0, 0)] != fp16.FromFloat64(-1.0) ||
		gotSpec.Data[gotSpec.Index(0, 3, 0, 1)] != fp16.FromFloat64(1.0) {
		t.Fatalf("InstanceNorm clean plane c=3 contaminated by NaN/Inf siblings")
	}

	// eps = 0 with non-zero variance (1, 1, 1, 2): [-1, 1] -> mean=0, var=1 -> [-1, 1]
	exact, err := InstanceNormalization(mkF64Tensor(t, 1, 1, 1, 2, []float64{-1, 1}), fp16Slice(1), fp16Slice(0), 0.0)
	if err != nil {
		t.Fatalf("InstanceNormalization eps=0: %v", err)
	}
	assertExactTensor(t, "InstanceNorm eps=0", exact, mkF64Tensor(t, 1, 1, 1, 2, []float64{-1, 1}))

	// 1x1 spatial plane with eps > 0 yields bias; with eps = 0 yields NaN
	single := mkF64Tensor(t, 1, 2, 1, 1, []float64{5.0, -3.0})
	gotSingle, err := InstanceNormalization(single, fp16Slice(2.0, 3.0), fp16Slice(0.5, -1.5), 1e-4)
	if err != nil {
		t.Fatalf("InstanceNormalization 1x1: %v", err)
	}
	assertExactTensor(t, "InstanceNorm 1x1", gotSingle, mkF64Tensor(t, 1, 2, 1, 1, []float64{0.5, -1.5}))

	gotZeroDiv, err := InstanceNormalization(single, fp16Slice(1.0, 1.0), fp16Slice(0.0, 0.0), 0.0)
	if err != nil {
		t.Fatalf("InstanceNormalization 1x1 eps=0: %v", err)
	}
	if !fp16.IsNaN(gotZeroDiv.Data[0]) || !fp16.IsNaN(gotZeroDiv.Data[1]) {
		t.Fatalf("expected NaN for zero-var with eps=0, got 0x%04x 0x%04x", gotZeroDiv.Data[0], gotZeroDiv.Data[1])
	}

	// Fail-closed error checks
	if _, err := InstanceNormalization(Tensor{N: 1, C: 1, H: 1, W: 1}, fp16Slice(1), fp16Slice(0), 1e-5); err == nil {
		t.Fatalf("expected error on invalid tensor")
	}
	if _, err := InstanceNormalization(x, fp16Slice(1, 1), bias, 1e-5); err == nil {
		t.Fatalf("expected error on scale len != C")
	}
	if _, err := InstanceNormalization(x, scale, fp16Slice(0, 0), 1e-5); err == nil {
		t.Fatalf("expected error on bias len != C")
	}
	for _, badEps := range []float64{-1e-5, -1.0, math.NaN(), math.Inf(1), math.Inf(-1)} {
		if _, err := InstanceNormalization(x, scale, bias, badEps); err == nil {
			t.Fatalf("expected error for eps=%v", badEps)
		}
	}
}

func TestGroupNormalization(t *testing.T) {
	// (N=2, C=4, H=2, W=2), numGroups=2 -> 2 channels per group, 8 elements per group
	x := mkF64Tensor(t, 2, 4, 2, 2, []float64{
		// n=0, g=0 (c=0,1): values [0..7]
		0, 1, 2, 3,
		4, 5, 6, 7,
		// n=0, g=1 (c=2,3): constant 2.0 (zero variance)
		2, 2, 2, 2,
		2, 2, 2, 2,
		// n=1, g=0 (c=0,1)
		-2, -1, 0, 1,
		2, 1, 0, -1,
		// n=1, g=1 (c=2,3)
		1, 3, -1, -3,
		2, -2, 4, -4,
	})
	eps := 1e-5

	// 1. Opset 21: per-channel scale/bias (len == C == 4)
	chScale := fp16Slice(1.0, 2.0, -0.5, 3.0)
	chBias := fp16Slice(0.5, -0.5, 1.25, -1.25)
	got21, err := GroupNormalization(x, chScale, chBias, 2, eps)
	if err != nil {
		t.Fatalf("GroupNormalization opset 21: %v", err)
	}
	for n := 0; n < 2; n++ {
		for g := 0; g < 2; g++ {
			mean := 0.0
			for c := g * 2; c < (g+1)*2; c++ {
				for h := 0; h < 2; h++ {
					for w := 0; w < 2; w++ {
						mean += fp16.ToFloat64(x.Data[x.Index(n, c, h, w)])
					}
				}
			}
			mean /= 8.0
			variance := 0.0
			for c := g * 2; c < (g+1)*2; c++ {
				for h := 0; h < 2; h++ {
					for w := 0; w < 2; w++ {
						d := fp16.ToFloat64(x.Data[x.Index(n, c, h, w)]) - mean
						variance += d * d
					}
				}
			}
			variance /= 8.0
			for c := g * 2; c < (g+1)*2; c++ {
				sc := fp16.ToFloat64(chScale[c])
				bi := fp16.ToFloat64(chBias[c])
				for h := 0; h < 2; h++ {
					for w := 0; w < 2; w++ {
						xv := fp16.ToFloat64(x.Data[x.Index(n, c, h, w)])
						want := fp16.FromFloat64(((xv-mean)/math.Sqrt(variance+eps))*sc + bi)
						if got21.Data[got21.Index(n, c, h, w)] != want {
							t.Fatalf("GN21(%d,%d,%d,%d) = 0x%04x, want 0x%04x", n, c, h, w, got21.Data[got21.Index(n, c, h, w)], want)
						}
					}
				}
			}
		}
	}
	// Zero-variance group (n=0, g=1) must get per-channel bias[2] and bias[3]
	if got21.Data[got21.Index(0, 2, 0, 0)] != chBias[2] || got21.Data[got21.Index(0, 3, 1, 1)] != chBias[3] {
		t.Fatalf("GN21 zero-variance group per-channel bias mismatch")
	}

	// 2. Opset 18: per-group scale/bias (len == numGroups == 2)
	gScale := fp16Slice(1.5, -2.0)
	gBias := fp16Slice(0.25, 0.75)
	got18, err := GroupNormalization(x, gScale, gBias, 2, eps)
	if err != nil {
		t.Fatalf("GroupNormalization opset 18: %v", err)
	}
	// Expanding per-group scale/bias to per-channel must produce bit-identical results
	expandedScale := []uint16{gScale[0], gScale[0], gScale[1], gScale[1]}
	expandedBias := []uint16{gBias[0], gBias[0], gBias[1], gBias[1]}
	got18Expanded, err := GroupNormalization(x, expandedScale, expandedBias, 2, eps)
	if err != nil {
		t.Fatalf("GroupNormalization opset 18 expanded: %v", err)
	}
	assertExactTensor(t, "GN opset 18 vs expanded opset 21", got18, got18Expanded)

	// 3. numGroups == C must be bit-identical to InstanceNormalization
	gotGNInst, err := GroupNormalization(x, chScale, chBias, x.C, eps)
	if err != nil {
		t.Fatalf("GroupNormalization numGroups=C: %v", err)
	}
	gotInst, err := InstanceNormalization(x, chScale, chBias, eps)
	if err != nil {
		t.Fatalf("InstanceNormalization: %v", err)
	}
	assertExactTensor(t, "GN(G=C) == InstanceNorm", gotGNInst, gotInst)

	// 4. numGroups == 1 (LayerNorm over C,H,W) with both len==1 and len==C
	gn1PerGroup, err := GroupNormalization(x, fp16Slice(2.0), fp16Slice(-0.5), 1, eps)
	if err != nil {
		t.Fatalf("GroupNormalization numGroups=1 per-group: %v", err)
	}
	gn1PerChan, err := GroupNormalization(x, fp16Slice(2.0, 2.0, 2.0, 2.0), fp16Slice(-0.5, -0.5, -0.5, -0.5), 1, eps)
	if err != nil {
		t.Fatalf("GroupNormalization numGroups=1 per-channel: %v", err)
	}
	assertExactTensor(t, "GN(G=1) per-group == per-channel", gn1PerGroup, gn1PerChan)

	// 5. 7x7 (hw = 49) constant-plane regression tests for exact division (sum / groupElems):
	// In IEEE-754 float64, (49.0 * 1.0) * (1.0 / 49.0) != 1.0 (and likewise for 98 and -3.0).
	// Test both groupElems=49 (C=4, G=4) and groupElems=98 (C=4, G=2) with eps=0 and eps=1e-35.
	const49, _ := NewTensor(1, 4, 7, 7)
	g0Bits := fp16.FromFloat64(1.0)
	g1Bits := fp16.FromFloat64(-3.0)
	for c := 0; c < 4; c++ {
		bits := g0Bits
		if c >= 2 {
			bits = g1Bits
		}
		for h := 0; h < 7; h++ {
			for w := 0; w < 7; w++ {
				const49.Data[const49.Index(0, c, h, w)] = bits
			}
		}
	}
	for _, ng := range []int{2, 4} {
		gotZero, err := GroupNormalization(const49, chScale, chBias, ng, 0.0)
		if err != nil {
			t.Fatalf("GroupNormalization 7x7 G=%d eps=0: %v", ng, err)
		}
		for i, bits := range gotZero.Data {
			if !fp16.IsNaN(bits) {
				t.Fatalf("GN 7x7 G=%d constant eps=0 [%d] = 0x%04x, want NaN", ng, i, bits)
			}
		}
		gotTiny, err := GroupNormalization(const49, chScale, chBias, ng, 1e-35)
		if err != nil {
			t.Fatalf("GroupNormalization 7x7 G=%d eps=1e-35: %v", ng, err)
		}
		for c := 0; c < 4; c++ {
			for h := 0; h < 7; h++ {
				for w := 0; w < 7; w++ {
					if gotBits := gotTiny.Data[gotTiny.Index(0, c, h, w)]; gotBits != chBias[c] {
						t.Fatalf("GN 7x7 G=%d constant eps=1e-35 (c=%d,%d,%d) = 0x%04x, want exact bias 0x%04x",
							ng, c, h, w, gotBits, chBias[c])
					}
				}
			}
		}
	}

	// 6. NaN and ±Inf input elements propagate to NaN within their group without contaminating other groups
	specIn := mkBitsTensor(t, 1, 4, 1, 2, []uint16{
		// g=0 (c=0,1): contains NaN in c=0
		fp16.QuietNaN, fp16.FromFloat64(1.0),
		fp16.FromFloat64(2.0), fp16.FromFloat64(3.0),
		// g=1 (c=2,3): clean finite [-1, 1, -1, 1]
		fp16.FromFloat64(-1.0), fp16.FromFloat64(1.0),
		fp16.FromFloat64(-1.0), fp16.FromFloat64(1.0),
	})
	gotSpecNaN, err := GroupNormalization(specIn, fp16Slice(1, 1), fp16Slice(0, 0), 2, 0.0)
	if err != nil {
		t.Fatalf("GroupNormalization NaN group: %v", err)
	}
	for c := 0; c < 2; c++ {
		for w := 0; w < 2; w++ {
			if !fp16.IsNaN(gotSpecNaN.Data[gotSpecNaN.Index(0, c, 0, w)]) {
				t.Fatalf("GN NaN group (c=%d,w=%d) = 0x%04x, want NaN", c, w, gotSpecNaN.Data[gotSpecNaN.Index(0, c, 0, w)])
			}
		}
	}
	if gotSpecNaN.Data[gotSpecNaN.Index(0, 2, 0, 0)] != fp16.FromFloat64(-1.0) ||
		gotSpecNaN.Data[gotSpecNaN.Index(0, 3, 0, 1)] != fp16.FromFloat64(1.0) {
		t.Fatalf("GN clean group g=1 contaminated by NaN in g=0")
	}

	specInf := mkBitsTensor(t, 1, 4, 1, 2, []uint16{
		// g=0 (c=0,1): +Inf and -Inf
		fp16.PosInf, fp16.FromFloat64(1.0),
		fp16.FromFloat64(2.0), fp16.FromFloat64(3.0),
		// g=1 (c=2,3): -Inf
		fp16.NegInf, fp16.FromFloat64(1.0),
		fp16.FromFloat64(2.0), fp16.FromFloat64(3.0),
	})
	gotSpecInf, err := GroupNormalization(specInf, fp16Slice(1, 1), fp16Slice(0, 0), 2, 1e-5)
	if err != nil {
		t.Fatalf("GroupNormalization ±Inf groups: %v", err)
	}
	for i, bits := range gotSpecInf.Data {
		if !fp16.IsNaN(bits) {
			t.Fatalf("GN ±Inf group [%d] = 0x%04x, want NaN", i, bits)
		}
	}

	// 7. Fail-closed errors
	if _, err := GroupNormalization(Tensor{N: 1, C: 4, H: 1, W: 1}, chScale, chBias, 2, eps); err == nil {
		t.Fatalf("expected error on invalid tensor")
	}
	if _, err := GroupNormalization(x, chScale, chBias, 0, eps); err == nil {
		t.Fatalf("expected error on numGroups=0")
	}
	if _, err := GroupNormalization(x, chScale, chBias, -2, eps); err == nil {
		t.Fatalf("expected error on negative numGroups")
	}
	if _, err := GroupNormalization(x, chScale, chBias, 3, eps); err == nil {
		t.Fatalf("expected error on C not divisible by numGroups")
	}
	// Mismatched lengths (opset 21 scale + opset 18 bias) MUST fail closed
	if _, err := GroupNormalization(x, chScale, gBias, 2, eps); err == nil {
		t.Fatalf("expected error on mismatched len(scale)==C and len(bias)==numGroups")
	}
	// Length neither C nor numGroups MUST fail closed
	if _, err := GroupNormalization(x, fp16Slice(1, 1, 1), fp16Slice(0, 0, 0), 2, eps); err == nil {
		t.Fatalf("expected error on scale/bias length 3 (neither C=4 nor numGroups=2)")
	}
	for _, badEps := range []float64{-1e-6, math.NaN(), math.Inf(1), math.Inf(-1)} {
		if _, err := GroupNormalization(x, chScale, chBias, 2, badEps); err == nil {
			t.Fatalf("expected error on bad eps=%v", badEps)
		}
	}
}

func TestGlobalMaxPool(t *testing.T) {
	// Normal values, all-negative, -Inf, +Inf
	x := mkBitsTensor(t, 2, 3, 2, 3, []uint16{
		// n=0, c=0: max is 5.5
		fp16.FromFloat64(-2), fp16.FromFloat64(5.5), fp16.FromFloat64(1),
		fp16.FromFloat64(3), fp16.FromFloat64(-10), fp16.FromFloat64(5.5),
		// n=0, c=1: all negative, max is -0.25
		fp16.FromFloat64(-8), fp16.FromFloat64(-4), fp16.FromFloat64(-0.25),
		fp16.FromFloat64(-1), fp16.FromFloat64(-2), fp16.FromFloat64(-0.5),
		// n=0, c=2: all -Inf
		fp16.NegInf, fp16.NegInf, fp16.NegInf,
		fp16.NegInf, fp16.NegInf, fp16.NegInf,
		// n=1, c=0: contains +Inf
		fp16.FromFloat64(100), fp16.PosInf, fp16.FromFloat64(-100),
		fp16.FromFloat64(0), fp16.FromFloat64(1), fp16.FromFloat64(2),
		// n=1, c=1: NaN in first position
		fp16.QuietNaN, fp16.FromFloat64(1), fp16.FromFloat64(10),
		fp16.FromFloat64(2), fp16.FromFloat64(3), fp16.FromFloat64(4),
		// n=1, c=2: NaN in middle position
		fp16.FromFloat64(1), fp16.FromFloat64(10), fp16.QuietNaN,
		fp16.FromFloat64(20), fp16.FromFloat64(30), fp16.FromFloat64(40),
	})

	got, err := GlobalMaxPool(x)
	if err != nil {
		t.Fatalf("GlobalMaxPool: %v", err)
	}
	if got.N != 2 || got.C != 3 || got.H != 1 || got.W != 1 {
		t.Fatalf("unexpected GlobalMaxPool shape (%d,%d,%d,%d)", got.N, got.C, got.H, got.W)
	}

	// Must match EvalReduce max over HW identically (including NaN handling)
	wantReduce, err := EvalReduce(x, ReduceSpec{Op: "max", ReduceH: true, ReduceW: true})
	if err != nil {
		t.Fatalf("EvalReduce max HW: %v", err)
	}
	assertExactTensor(t, "GlobalMaxPool vs EvalReduce(max, hw)", got, wantReduce)

	// Explicitly check NaN positions and unaffected finite planes
	if got.Data[got.Index(0, 0, 0, 0)] != fp16.FromFloat64(5.5) ||
		got.Data[got.Index(0, 1, 0, 0)] != fp16.FromFloat64(-0.25) ||
		got.Data[got.Index(0, 2, 0, 0)] != fp16.NegInf ||
		got.Data[got.Index(1, 0, 0, 0)] != fp16.PosInf ||
		!fp16.IsNaN(got.Data[got.Index(1, 1, 0, 0)]) ||
		!fp16.IsNaN(got.Data[got.Index(1, 2, 0, 0)]) {
		t.Fatalf("GlobalMaxPool spot-check failed: %v", got.Data)
	}

	// NaN in last position also yields NaN
	nanLast := mkBitsTensor(t, 1, 1, 2, 2, []uint16{
		fp16.FromFloat64(1), fp16.FromFloat64(2), fp16.FromFloat64(3), fp16.QuietNaN,
	})
	gotNL, err := GlobalMaxPool(nanLast)
	if err != nil {
		t.Fatalf("GlobalMaxPool nanLast: %v", err)
	}
	if !fp16.IsNaN(gotNL.Data[0]) {
		t.Fatalf("expected NaN when NaN is last element, got 0x%04x", gotNL.Data[0])
	}

	// Fail-closed on invalid tensor
	if _, err := GlobalMaxPool(Tensor{N: 1, C: 1, H: 1, W: 1}); err == nil {
		t.Fatalf("expected error on invalid tensor")
	}
}

func TestLogSoftmax(t *testing.T) {
	// 1. All 4 axes (positive 0..3 and negative -4..-1 equivalence)
	x := mkF64Tensor(t, 2, 3, 2, 4, []float64{
		1, 2, 3, 4, -1, 0, 1, 2,
		0.5, -0.5, 1.5, -1.5, 2, 2, 2, 2,
		-3, -2, -1, 0, 4, 3, 2, 1,
		0, 1, 0, 1, -2, 3, -4, 5,
		1, -1, 2, -2, 0.25, 0.5, 0.75, 1.0,
		-1, -1, -1, -1, 3, 1, 4, 1,
	})
	for _, ax := range []int{0, 1, 2, 3} {
		pos, err := LogSoftmax(x, ax)
		if err != nil {
			t.Fatalf("LogSoftmax axis=%d: %v", ax, err)
		}
		neg, err := LogSoftmax(x, ax-4)
		if err != nil {
			t.Fatalf("LogSoftmax axis=%d: %v", ax-4, err)
		}
		assertExactTensor(t, "LogSoftmax pos vs neg axis", pos, neg)

		// Verify exp(y) sums to ~1 along axis and every output <= 0
		inShape := [4]int{x.N, x.C, x.H, x.W}
		outer := inShape
		outer[ax] = 1
		for on := 0; on < outer[0]; on++ {
			for oc := 0; oc < outer[1]; oc++ {
				for oh := 0; oh < outer[2]; oh++ {
					for ow := 0; ow < outer[3]; ow++ {
						sumProb := 0.0
						idx := [4]int{on, oc, oh, ow}
						for k := 0; k < inShape[ax]; k++ {
							idx[ax] = k
							v := fp16.ToFloat64(pos.Data[pos.Index(idx[0], idx[1], idx[2], idx[3])])
							if v > 0 {
								t.Fatalf("LogSoftmax axis=%d output %g > 0", ax, v)
							}
							sumProb += math.Exp(v)
						}
						if math.Abs(sumProb-1.0) > 1e-2 {
							t.Fatalf("LogSoftmax axis=%d sum(exp(y))=%g not near 1.0", ax, sumProb)
						}
					}
				}
			}
		}
	}

	// 2. Singleton axis yields exact 0.0
	singleton, err := LogSoftmax(mkF64Tensor(t, 1, 3, 1, 2, []float64{-10, 0, 5, 100, -100, 1}), 2)
	if err != nil {
		t.Fatalf("LogSoftmax singleton: %v", err)
	}
	for i, bits := range singleton.Data {
		if bits != fp16.PosZero {
			t.Fatalf("LogSoftmax singleton[%d] = 0x%04x, want 0x0000", i, bits)
		}
	}

	// 3. Numerical stability at extreme FP16 magnitudes (+65504 and -65504)
	large := mkF64Tensor(t, 1, 1, 1, 3, []float64{65504, 65504, 65504})
	gotLarge, err := LogSoftmax(large, -1)
	if err != nil {
		t.Fatalf("LogSoftmax large: %v", err)
	}
	wantLogThird := fp16.FromFloat64(-math.Log(3.0))
	for i, bits := range gotLarge.Data {
		if bits != wantLogThird {
			t.Fatalf("LogSoftmax large[%d] = 0x%04x, want 0x%04x (-ln 3)", i, bits, wantLogThird)
		}
	}
	small := mkF64Tensor(t, 1, 1, 1, 2, []float64{-65504, -65504})
	gotSmall, err := LogSoftmax(small, -1)
	if err != nil {
		t.Fatalf("LogSoftmax small: %v", err)
	}
	wantLogHalf := fp16.FromFloat64(-math.Log(2.0))
	for i, bits := range gotSmall.Data {
		if bits != wantLogHalf {
			t.Fatalf("LogSoftmax small[%d] = 0x%04x, want 0x%04x (-ln 2)", i, bits, wantLogHalf)
		}
	}

	// 4. Special slices: -Inf alongside finite, isolated NaN, all -Inf, and +Inf (none contaminating other slices)
	spec := mkBitsTensor(t, 1, 1, 4, 3, []uint16{
		fp16.NegInf, fp16.FromFloat64(0), fp16.FromFloat64(0), // row 0: [-Inf, -ln2, -ln2]
		fp16.FromFloat64(1), fp16.QuietNaN, fp16.FromFloat64(2), // row 1: all NaN
		fp16.NegInf, fp16.NegInf, fp16.NegInf, // row 2: all -Inf -> all NaN
		fp16.FromFloat64(0), fp16.PosInf, fp16.FromFloat64(1), // row 3: +Inf -> all NaN
	})
	gotSpec, err := LogSoftmax(spec, 3)
	if err != nil {
		t.Fatalf("LogSoftmax specials: %v", err)
	}
	if gotSpec.Data[0] != fp16.NegInf || gotSpec.Data[1] != wantLogHalf || gotSpec.Data[2] != wantLogHalf {
		t.Fatalf("LogSoftmax -Inf+finite row got [0x%04x, 0x%04x, 0x%04x]", gotSpec.Data[0], gotSpec.Data[1], gotSpec.Data[2])
	}
	for row := 1; row <= 3; row++ {
		for w := 0; w < 3; w++ {
			if bits := gotSpec.Data[gotSpec.Index(0, 0, row, w)]; !fp16.IsNaN(bits) {
				t.Fatalf("LogSoftmax special row %d col %d = 0x%04x, want NaN", row, w, bits)
			}
		}
	}

	// 5. Fail-closed errors
	for _, badAx := range []int{-5, 4, 100} {
		if _, err := LogSoftmax(x, badAx); err == nil {
			t.Fatalf("expected error for axis=%d", badAx)
		}
	}
	if _, err := LogSoftmax(Tensor{N: 1, C: 1, H: 1, W: 1}, 0); err == nil {
		t.Fatalf("expected error for invalid tensor")
	}
}

func TestHardSwishMishSoftsign(t *testing.T) {
	// HardSwish (including ±Inf, -0.0, +0.0, NaN)
	hsIn := mkBitsTensor(t, 1, 1, 2, 6, []uint16{
		fp16.FromFloat64(-10),
		fp16.FromFloat64(-3),
		fp16.FromFloat64(-1.5),
		fp16.NegZero,
		fp16.PosZero,
		fp16.FromFloat64(1.5),
		fp16.FromFloat64(3),
		fp16.FromFloat64(10),
		fp16.PosInf,
		fp16.NegInf,
		fp16.QuietNaN,
		fp16.FromFloat64(2.0),
	})
	hsGot, err := HardSwish(hsIn)
	if err != nil {
		t.Fatalf("HardSwish: %v", err)
	}
	hsWant := []float64{
		0,           // -10 * 0
		0,           // -3 * 0
		-1.5 * 0.25, // -1.5 * (-1.5/6 + 0.5)
		0,           // -0.0 * 0.5 = -0.0
		0,           // +0.0 * 0.5 = +0.0
		1.5 * 0.75,
		3,
		10,
		math.Inf(1),
		math.NaN(), // -Inf * 0.0 = NaN
		math.NaN(),
		2.0 * (2.0/6.0 + 0.5),
	}
	for i, w := range hsWant {
		gotBits := hsGot.Data[i]
		if math.IsNaN(w) {
			if !fp16.IsNaN(gotBits) {
				t.Fatalf("HardSwish[%d] = 0x%04x, want NaN", i, gotBits)
			}
			continue
		}
		if w == 0 {
			if fp16.ToFloat64(gotBits) != 0 {
				t.Fatalf("HardSwish[%d] = %g, want 0", i, fp16.ToFloat64(gotBits))
			}
			continue
		}
		wantBits := fp16.FromFloat64(w)
		if gotBits != wantBits {
			t.Fatalf("HardSwish[%d] = 0x%04x (%g), want 0x%04x (%g)", i, gotBits, fp16.ToFloat64(gotBits), wantBits, fp16.ToFloat64(wantBits))
		}
	}
	if hsGot.Data[3] != fp16.NegZero || hsGot.Data[4] != fp16.PosZero {
		t.Fatalf("HardSwish signed zero mismatch: got 0x%04x, 0x%04x", hsGot.Data[3], hsGot.Data[4])
	}

	// Mish (including large positive x > 20 stability, ±Inf, -0.0, +0.0, NaN)
	mishIn := mkBitsTensor(t, 1, 1, 2, 6, []uint16{
		fp16.FromFloat64(-50),
		fp16.FromFloat64(-2),
		fp16.NegZero,
		fp16.PosZero,
		fp16.FromFloat64(1),
		fp16.FromFloat64(5),
		fp16.FromFloat64(25),
		fp16.FromFloat64(1000),
		fp16.FromFloat64(65504),
		fp16.PosInf,
		fp16.NegInf,
		fp16.QuietNaN,
	})
	mishGot, err := Mish(mishIn)
	if err != nil {
		t.Fatalf("Mish: %v", err)
	}
	for i, h := range mishIn.Data {
		v := fp16.ToFloat64(h)
		if math.IsNaN(v) || math.IsInf(v, -1) {
			if !fp16.IsNaN(mishGot.Data[i]) {
				t.Fatalf("Mish(%g) = 0x%04x, want NaN", v, mishGot.Data[i])
			}
			continue
		}
		var sp float64
		if v > 20 {
			sp = v
		} else {
			sp = math.Log1p(math.Exp(v))
		}
		want := fp16.FromFloat64(v * math.Tanh(sp))
		if mishGot.Data[i] != want {
			t.Fatalf("Mish(%g) = 0x%04x (%g), want 0x%04x (%g)", v, mishGot.Data[i], fp16.ToFloat64(mishGot.Data[i]), want, fp16.ToFloat64(want))
		}
	}
	// Verify signed zeros, large finite values, and +Inf explicitly
	if mishGot.Data[2] != fp16.NegZero || mishGot.Data[3] != fp16.PosZero {
		t.Fatalf("Mish signed zero mismatch: got 0x%04x, 0x%04x", mishGot.Data[2], mishGot.Data[3])
	}
	if mishGot.Data[7] != fp16.FromFloat64(1000) || mishGot.Data[8] != fp16.FromFloat64(65504) || mishGot.Data[9] != fp16.PosInf {
		t.Fatalf("Mish large/+Inf mismatch: got 0x%04x, 0x%04x, 0x%04x", mishGot.Data[7], mishGot.Data[8], mishGot.Data[9])
	}

	// Softsign (including ±Inf, -0.0, +0.0, NaN)
	ssIn := mkBitsTensor(t, 1, 1, 2, 5, []uint16{
		fp16.FromFloat64(-3),
		fp16.FromFloat64(-1),
		fp16.NegZero,
		fp16.PosZero,
		fp16.FromFloat64(1),
		fp16.FromFloat64(3),
		fp16.FromFloat64(1000),
		fp16.PosInf,
		fp16.NegInf,
		fp16.QuietNaN,
	})
	ssGot, err := Softsign(ssIn)
	if err != nil {
		t.Fatalf("Softsign: %v", err)
	}
	ssWant := []uint16{
		fp16.FromFloat64(-0.75),
		fp16.FromFloat64(-0.5),
		fp16.NegZero,
		fp16.PosZero,
		fp16.FromFloat64(0.5),
		fp16.FromFloat64(0.75),
		fp16.FromFloat64(1000.0 / 1001.0),
	}
	for i, want := range ssWant {
		if ssGot.Data[i] != want {
			t.Fatalf("Softsign[%d] = 0x%04x, want 0x%04x", i, ssGot.Data[i], want)
		}
	}
	for i := 7; i < 10; i++ {
		if !fp16.IsNaN(ssGot.Data[i]) {
			t.Fatalf("Softsign[%d] (+Inf/-Inf/NaN) = 0x%04x, want NaN", i, ssGot.Data[i])
		}
	}

	// Fail-closed invalid tensors
	bad := Tensor{N: 1, C: 1, H: 1, W: 1}
	if _, err := HardSwish(bad); err == nil {
		t.Fatalf("expected HardSwish invalid tensor error")
	}
	if _, err := Mish(bad); err == nil {
		t.Fatalf("expected Mish invalid tensor error")
	}
	if _, err := Softsign(bad); err == nil {
		t.Fatalf("expected Softsign invalid tensor error")
	}
}

func TestPRelu(t *testing.T) {
	// 1. Per-channel broadcast: x=(2,3,2,2), slope=(1,3,1,1)
	x := mkF64Tensor(t, 2, 3, 2, 2, []float64{
		-2, 0, 1, -4,
		-1, 3, -0.5, 2,
		0.5, -3, 4, -1,
		1, -2, 3, -4,
		-2, -2, 2, 2,
		-8, 8, -4, 4,
	})
	slope := mkF64Tensor(t, 1, 3, 1, 1, []float64{0.25, 0.5, -0.125})
	got, err := PRelu(x, slope)
	if err != nil {
		t.Fatalf("PRelu per-channel: %v", err)
	}
	if got.N != 2 || got.C != 3 || got.H != 2 || got.W != 2 {
		t.Fatalf("unexpected shape (%d,%d,%d,%d)", got.N, got.C, got.H, got.W)
	}
	for n := 0; n < 2; n++ {
		for c := 0; c < 3; c++ {
			sv := fp16.ToFloat64(slope.Data[c])
			for h := 0; h < 2; h++ {
				for w := 0; w < 2; w++ {
					xv := fp16.ToFloat64(x.Data[x.Index(n, c, h, w)])
					y := xv
					if xv < 0 {
						y = xv * sv
					}
					want := fp16.FromFloat64(y)
					if got.Data[got.Index(n, c, h, w)] != want {
						t.Fatalf("PRelu(%d,%d,%d,%d) = 0x%04x, want 0x%04x", n, c, h, w, got.Data[got.Index(n, c, h, w)], want)
					}
				}
			}
		}
	}

	// 2. Full 4D NumPy broadcast: x=(2,1,2,1), slope=(1,2,1,2) -> (2,2,2,2)
	x4 := mkF64Tensor(t, 2, 1, 2, 1, []float64{-2, 3, -4, 5})
	s4 := mkF64Tensor(t, 1, 2, 1, 2, []float64{0.5, 0.25, -1.0, 2.0})
	got4, err := PRelu(x4, s4)
	if err != nil {
		t.Fatalf("PRelu 4D broadcast: %v", err)
	}
	if got4.N != 2 || got4.C != 2 || got4.H != 2 || got4.W != 2 {
		t.Fatalf("unexpected 4D broadcast shape (%d,%d,%d,%d)", got4.N, got4.C, got4.H, got4.W)
	}
	// Check n=0,c=0,h=0,w=1: -2 * 0.25 = -0.5; n=0,c=1,h=1,w=0: 3 (positive unchanged)
	if got4.Data[got4.Index(0, 0, 0, 1)] != fp16.FromFloat64(-0.5) ||
		got4.Data[got4.Index(0, 1, 1, 0)] != fp16.FromFloat64(3.0) {
		t.Fatalf("PRelu 4D spot-check failed")
	}

	// 3. NaN / -0.0 semantics: positive x unaffected by NaN slope; negative x gets NaN; NaN x stays NaN
	xSpec := mkBitsTensor(t, 1, 1, 1, 4, []uint16{
		fp16.FromFloat64(2.0),
		fp16.NegZero,
		fp16.FromFloat64(-2.0),
		fp16.QuietNaN,
	})
	sNan := mkBitsTensor(t, 1, 1, 1, 1, []uint16{fp16.QuietNaN})
	gotSpec, err := PRelu(xSpec, sNan)
	if err != nil {
		t.Fatalf("PRelu specials: %v", err)
	}
	if gotSpec.Data[0] != fp16.FromFloat64(2.0) {
		t.Fatalf("PRelu(+2, NaN) = 0x%04x, want +2.0", gotSpec.Data[0])
	}
	if gotSpec.Data[1] != fp16.NegZero {
		t.Fatalf("PRelu(-0.0, NaN) = 0x%04x, want -0.0", gotSpec.Data[1])
	}
	if !fp16.IsNaN(gotSpec.Data[2]) || !fp16.IsNaN(gotSpec.Data[3]) {
		t.Fatalf("PRelu(-2/NaN, NaN) must be NaN, got 0x%04x 0x%04x", gotSpec.Data[2], gotSpec.Data[3])
	}

	// 4. Fail-closed errors
	badSlope, _ := NewTensor(1, 2, 1, 1)
	if _, err := PRelu(x, badSlope); err == nil {
		t.Fatalf("expected error on incompatible broadcast (C=3 vs C=2)")
	}
	if _, err := PRelu(Tensor{N: 1, C: 1, H: 1, W: 1}, slope); err == nil {
		t.Fatalf("expected error on invalid x")
	}
	if _, err := PRelu(x, Tensor{N: 1, C: 1, H: 1, W: 1}); err == nil {
		t.Fatalf("expected error on invalid slope")
	}
}

func TestSeluCeluShrink(t *testing.T) {
	// 1. Selu with ONNX defaults and extreme parameters
	in := mkBitsTensor(t, 1, 1, 1, 6, []uint16{
		fp16.FromFloat64(-2.0),
		fp16.FromFloat64(-0.5),
		fp16.PosZero,
		fp16.FromFloat64(0.5),
		fp16.FromFloat64(3.0),
		fp16.QuietNaN,
	})
	seluGot, err := Selu(in, DefaultSeluAlpha, DefaultSeluGamma)
	if err != nil {
		t.Fatalf("Selu default: %v", err)
	}
	for i, h := range in.Data {
		v := fp16.ToFloat64(h)
		if math.IsNaN(v) {
			if !fp16.IsNaN(seluGot.Data[i]) {
				t.Fatalf("Selu(NaN) = 0x%04x, want NaN", seluGot.Data[i])
			}
			continue
		}
		var y float64
		if v > 0 {
			y = DefaultSeluGamma * v
		} else {
			y = DefaultSeluGamma * (DefaultSeluAlpha * math.Expm1(v))
		}
		want := fp16.FromFloat64(y)
		if seluGot.Data[i] != want {
			t.Fatalf("Selu(%g) = 0x%04x, want 0x%04x", v, seluGot.Data[i], want)
		}
	}
	// Extreme parameters: gamma * alpha would overflow to +Inf, so gamma * (alpha * Expm1(0)) must stay 0.0 (not NaN)
	seluExt, err := Selu(mkBitsTensor(t, 1, 1, 1, 2, []uint16{fp16.PosZero, fp16.NegZero}), 1e200, 1e200)
	if err != nil {
		t.Fatalf("Selu extreme params: %v", err)
	}
	if seluExt.Data[0] != fp16.PosZero || fp16.ToFloat64(seluExt.Data[1]) != 0.0 {
		t.Fatalf("Selu(0, alpha=1e200, gamma=1e200) = [0x%04x, 0x%04x], want 0.0 (not NaN)", seluExt.Data[0], seluExt.Data[1])
	}

	for _, bad := range []float64{math.NaN(), math.Inf(1), math.Inf(-1)} {
		if _, err := Selu(in, bad, 1.0); err == nil {
			t.Fatalf("expected Selu error on alpha=%v", bad)
		}
		if _, err := Selu(in, 1.0, bad); err == nil {
			t.Fatalf("expected Selu error on gamma=%v", bad)
		}
	}
	if _, err := Selu(Tensor{N: 1, C: 1, H: 1, W: 1}, DefaultSeluAlpha, DefaultSeluGamma); err == nil {
		t.Fatalf("expected Selu invalid tensor error")
	}

	// 2. Celu (including small alpha with large positive x: must not overflow exp(x/alpha))
	celuIn := mkBitsTensor(t, 1, 1, 1, 6, []uint16{
		fp16.NegInf,
		fp16.FromFloat64(-2.0),
		fp16.PosZero,
		fp16.FromFloat64(1.5),
		fp16.FromFloat64(100.0),
		fp16.QuietNaN,
	})
	for _, alpha := range []float64{0.01, 0.5, 1.0, 2.5} {
		got, err := Celu(celuIn, alpha)
		if err != nil {
			t.Fatalf("Celu(alpha=%g): %v", alpha, err)
		}
		// -Inf -> -alpha
		if got.Data[0] != fp16.FromFloat64(-alpha) {
			t.Fatalf("Celu(-Inf, alpha=%g) = 0x%04x, want -alpha", alpha, got.Data[0])
		}
		// -2.0 -> alpha * (exp(-2/alpha) - 1)
		wantNeg := fp16.FromFloat64(alpha * math.Expm1(-2.0/alpha))
		if got.Data[1] != wantNeg {
			t.Fatalf("Celu(-2, alpha=%g) = 0x%04x, want 0x%04x", alpha, got.Data[1], wantNeg)
		}
		// 0 -> 0, 1.5 -> 1.5, 100 -> 100 (even when alpha=0.01 so x/alpha=10000!)
		if got.Data[2] != fp16.PosZero || got.Data[3] != fp16.FromFloat64(1.5) || got.Data[4] != fp16.FromFloat64(100.0) {
			t.Fatalf("Celu positive/zero mismatch for alpha=%g: got [0x%04x, 0x%04x, 0x%04x]", alpha, got.Data[2], got.Data[3], got.Data[4])
		}
		if !fp16.IsNaN(got.Data[5]) {
			t.Fatalf("Celu(NaN, alpha=%g) = 0x%04x, want NaN", alpha, got.Data[5])
		}
	}
	for _, badAlpha := range []float64{0.0, -0.5, -1.0, math.NaN(), math.Inf(1), math.Inf(-1)} {
		if _, err := Celu(celuIn, badAlpha); err == nil {
			t.Fatalf("expected Celu error on alpha=%v", badAlpha)
		}
	}
	if _, err := Celu(Tensor{N: 1, C: 1, H: 1, W: 1}, 1.0); err == nil {
		t.Fatalf("expected Celu invalid tensor error")
	}

	// 3. Shrink (exact boundary checks at ±lambd, lambd=0, NaN preservation)
	shIn := mkBitsTensor(t, 1, 1, 1, 8, []uint16{
		fp16.FromFloat64(-2.0),
		fp16.FromFloat64(-1.0), // exact -lambd -> 0
		fp16.FromFloat64(-0.5),
		fp16.PosZero,
		fp16.FromFloat64(0.5),
		fp16.FromFloat64(1.0), // exact +lambd -> 0
		fp16.FromFloat64(2.5),
		fp16.QuietNaN, // must stay NaN, NOT become 0!
	})
	shGot, err := Shrink(shIn, 0.25, 1.0)
	if err != nil {
		t.Fatalf("Shrink: %v", err)
	}
	shWant := []float64{-1.75, 0, 0, 0, 0, 0, 2.25}
	for i, w := range shWant {
		want := fp16.FromFloat64(w)
		if shGot.Data[i] != want {
			t.Fatalf("Shrink[%d] = 0x%04x, want 0x%04x", i, shGot.Data[i], want)
		}
	}
	if !fp16.IsNaN(shGot.Data[7]) {
		t.Fatalf("Shrink(NaN) = 0x%04x, want NaN (must not be swallowed to 0)", shGot.Data[7])
	}
	// lambd = 0 is valid
	shZeroL, err := Shrink(mkF64Tensor(t, 1, 1, 1, 3, []float64{-1, 0, 1}), 0.5, 0.0)
	if err != nil {
		t.Fatalf("Shrink lambd=0: %v", err)
	}
	assertExactTensor(t, "Shrink lambd=0", shZeroL, mkF64Tensor(t, 1, 1, 1, 3, []float64{-0.5, 0, 0.5}))

	for _, bad := range []float64{math.NaN(), math.Inf(1), math.Inf(-1)} {
		if _, err := Shrink(shIn, bad, 0.5); err == nil {
			t.Fatalf("expected Shrink error on bias=%v", bad)
		}
		if _, err := Shrink(shIn, 0.0, bad); err == nil {
			t.Fatalf("expected Shrink error on lambd=%v", bad)
		}
	}
	if _, err := Shrink(shIn, 0.0, -0.01); err == nil {
		t.Fatalf("expected Shrink error on negative lambd")
	}
	if _, err := Shrink(Tensor{N: 1, C: 1, H: 1, W: 1}, 0.0, 0.5); err == nil {
		t.Fatalf("expected Shrink invalid tensor error")
	}
}

func TestGather(t *testing.T) {
	// Shape (2, 3, 2, 4) with unique bit patterns including specials (-0.0, subnormal, ±Inf, NaN payloads)
	x, _ := NewTensor(2, 3, 2, 4)
	for i := range x.Data {
		x.Data[i] = fp16.FromFloat64(float64(i + 1))
	}
	x.Data[0] = fp16.NegZero
	x.Data[1] = 0x0001
	x.Data[2] = 0x7e42
	x.Data[3] = fp16.NegInf
	x.Data[4] = 0xfe19
	x.Data[5] = fp16.PosInf

	// 1. Positive vs negative axis equivalence across all 4 axes, with negative/duplicate/expanded indices
	testCases := []struct {
		axis    int
		indices []int
		wantSh  [4]int
	}{
		{0, []int{-1, 0, -2, 1}, [4]int{4, 3, 2, 4}},
		{1, []int{2, -3, 1, -1}, [4]int{2, 4, 2, 4}},
		{2, []int{-1}, [4]int{2, 3, 1, 4}},
		{3, []int{3, -4, 1, 1, -1}, [4]int{2, 3, 2, 5}},
	}
	inShape := [4]int{x.N, x.C, x.H, x.W}
	for _, tc := range testCases {
		pos, err := Gather(x, tc.axis, tc.indices)
		if err != nil {
			t.Fatalf("Gather axis=%d: %v", tc.axis, err)
		}
		neg, err := Gather(x, tc.axis-4, tc.indices)
		if err != nil {
			t.Fatalf("Gather axis=%d: %v", tc.axis-4, err)
		}
		assertExactTensor(t, "Gather pos vs neg axis", pos, neg)
		if [4]int{pos.N, pos.C, pos.H, pos.W} != tc.wantSh {
			t.Fatalf("Gather axis=%d shape (%d,%d,%d,%d) != %v", tc.axis, pos.N, pos.C, pos.H, pos.W, tc.wantSh)
		}
		dim := inShape[tc.axis]
		for n := 0; n < pos.N; n++ {
			for c := 0; c < pos.C; c++ {
				for h := 0; h < pos.H; h++ {
					for w := 0; w < pos.W; w++ {
						src := [4]int{n, c, h, w}
						k := tc.indices[src[tc.axis]]
						if k < 0 {
							k += dim
						}
						src[tc.axis] = k
						wantBits := x.Data[x.Index(src[0], src[1], src[2], src[3])]
						gotBits := pos.Data[pos.Index(n, c, h, w)]
						if gotBits != wantBits {
							t.Fatalf("Gather axis=%d (%d,%d,%d,%d) = 0x%04x, want 0x%04x", tc.axis, n, c, h, w, gotBits, wantBits)
						}
					}
				}
			}
		}
	}

	// 2. Fail-closed errors
	if _, err := Gather(Tensor{N: 1, C: 1, H: 1, W: 1}, 0, []int{0}); err == nil {
		t.Fatalf("expected Gather error on invalid tensor")
	}
	for _, badAx := range []int{-5, 4, 99} {
		if _, err := Gather(x, badAx, []int{0}); err == nil {
			t.Fatalf("expected Gather error on axis=%d", badAx)
		}
	}
	if _, err := Gather(x, 1, nil); err == nil {
		t.Fatalf("expected Gather error on nil indices")
	}
	if _, err := Gather(x, 1, []int{}); err == nil {
		t.Fatalf("expected Gather error on empty indices")
	}
	for _, badIdx := range []int{3, 4, -4, -100, math.MinInt, math.MaxInt} {
		if _, err := Gather(x, 1, []int{0, badIdx}); err == nil {
			t.Fatalf("expected Gather error on OOB index=%d for C=3", badIdx)
		}
	}
}

func TestPhaseEShapeOverflowFailClosed(t *testing.T) {
	// Construct a malicious Tensor whose N*C*H*W wraps around to 0 in 64-bit signed int
	// so len(Data)==0 would bypass unchecked t.Validate(), verifying validateTensorChecked catches it.
	if math.MaxInt != math.MaxInt64 {
		t.Skip("64-bit int overflow wrap test")
	}
	half := 1 << 32
	overflowT := Tensor{N: half, C: half, H: 1, W: 1, Data: []uint16{}}
	valid1 := mkF64Tensor(t, 1, 1, 1, 1, []float64{1.0})

	if _, err := InstanceNormalization(overflowT, nil, nil, 1e-5); err == nil {
		t.Fatalf("expected InstanceNormalization overflow error")
	}
	if _, err := GroupNormalization(overflowT, nil, nil, 1, 1e-5); err == nil {
		t.Fatalf("expected GroupNormalization overflow error")
	}
	if _, err := GlobalMaxPool(overflowT); err == nil {
		t.Fatalf("expected GlobalMaxPool overflow error")
	}
	if _, err := LogSoftmax(overflowT, 0); err == nil {
		t.Fatalf("expected LogSoftmax overflow error")
	}
	if _, err := HardSwish(overflowT); err == nil {
		t.Fatalf("expected HardSwish overflow error")
	}
	if _, err := Mish(overflowT); err == nil {
		t.Fatalf("expected Mish overflow error")
	}
	if _, err := PRelu(overflowT, valid1); err == nil {
		t.Fatalf("expected PRelu overflow x error")
	}
	if _, err := PRelu(valid1, overflowT); err == nil {
		t.Fatalf("expected PRelu overflow slope error")
	}
	if _, err := Selu(overflowT, DefaultSeluAlpha, DefaultSeluGamma); err == nil {
		t.Fatalf("expected Selu overflow error")
	}
	if _, err := Celu(overflowT, 1.0); err == nil {
		t.Fatalf("expected Celu overflow error")
	}
	if _, err := Softsign(overflowT); err == nil {
		t.Fatalf("expected Softsign overflow error")
	}
	if _, err := Shrink(overflowT, 0.0, 0.5); err == nil {
		t.Fatalf("expected Shrink overflow error")
	}
	if _, err := Gather(overflowT, 0, []int{0}); err == nil {
		t.Fatalf("expected Gather overflow error")
	}
}
