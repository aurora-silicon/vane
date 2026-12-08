package ref

import (
	"math"
	"math/bits"
	"testing"

	"github.com/aurora-silicon/vane/internal/fp16"
)

func mkSeqTensor(t *testing.T, n, c, h, w int) Tensor {
	t.Helper()
	x, err := NewTensor(n, c, h, w)
	if err != nil {
		t.Fatal(err)
	}
	for i := range x.Data {
		// Distinct deterministic fp16 bit patterns
		x.Data[i] = uint16(0x3800 + (i % 1024))
	}
	return x
}

func TestViewTransposeSliceConcatSplitReshape(t *testing.T) {
	// 1. Transpose W-preserving (C<->H) & T-mode (C<->W) & 4D N>1
	x := mkSeqTensor(t, 2, 4, 3, 6)
	trCH, err := Transpose(x, [4]int{0, 2, 1, 3})
	if err != nil {
		t.Fatalf("Transpose C<->H failed: %v", err)
	}
	if trCH.N != 2 || trCH.C != 3 || trCH.H != 4 || trCH.W != 6 {
		t.Fatalf("unexpected trCH shape: (%d,%d,%d,%d)", trCH.N, trCH.C, trCH.H, trCH.W)
	}
	for n := 0; n < 2; n++ {
		for c := 0; c < 4; c++ {
			for h := 0; h < 3; h++ {
				for w := 0; w < 6; w++ {
					got := trCH.Data[trCH.Index(n, h, c, w)]
					want := x.Data[x.Index(n, c, h, w)]
					if got != want {
						t.Fatalf("trCH(%d,%d,%d,%d) = 0x%04x, want 0x%04x", n, h, c, w, got, want)
					}
				}
			}
		}
	}

	trCW, err := Transpose(x, [4]int{0, 3, 2, 1})
	if err != nil {
		t.Fatalf("Transpose C<->W failed: %v", err)
	}
	if trCW.N != 2 || trCW.C != 6 || trCW.H != 3 || trCW.W != 4 {
		t.Fatalf("unexpected trCW shape: (%d,%d,%d,%d)", trCW.N, trCW.C, trCW.H, trCW.W)
	}
	for n := 0; n < 2; n++ {
		for c := 0; c < 4; c++ {
			for h := 0; h < 3; h++ {
				for w := 0; w < 6; w++ {
					got := trCW.Data[trCW.Index(n, w, h, c)]
					want := x.Data[x.Index(n, c, h, w)]
					if got != want {
						t.Fatalf("trCW(%d,%d,%d,%d) = 0x%04x, want 0x%04x", n, w, h, c, got, want)
					}
				}
			}
		}
	}

	// 2. Slice with stride along H and offset along N, C, W
	xS := mkSeqTensor(t, 4, 8, 6, 64)
	sl, err := Slice(xS, [4]int{1, 2, 1, 32}, [4]int{3, 6, 6, 64}, [4]int{1, 1, 2, 1})
	if err != nil {
		t.Fatalf("Slice failed: %v", err)
	}
	if sl.N != 2 || sl.C != 4 || sl.H != 3 || sl.W != 32 {
		t.Fatalf("unexpected slice shape: (%d,%d,%d,%d)", sl.N, sl.C, sl.H, sl.W)
	}
	for on := 0; on < sl.N; on++ {
		for oc := 0; oc < sl.C; oc++ {
			for oh := 0; oh < sl.H; oh++ {
				for ow := 0; ow < sl.W; ow++ {
					got := sl.Data[sl.Index(on, oc, oh, ow)]
					want := xS.Data[xS.Index(1+on, 2+oc, 1+oh*2, 32+ow)]
					if got != want {
						t.Fatalf("slice mismatch at (%d,%d,%d,%d)", on, oc, oh, ow)
					}
				}
			}
		}
	}

	// 3. SplitPart + Concat round-trip across C, H, W
	for _, tc := range []struct {
		axis  int
		sizes []int
	}{
		{1, []int{2, 3, 3}},
		{2, []int{2, 4}},
		{3, []int{32, 32}},
	} {
		parts := make([]Tensor, len(tc.sizes))
		for p := range tc.sizes {
			pt, err := SplitPart(xS, tc.axis, tc.sizes, p)
			if err != nil {
				t.Fatalf("SplitPart axis=%d part=%d failed: %v", tc.axis, p, err)
			}
			parts[p] = pt
		}
		cat, err := Concat(parts, tc.axis)
		if err != nil {
			t.Fatalf("Concat axis=%d failed: %v", tc.axis, err)
		}
		if cat.N != xS.N || cat.C != xS.C || cat.H != xS.H || cat.W != xS.W {
			t.Fatalf("Concat axis=%d shape mismatch", tc.axis)
		}
		for i := range xS.Data {
			if cat.Data[i] != xS.Data[i] {
				t.Fatalf("SplitPart+Concat axis=%d round-trip mismatch at %d", tc.axis, i)
			}
		}
	}

	// 4. Reshape
	rs, err := Reshape(xS, [4]int{2, 16, 12, 32})
	if err != nil {
		t.Fatalf("Reshape failed: %v", err)
	}
	if rs.N != 2 || rs.C != 16 || rs.H != 12 || rs.W != 32 {
		t.Fatalf("unexpected reshape shape")
	}
	for i := range xS.Data {
		if rs.Data[i] != xS.Data[i] {
			t.Fatalf("Reshape mismatch at %d", i)
		}
	}

	// 5. Negative error checks
	if _, err := Transpose(x, [4]int{0, 1, 1, 3}); err == nil {
		t.Fatal("expected error for duplicate axis in Transpose")
	}
	if _, err := Slice(x, [4]int{0, 0, 0, 0}, [4]int{2, 4, 3, 6}, [4]int{1, 0, 1, 1}); err == nil {
		t.Fatal("expected error for zero step in Slice")
	}
	if _, err := Concat([]Tensor{x}, 1); err == nil {
		t.Fatal("expected error for single-input Concat")
	}
	if _, err := SplitPart(x, 1, []int{2, 3}, 0); err == nil {
		t.Fatal("expected error for mismatched split sizes sum")
	}
	if _, err := Reshape(x, [4]int{1, 1, 1, 5}); err == nil {
		t.Fatal("expected error for mismatched Reshape element count")
	}
}

func TestEvalGraphM5cUnetAndTransformerFFN(t *testing.T) {
	// 1. U-Net skip-concat graph: conv3x3 -> conv1x1 -> concat(C) -> conv1x1
	axisC := 1
	unetSpec := GraphSpec{
		Target: "h17",
		Inputs: []GraphInputSpec{{Name: "x", C: 4, H: 4, W: 8}},
		Nodes: []GraphNodeSpec{
			{ID: "enc", Op: "conv3x3", Mode: "dense", Cout: 4, Stride: 1, Pad: "same", Relu: true, Inputs: []string{"x"}},
			{ID: "mid", Op: "conv1x1", Cout: 4, Relu: true, Inputs: []string{"enc"}},
			{ID: "cat", Op: "concat", Axis: &axisC, Inputs: []string{"mid", "enc"}},
			{ID: "dec", Op: "conv1x1", Cout: 4, Inputs: []string{"cat"}},
		},
	}
	xU, _ := NewTensor(1, 4, 4, 8)
	for i := range xU.Data {
		xU.Data[i] = fp16.FromFloat64(float64(i%7-3) * 0.25)
	}
	mkW := func(n int) []uint16 {
		w := make([]uint16, n)
		for i := range w {
			w[i] = fp16.FromFloat64(float64(i%5-2) * 0.125)
		}
		return w
	}
	uWeights := map[string]GraphNodeWeights{
		"enc": {Weights: mkW(4 * 4 * 9)},
		"mid": {Weights: mkW(4 * 4)},
		"dec": {Weights: mkW(4 * 8)},
	}
	yUQ, envU, err := EvalGraphQ1516(unetSpec, map[string]Tensor{"x": xU}, uWeights)
	if err != nil {
		t.Fatalf("U-Net EvalGraphQ1516 failed: %v", err)
	}
	yUF, _, err := EvalGraphF64(unetSpec, map[string]Tensor{"x": xU}, uWeights)
	if err != nil {
		t.Fatalf("U-Net EvalGraphF64 failed: %v", err)
	}
	if envU["cat"].C != 8 || yUQ.C != 4 || yUF.C != 4 {
		t.Fatalf("unexpected U-Net shapes: cat.C=%d out.C=%d", envU["cat"].C, yUQ.C)
	}

	// 2. Large-hidden Transformer FFN graph with linear + GELU + RMSNorm + residual
	eps := 0.001
	ffnSpec := GraphSpec{
		Target: "h17",
		Inputs: []GraphInputSpec{{Name: "x", C: 16, H: 1, W: 8}},
		Nodes: []GraphNodeSpec{
			{ID: "sq", Op: "pe", PeOp: "square", Inputs: []string{"x"}},
			{ID: "ms", Op: "reduce", ReduceOp: "mean", Axes: "c", Inputs: []string{"sq"}},
			{ID: "ms_eps", Op: "pe", PeOp: "sadd", Scalar: &eps, Inputs: []string{"ms"}},
			{ID: "inv_rms", Op: "lut", Act: &GraphActSpec{Name: "rsqrt"}, Inputs: []string{"ms_eps"}},
			{ID: "norm", Op: "pe", PeOp: "mul", Inputs: []string{"x", "inv_rms"}},
			{ID: "up", Op: "linear", K: 16, N: 32, Act: &GraphActSpec{Name: "gelu"}, Inputs: []string{"norm"}},
			{ID: "down", Op: "linear", K: 32, N: 16, Inputs: []string{"up"}},
			{ID: "out", Op: "pe", PeOp: "add", Inputs: []string{"down", "x"}},
		},
	}
	xF, _ := NewTensor(1, 16, 1, 8)
	for i := range xF.Data {
		xF.Data[i] = fp16.FromFloat64(float64(i%9-4) * 0.25)
	}
	fWeights := map[string]GraphNodeWeights{
		"up":   {Weights: mkW(32 * 16)},
		"down": {Weights: mkW(16 * 32)},
	}
	yFQ, envF, err := EvalGraphQ1516(ffnSpec, map[string]Tensor{"x": xF}, fWeights)
	if err != nil {
		t.Fatalf("FFN EvalGraphQ1516 failed: %v", err)
	}
	yFF, _, err := EvalGraphF64(ffnSpec, map[string]Tensor{"x": xF}, fWeights)
	if err != nil {
		t.Fatalf("FFN EvalGraphF64 failed: %v", err)
	}
	if envF["up"].C != 32 || yFQ.C != 16 || yFF.C != 16 {
		t.Fatalf("unexpected FFN shapes: up.C=%d out.C=%d", envF["up"].C, yFQ.C)
	}
	cmp, err := CompareFP16(yFQ.Data, yFF.Data, 5e-2, 5e-2, nil)
	if err != nil || !cmp.Passed {
		t.Fatalf("FFN Q15.16 vs F64 compare failed: %+v err=%v", cmp, err)
	}

	// 3. View-chained graph: transpose -> slice -> reshape
	viewSpec := GraphSpec{
		Target: "h17",
		Inputs: []GraphInputSpec{{Name: "x", C: 4, H: 8, W: 32}},
		Nodes: []GraphNodeSpec{
			{ID: "tr", Op: "transpose", Perm: []int{0, 2, 1, 3}, Inputs: []string{"x"}},
			{ID: "sl", Op: "slice", Begin: []int{0, 0, 0, 0}, End: []int{1, 4, 4, 32}, Inputs: []string{"tr"}},
			{ID: "rs", Op: "reshape", OutShape: []int{1, 8, 2, 32}, Inputs: []string{"sl"}},
		},
	}
	xV := mkSeqTensor(t, 1, 4, 8, 32)
	yVQ, _, err := EvalGraphQ1516(viewSpec, map[string]Tensor{"x": xV}, nil)
	if err != nil {
		t.Fatalf("View graph EvalGraphQ1516 failed: %v", err)
	}
	yVF, _, err := EvalGraphF64(viewSpec, map[string]Tensor{"x": xV}, nil)
	if err != nil {
		t.Fatalf("View graph EvalGraphF64 failed: %v", err)
	}
	if yVQ.C != 8 || yVQ.H != 2 || yVQ.W != 32 {
		t.Fatalf("unexpected view graph output shape: (%d,%d,%d,%d)", yVQ.N, yVQ.C, yVQ.H, yVQ.W)
	}
	for i := range yVQ.Data {
		if yVQ.Data[i] != yVF.Data[i] {
			t.Fatalf("view graph exact mismatch at %d", i)
		}
	}
}

func TestDepthToSpaceAndSpaceToDepth(t *testing.T) {
	// 1. DepthToSpace DCR and CRD for blocksize = 1, 2, 3 (including N > 1)
	for _, tc := range []struct {
		n, cOut, h, w, b int
	}{
		{1, 3, 4, 6, 1},
		{2, 3, 4, 5, 2},
		{1, 2, 3, 4, 3},
	} {
		inC := tc.cOut * tc.b * tc.b
		x := mkSeqTensor(t, tc.n, inC, tc.h, tc.w)

		for _, mode := range []string{"", "DCR", "CRD"} {
			got, err := DepthToSpace(x, tc.b, mode)
			if err != nil {
				t.Fatalf("DepthToSpace(b=%d, mode=%q) failed: %v", tc.b, mode, err)
			}
			if got.N != tc.n || got.C != tc.cOut || got.H != tc.h*tc.b || got.W != tc.w*tc.b {
				t.Fatalf("DepthToSpace(b=%d, mode=%q) shape (%d,%d,%d,%d)", tc.b, mode, got.N, got.C, got.H, got.W)
			}
			effMode := mode
			if effMode == "" {
				effMode = "DCR"
			}
			for n := 0; n < tc.n; n++ {
				for c := 0; c < tc.cOut; c++ {
					for oy := 0; oy < tc.h*tc.b; oy++ {
						y, by := oy/tc.b, oy%tc.b
						for ox := 0; ox < tc.w*tc.b; ox++ {
							ix, bx := ox/tc.b, ox%tc.b
							var ic int
							if effMode == "DCR" {
								ic = (by*tc.b+bx)*tc.cOut + c
							} else {
								ic = (c*tc.b+by)*tc.b + bx
							}
							want := x.Data[x.Index(n, ic, y, ix)]
							actual := got.Data[got.Index(n, c, oy, ox)]
							if actual != want {
								t.Fatalf("DepthToSpace(b=%d, %s) at (%d,%d,%d,%d) = 0x%04x, want 0x%04x",
									tc.b, effMode, n, c, oy, ox, actual, want)
							}
						}
					}
				}
			}

			// Exact inverse round-trip: SpaceToDepth(DepthToSpace_DCR(x)) == x
			if effMode == "DCR" {
				rt, err := SpaceToDepth(got, tc.b)
				if err != nil {
					t.Fatalf("SpaceToDepth round-trip (b=%d) failed: %v", tc.b, err)
				}
				if rt.N != x.N || rt.C != x.C || rt.H != x.H || rt.W != x.W {
					t.Fatalf("SpaceToDepth round-trip shape mismatch")
				}
				for i := range x.Data {
					if rt.Data[i] != x.Data[i] {
						t.Fatalf("SpaceToDepth(DepthToSpace_DCR(x)) mismatch at %d (b=%d): got 0x%04x, want 0x%04x",
							i, tc.b, rt.Data[i], x.Data[i])
					}
				}
			}
		}
	}

	// 2. SpaceToDepth forward + inverse DepthToSpace(DCR) round-trip
	for _, tc := range []struct {
		n, c, hOut, wOut, b int
	}{
		{1, 3, 4, 6, 1},
		{2, 3, 5, 4, 2},
		{1, 2, 3, 4, 3},
	} {
		x := mkSeqTensor(t, tc.n, tc.c, tc.hOut*tc.b, tc.wOut*tc.b)
		s2d, err := SpaceToDepth(x, tc.b)
		if err != nil {
			t.Fatalf("SpaceToDepth(b=%d) failed: %v", tc.b, err)
		}
		if s2d.N != tc.n || s2d.C != tc.c*tc.b*tc.b || s2d.H != tc.hOut || s2d.W != tc.wOut {
			t.Fatalf("SpaceToDepth(b=%d) shape (%d,%d,%d,%d)", tc.b, s2d.N, s2d.C, s2d.H, s2d.W)
		}
		for n := 0; n < tc.n; n++ {
			for by := 0; by < tc.b; by++ {
				for bx := 0; bx < tc.b; bx++ {
					for c := 0; c < tc.c; c++ {
						oc := (by*tc.b+bx)*tc.c + c
						for oy := 0; oy < tc.hOut; oy++ {
							for ox := 0; ox < tc.wOut; ox++ {
								got := s2d.Data[s2d.Index(n, oc, oy, ox)]
								want := x.Data[x.Index(n, c, oy*tc.b+by, ox*tc.b+bx)]
								if got != want {
									t.Fatalf("SpaceToDepth(b=%d) mismatch at (%d,%d,%d,%d): got 0x%04x, want 0x%04x",
										tc.b, n, oc, oy, ox, got, want)
								}
							}
						}
					}
				}
			}
		}
		rt, err := DepthToSpace(s2d, tc.b, "DCR")
		if err != nil {
			t.Fatalf("DepthToSpace(DCR) round-trip (b=%d) failed: %v", tc.b, err)
		}
		for i := range x.Data {
			if rt.Data[i] != x.Data[i] {
				t.Fatalf("DepthToSpace_DCR(SpaceToDepth(x)) mismatch at %d (b=%d)", i, tc.b)
			}
		}
	}

	// 3. Negative error checks
	x := mkSeqTensor(t, 1, 12, 6, 8)
	if _, err := DepthToSpace(x, 0, "DCR"); err == nil {
		t.Fatal("expected error for DepthToSpace blocksize=0")
	}
	if _, err := DepthToSpace(x, -2, "DCR"); err == nil {
		t.Fatal("expected error for DepthToSpace negative blocksize")
	}
	if _, err := DepthToSpace(x, 2, "BAD"); err == nil {
		t.Fatal("expected error for DepthToSpace unknown mode")
	}
	if _, err := DepthToSpace(x, 3, "DCR"); err == nil {
		t.Fatal("expected error for DepthToSpace C=12 not divisible by 9")
	}
	if _, err := SpaceToDepth(x, 0); err == nil {
		t.Fatal("expected error for SpaceToDepth blocksize=0")
	}
	if _, err := SpaceToDepth(x, -1); err == nil {
		t.Fatal("expected error for SpaceToDepth negative blocksize")
	}
	if _, err := SpaceToDepth(x, 4); err == nil {
		t.Fatal("expected error for SpaceToDepth H=6 not divisible by 4")
	}
	if _, err := SpaceToDepth(x, 3); err == nil {
		t.Fatal("expected error for SpaceToDepth W=8 not divisible by 3")
	}
}

func TestDepthToSpaceAndSpaceToDepthOverflow(t *testing.T) {
	halfShift := 1 << (bits.UintSize / 2)       // 1 << 32 on 64-bit (square wraps to 0)
	nearHalfShift := 1 << (bits.UintSize/2 - 1) // 1 << 31 on 64-bit (square is 1 << 62)

	x := mkSeqTensor(t, 1, 12, 6, 8)

	// DepthToSpace: overflow-inducing and out-of-range blocksize values must return errors without panicking.
	d2sBlocks := []struct {
		name string
		b    int
	}{
		{"blocksize_gt_sqrt_C", 4},
		{"blocksize_gt_C", x.C + 1},
		{"near_half_word_shift", nearHalfShift},
		{"half_word_shift_zero_square", halfShift},
		{"max_int_one_square", math.MaxInt},
	}
	for _, tc := range d2sBlocks {
		for _, mode := range []string{"DCR", "CRD"} {
			if _, err := DepthToSpace(x, tc.b, mode); err == nil {
				t.Fatalf("DepthToSpace(%s, b=%d, mode=%s): expected error, got nil", tc.name, tc.b, mode)
			}
		}
	}

	// DepthToSpace: output spatial dimension overflow (x.H * blocksize overflows int).
	d2sHugeH := Tensor{N: 1, C: 4, H: 1 << (bits.UintSize - 2), W: 1, Data: nil}
	if _, err := DepthToSpace(d2sHugeH, 2, "DCR"); err == nil {
		t.Fatal("DepthToSpace(huge H): expected overflow error, got nil")
	}
	d2sHugeW := Tensor{N: 1, C: 4, H: 1, W: 1 << (bits.UintSize - 2), Data: nil}
	if _, err := DepthToSpace(d2sHugeW, 2, "CRD"); err == nil {
		t.Fatal("DepthToSpace(huge W): expected overflow error, got nil")
	}

	// SpaceToDepth: overflow-inducing and out-of-range blocksize values on normal tensor.
	s2dBlocks := []struct {
		name string
		b    int
	}{
		{"blocksize_gt_H", x.H + 1},
		{"blocksize_gt_W", x.W + 1},
		{"blocksize_gt_C", x.C + 1},
		{"near_half_word_shift", nearHalfShift},
		{"half_word_shift_zero_square", halfShift},
		{"max_int_one_square", math.MaxInt},
	}
	for _, tc := range s2dBlocks {
		if _, err := SpaceToDepth(x, tc.b); err == nil {
			t.Fatalf("SpaceToDepth(%s, b=%d): expected error, got nil", tc.name, tc.b)
		}
	}

	// SpaceToDepth: crafted tensors where blocksize divides H and W, exercising b*b and C*b^2 overflow checks.
	s2dCrafted := []struct {
		name string
		in   Tensor
		b    int
	}{
		{
			name: "b2_wraps_to_zero",
			in:   Tensor{N: 1, C: 1, H: halfShift, W: halfShift, Data: nil},
			b:    halfShift,
		},
		{
			name: "b2_wraps_to_one",
			in:   Tensor{N: 1, C: 1, H: math.MaxInt, W: math.MaxInt, Data: []uint16{0}},
			b:    math.MaxInt,
		},
		{
			name: "outC_overflows_int",
			in:   Tensor{N: 1, C: 4, H: nearHalfShift, W: nearHalfShift, Data: nil},
			b:    nearHalfShift,
		},
	}
	for _, tc := range s2dCrafted {
		if _, err := SpaceToDepth(tc.in, tc.b); err == nil {
			t.Fatalf("SpaceToDepth(%s, b=%d): expected overflow error, got nil", tc.name, tc.b)
		}
	}

	// Reshape: outShape product wrapping to len(x.Data) must return an error.
	one := mkSeqTensor(t, 1, 1, 1, 1)
	if _, err := Reshape(one, [4]int{1, 1, math.MaxInt, math.MaxInt}); err == nil {
		t.Fatal("Reshape(overflowing outShape): expected error, got nil")
	}
}

func TestPad2d(t *testing.T) {
	// Input with distinct binary16 bit patterns including special values (-0.0, subnormal, NaN, -Inf).
	x := mkSeqTensor(t, 2, 3, 3, 4)
	x.Data[x.Index(0, 0, 0, 0)] = fp16.NegZero
	x.Data[x.Index(0, 0, 0, 1)] = 0x0001 // smallest positive subnormal
	x.Data[x.Index(0, 0, 1, 2)] = 0x7e01 // quiet NaN with payload
	x.Data[x.Index(1, 2, 2, 3)] = fp16.NegInf

	// 1. Constant mode (default "" and case-insensitive "CONSTANT")
	for _, mode := range []string{"", "CONSTANT"} {
		constVal := -0.75
		wantFill := fp16.FromFloat64(constVal)
		got, err := Pad2d(x, 2, 1, 1, 3, mode, constVal)
		if err != nil {
			t.Fatalf("Pad2d(mode=%q) failed: %v", mode, err)
		}
		if got.N != 2 || got.C != 3 || got.H != 6 || got.W != 8 {
			t.Fatalf("Pad2d(mode=%q) shape = (%d,%d,%d,%d), want (2,3,6,8)", mode, got.N, got.C, got.H, got.W)
		}
		for n := 0; n < got.N; n++ {
			for c := 0; c < got.C; c++ {
				for oy := 0; oy < got.H; oy++ {
					for ox := 0; ox < got.W; ox++ {
						iy, ix := oy-2, ox-1
						want := wantFill
						if iy >= 0 && iy < x.H && ix >= 0 && ix < x.W {
							want = x.Data[x.Index(n, c, iy, ix)]
						}
						if actual := got.Data[got.Index(n, c, oy, ox)]; actual != want {
							t.Fatalf("Pad2d(mode=%q) at (%d,%d,%d,%d) = 0x%04x, want 0x%04x",
								mode, n, c, oy, ox, actual, want)
						}
					}
				}
			}
		}
	}

	// 2. Constant mode -0.0 canonicalization (both -0.0 and tiny negative underflow -> +0.0),
	// while copied interior -0.0 remains 0x8000.
	for _, negZero := range []float64{math.Copysign(0, -1), -1e-10} {
		got, err := Pad2d(x, 1, 1, 1, 1, "constant", negZero)
		if err != nil {
			t.Fatalf("Pad2d(negZero=%g) failed: %v", negZero, err)
		}
		if got.Data[got.Index(0, 0, 0, 0)] != fp16.PosZero {
			t.Fatalf("Pad2d(negZero=%g) border = 0x%04x, want +0.0 (0x0000)", negZero, got.Data[got.Index(0, 0, 0, 0)])
		}
		if got.Data[got.Index(0, 0, 1, 1)] != fp16.NegZero {
			t.Fatalf("Pad2d(negZero=%g) interior copied -0.0 = 0x%04x, want 0x8000", negZero, got.Data[got.Index(0, 0, 1, 1)])
		}
	}

	// 3. Edge mode (pads larger than input dims + 1x1 tensor)
	gotEdge, err := Pad2d(x, 4, 5, 3, 6, "Edge", math.NaN()) // constVal ignored in edge mode
	if err != nil {
		t.Fatalf("Pad2d(edge) failed: %v", err)
	}
	if gotEdge.H != x.H+7 || gotEdge.W != x.W+11 {
		t.Fatalf("Pad2d(edge) shape = (%d,%d,%d,%d)", gotEdge.N, gotEdge.C, gotEdge.H, gotEdge.W)
	}
	for n := 0; n < gotEdge.N; n++ {
		for c := 0; c < gotEdge.C; c++ {
			for oy := 0; oy < gotEdge.H; oy++ {
				iy := oy - 4
				if iy < 0 {
					iy = 0
				} else if iy >= x.H {
					iy = x.H - 1
				}
				for ox := 0; ox < gotEdge.W; ox++ {
					ix := ox - 5
					if ix < 0 {
						ix = 0
					} else if ix >= x.W {
						ix = x.W - 1
					}
					want := x.Data[x.Index(n, c, iy, ix)]
					if actual := gotEdge.Data[gotEdge.Index(n, c, oy, ox)]; actual != want {
						t.Fatalf("Pad2d(edge) at (%d,%d,%d,%d) = 0x%04x, want 0x%04x",
							n, c, oy, ox, actual, want)
					}
				}
			}
		}
	}

	x1 := mkSeqTensor(t, 1, 2, 1, 1)
	x1.Data[0] = fp16.NegZero
	edge1, err := Pad2d(x1, 2, 3, 1, 2, "edge", 0)
	if err != nil {
		t.Fatalf("Pad2d(edge 1x1) failed: %v", err)
	}
	if edge1.H != 4 || edge1.W != 6 {
		t.Fatalf("Pad2d(edge 1x1) shape = (%d,%d)", edge1.H, edge1.W)
	}
	for oy := 0; oy < edge1.H; oy++ {
		for ox := 0; ox < edge1.W; ox++ {
			if edge1.Data[edge1.Index(0, 0, oy, ox)] != fp16.NegZero {
				t.Fatalf("Pad2d(edge 1x1) failed to preserve -0.0")
			}
		}
	}

	// 4. Reflect mode (max valid pads pT=H-1, pB=H-1, pL=W-1, pR=W-1)
	gotRefl, err := Pad2d(x, 2, 3, 2, 3, "REFLECT", math.Inf(1))
	if err != nil {
		t.Fatalf("Pad2d(reflect) failed: %v", err)
	}
	if gotRefl.H != x.H+4 || gotRefl.W != x.W+6 {
		t.Fatalf("Pad2d(reflect) shape = (%d,%d)", gotRefl.H, gotRefl.W)
	}
	wantY := []int{2, 1, 0, 1, 2, 1, 0}
	wantX := []int{3, 2, 1, 0, 1, 2, 3, 2, 1, 0}
	for n := 0; n < gotRefl.N; n++ {
		for c := 0; c < gotRefl.C; c++ {
			for oy, iy := range wantY {
				for ox, ix := range wantX {
					want := x.Data[x.Index(n, c, iy, ix)]
					if actual := gotRefl.Data[gotRefl.Index(n, c, oy, ox)]; actual != want {
						t.Fatalf("Pad2d(reflect) at (%d,%d,%d,%d) = 0x%04x, want 0x%04x",
							n, c, oy, ox, actual, want)
					}
				}
			}
		}
	}

	// Reflect with H=1 and pT=pB=0, pL=1, pR=2
	xRow := mkSeqTensor(t, 1, 1, 1, 4)
	reflRow, err := Pad2d(xRow, 0, 1, 0, 2, "reflect", 0)
	if err != nil {
		t.Fatalf("Pad2d(reflect H=1) failed: %v", err)
	}
	for ox, ix := range []int{1, 0, 1, 2, 3, 2, 1} {
		if reflRow.Data[ox] != xRow.Data[ix] {
			t.Fatalf("Pad2d(reflect H=1) at ox=%d: got 0x%04x, want 0x%04x", ox, reflRow.Data[ox], xRow.Data[ix])
		}
	}

	// 5. Zero pads across all modes (exact copy, non-aliasing)
	for _, mode := range []string{"", "constant", "edge", "reflect"} {
		zp, err := Pad2d(x, 0, 0, 0, 0, mode, 1.5)
		if err != nil {
			t.Fatalf("Pad2d(zero pads, mode=%q) failed: %v", mode, err)
		}
		if zp.N != x.N || zp.C != x.C || zp.H != x.H || zp.W != x.W {
			t.Fatalf("Pad2d(zero pads, mode=%q) shape mismatch", mode)
		}
		for i := range x.Data {
			if zp.Data[i] != x.Data[i] {
				t.Fatalf("Pad2d(zero pads, mode=%q) mismatch at %d", mode, i)
			}
		}
		zp.Data[0] ^= 0xffff
		if zp.Data[0] == x.Data[0] {
			t.Fatalf("Pad2d(zero pads, mode=%q) aliases input buffer", mode)
		}
	}

	// 6. Negative error cases
	halfShift := 1 << (bits.UintSize / 2)
	errCases := []struct {
		name           string
		in             Tensor
		pT, pL, pB, pR int
		mode           string
		constVal       float64
	}{
		{"invalid_tensor", Tensor{N: 1, C: 1, H: 2, W: 2, Data: make([]uint16, 3)}, 0, 0, 0, 0, "constant", 0},
		{"neg_pT", x, -1, 0, 0, 0, "constant", 0},
		{"neg_pL", x, 0, -1, 0, 0, "constant", 0},
		{"neg_pB", x, 0, 0, -1, 0, "edge", 0},
		{"neg_pR", x, 0, 0, 0, -1, "reflect", 0},
		{"bad_mode", x, 1, 1, 1, 1, "symmetric", 0},
		{"reflect_pT_eq_H", x, x.H, 0, 0, 0, "reflect", 0},
		{"reflect_pB_eq_H", x, 0, 0, x.H, 0, "reflect", 0},
		{"reflect_pL_eq_W", x, 0, x.W, 0, 0, "reflect", 0},
		{"reflect_pR_eq_W", x, 0, 0, 0, x.W, "reflect", 0},
		{"reflect_H1_pT1", x1, 1, 0, 0, 0, "reflect", 0},
		{"const_nan", x, 1, 0, 0, 0, "constant", math.NaN()},
		{"const_pos_inf", x, 1, 0, 0, 0, "constant", math.Inf(1)},
		{"const_neg_inf", x, 1, 0, 0, 0, "constant", math.Inf(-1)},
		{"const_overflow_pos", x, 1, 0, 0, 0, "constant", 65520.0},
		{"const_overflow_neg", x, 1, 0, 0, 0, "constant", -65520.0},
		{"const_nan_zero_pads", x, 0, 0, 0, 0, "constant", math.NaN()},
		{"overflow_pT_maxint", x, math.MaxInt, 0, 0, 0, "constant", 0},
		{"overflow_pB_maxint", x, 0, 0, math.MaxInt, 0, "constant", 0},
		{"overflow_pL_maxint", x, 0, math.MaxInt, 0, 0, "edge", 0},
		{"overflow_pR_maxint", x, 0, 0, 0, math.MaxInt, "edge", 0},
		{"overflow_pT_plus_pB", x, math.MaxInt / 2, 0, math.MaxInt/2 + 1, 0, "constant", 0},
		{"overflow_pL_plus_pR", x, 0, math.MaxInt / 2, 0, math.MaxInt/2 + 1, "constant", 0},
		{"overflow_out_elems", mkSeqTensor(t, 1, 1, 2, 2), halfShift, halfShift, 0, 0, "constant", 0},
		{"crafted_wrapping_input", Tensor{N: 1, C: 1, H: math.MaxInt, W: math.MaxInt, Data: []uint16{0}}, 0, 0, 0, 0, "constant", 0},
	}
	for _, tc := range errCases {
		if _, err := Pad2d(tc.in, tc.pT, tc.pL, tc.pB, tc.pR, tc.mode, tc.constVal); err == nil {
			t.Fatalf("Pad2d(%s): expected error, got nil", tc.name)
		}
	}
	if _, ok := padReflectBound(math.MaxInt/2 + 2); ok {
		t.Fatal("padReflectBound(math.MaxInt/2+2): expected overflow (ok=false)")
	}
}

func TestResizeNearest(t *testing.T) {
	x := mkSeqTensor(t, 2, 3, 2, 3)
	x.Data[x.Index(0, 0, 0, 0)] = fp16.NegZero
	x.Data[x.Index(0, 1, 1, 2)] = 0x0001
	x.Data[x.Index(1, 2, 0, 1)] = 0x7e02

	validModes := [][2]string{
		{"", ""},
		{"half_pixel", "round_prefer_floor"},
		{"HALF_PIXEL", "ROUND_PREFER_CEIL"},
		{"pytorch_half_pixel", "round_prefer_floor"},
		{"PyTorch_Half_Pixel", "round_prefer_ceil"},
		{"asymmetric", "floor"},
		{"ASYMMETRIC", "FLOOR"},
	}

	// Scale combinations: 2x2, 2x1, 1x2, 1x1 identity, 3x2
	scales := [][2]int{{2, 2}, {2, 1}, {1, 2}, {1, 1}, {3, 2}}
	for _, sc := range scales {
		sh, sw := sc[0], sc[1]
		outH, outW := x.H*sh, x.W*sw
		for _, m := range validModes {
			got, err := ResizeNearest(x, outH, outW, m[0], m[1])
			if err != nil {
				t.Fatalf("ResizeNearest(%dx%d, %q, %q) failed: %v", sh, sw, m[0], m[1], err)
			}
			if got.N != x.N || got.C != x.C || got.H != outH || got.W != outW {
				t.Fatalf("ResizeNearest(%dx%d) shape = (%d,%d,%d,%d)", sh, sw, got.N, got.C, got.H, got.W)
			}
			for n := 0; n < x.N; n++ {
				for c := 0; c < x.C; c++ {
					for oy := 0; oy < outH; oy++ {
						for ox := 0; ox < outW; ox++ {
							want := x.Data[x.Index(n, c, oy/sh, ox/sw)]
							if actual := got.Data[got.Index(n, c, oy, ox)]; actual != want {
								t.Fatalf("ResizeNearest(%dx%d, %q, %q) at (%d,%d,%d,%d) = 0x%04x, want 0x%04x",
									sh, sw, m[0], m[1], n, c, oy, ox, actual, want)
							}
						}
					}
				}
			}
			if sh == 1 && sw == 1 {
				got.Data[0] ^= 0xffff
				if got.Data[0] == x.Data[0] {
					t.Fatal("ResizeNearest 1x1 identity aliases input buffer")
				}
			}
		}
	}

	// Negative error checks
	halfShift := 1 << (bits.UintSize / 2)
	one := mkSeqTensor(t, 1, 1, 1, 1)
	errCases := []struct {
		name      string
		in        Tensor
		outH      int
		outW      int
		coordMode string
		nearMode  string
	}{
		{"invalid_tensor", Tensor{N: 1, C: 1, H: 2, W: 2, Data: make([]uint16, 1)}, 4, 4, "", ""},
		{"zero_outH", x, 0, 3, "", ""},
		{"neg_outW", x, 2, -3, "", ""},
		{"non_multiple_H", x, 3, 6, "", ""},
		{"non_multiple_W", x, 4, 5, "", ""},
		{"downsample_H", x, 1, 3, "", ""},
		{"asymmetric_rpf", x, 4, 6, "asymmetric", "round_prefer_floor"},
		{"asymmetric_rpc", x, 4, 6, "asymmetric", "round_prefer_ceil"},
		{"half_pixel_floor", x, 4, 6, "half_pixel", "floor"},
		{"half_pixel_ceil", x, 4, 6, "half_pixel", "ceil"},
		{"align_corners", x, 4, 6, "align_corners", "round_prefer_floor"},
		{"unknown_near", x, 4, 6, "half_pixel", "unknown"},
		{"overflow_out_elems", one, halfShift, halfShift, "", ""},
		{"crafted_wrapping_input", Tensor{N: 1, C: 1, H: math.MaxInt, W: math.MaxInt, Data: []uint16{0}}, math.MaxInt, math.MaxInt, "", ""},
	}
	for _, tc := range errCases {
		if _, err := ResizeNearest(tc.in, tc.outH, tc.outW, tc.coordMode, tc.nearMode); err == nil {
			t.Fatalf("ResizeNearest(%s): expected error, got nil", tc.name)
		}
	}
}

func TestResizeLinear(t *testing.T) {
	// 1. Exact dyadic 2x2 values on [[0, 4], [8, 12]] -> 4x4
	x22, err := NewTensor(1, 1, 2, 2)
	if err != nil {
		t.Fatal(err)
	}
	for i, v := range []float64{0, 4, 8, 12} {
		x22.Data[i] = fp16.FromFloat64(v)
	}

	wantHalfPixel2x := []float64{
		0, 1, 3, 4,
		2, 3, 5, 6,
		6, 7, 9, 10,
		8, 9, 11, 12,
	}
	for _, cm := range []string{"", "half_pixel", "HALF_PIXEL", "pytorch_half_pixel"} {
		got, err := ResizeLinear(x22, 4, 4, cm)
		if err != nil {
			t.Fatalf("ResizeLinear(4x4, %q) failed: %v", cm, err)
		}
		if got.H != 4 || got.W != 4 {
			t.Fatalf("ResizeLinear(4x4, %q) shape = (%d,%d)", cm, got.H, got.W)
		}
		for i, wv := range wantHalfPixel2x {
			want := fp16.FromFloat64(wv)
			if got.Data[i] != want {
				t.Fatalf("ResizeLinear(4x4, %q)[%d] = %g (0x%04x), want %g (0x%04x)",
					cm, i, fp16.ToFloat64(got.Data[i]), got.Data[i], wv, want)
			}
		}
	}

	wantAsym2x := []float64{
		0, 2, 4, 4,
		4, 6, 8, 8,
		8, 10, 12, 12,
		8, 10, 12, 12,
	}
	gotAsym, err := ResizeLinear(x22, 4, 4, "ASYMMETRIC")
	if err != nil {
		t.Fatalf("ResizeLinear(4x4, asymmetric) failed: %v", err)
	}
	for i, wv := range wantAsym2x {
		want := fp16.FromFloat64(wv)
		if gotAsym.Data[i] != want {
			t.Fatalf("ResizeLinear(4x4, asymmetric)[%d] = %g, want %g", i, fp16.ToFloat64(gotAsym.Data[i]), wv)
		}
	}

	// 2. 2x1 and 1x2 exact values
	got2x1, err := ResizeLinear(x22, 4, 2, "half_pixel")
	if err != nil {
		t.Fatalf("ResizeLinear(4x2, half_pixel) failed: %v", err)
	}
	for i, wv := range []float64{0, 4, 2, 6, 6, 10, 8, 12} {
		if got2x1.Data[i] != fp16.FromFloat64(wv) {
			t.Fatalf("ResizeLinear(4x2, half_pixel)[%d] = %g, want %g", i, fp16.ToFloat64(got2x1.Data[i]), wv)
		}
	}
	got1x2, err := ResizeLinear(x22, 2, 4, "asymmetric")
	if err != nil {
		t.Fatalf("ResizeLinear(2x4, asymmetric) failed: %v", err)
	}
	for i, wv := range []float64{0, 2, 4, 4, 8, 10, 12, 12} {
		if got1x2.Data[i] != fp16.FromFloat64(wv) {
			t.Fatalf("ResizeLinear(2x4, asymmetric)[%d] = %g, want %g", i, fp16.ToFloat64(got1x2.Data[i]), wv)
		}
	}

	// 3. outDim == 1: half_pixel averages all 4 pixels (=6.0), pytorch_half_pixel & asymmetric pick (0,0) (=0.0)
	gotHP1, err := ResizeLinear(x22, 1, 1, "half_pixel")
	if err != nil {
		t.Fatalf("ResizeLinear(1x1, half_pixel) failed: %v", err)
	}
	if gotHP1.Data[0] != fp16.FromFloat64(6.0) {
		t.Fatalf("ResizeLinear(1x1, half_pixel) = %g, want 6.0", fp16.ToFloat64(gotHP1.Data[0]))
	}
	for _, cm := range []string{"pytorch_half_pixel", "asymmetric"} {
		got1, err := ResizeLinear(x22, 1, 1, cm)
		if err != nil {
			t.Fatalf("ResizeLinear(1x1, %s) failed: %v", cm, err)
		}
		if got1.Data[0] != fp16.FromFloat64(0.0) {
			t.Fatalf("ResizeLinear(1x1, %s) = %g, want 0.0", cm, fp16.ToFloat64(got1.Data[0]))
		}
	}

	// 4. 1x1 identity preserves exact binary16 bit patterns (fast path) and does not alias
	xId := mkSeqTensor(t, 2, 2, 3, 4)
	xId.Data[0] = fp16.NegZero
	xId.Data[1] = 0x7e03
	xId.Data[2] = 0x0001
	for _, cm := range []string{"", "half_pixel", "pytorch_half_pixel", "asymmetric"} {
		gotId, err := ResizeLinear(xId, 3, 4, cm)
		if err != nil {
			t.Fatalf("ResizeLinear(identity, %q) failed: %v", cm, err)
		}
		for i := range xId.Data {
			if gotId.Data[i] != xId.Data[i] {
				t.Fatalf("ResizeLinear(identity, %q)[%d] = 0x%04x, want 0x%04x", cm, i, gotId.Data[i], xId.Data[i])
			}
		}
		gotId.Data[0] ^= 0xffff
		if gotId.Data[0] == xId.Data[0] {
			t.Fatalf("ResizeLinear(identity, %q) aliases input buffer", cm)
		}
	}

	// 5. General non-integer resize (inDim=1 -> 3 and multi-pixel 3x5 -> 5x7)
	x11, _ := NewTensor(1, 2, 1, 1)
	x11.Data[0] = fp16.FromFloat64(2.5)
	x11.Data[1] = fp16.FromFloat64(-1.25)
	for _, cm := range []string{"half_pixel", "pytorch_half_pixel", "asymmetric"} {
		got, err := ResizeLinear(x11, 3, 2, cm)
		if err != nil {
			t.Fatalf("ResizeLinear(1x1->3x2, %s) failed: %v", cm, err)
		}
		for oy := 0; oy < 3; oy++ {
			for ox := 0; ox < 2; ox++ {
				if got.Data[got.Index(0, 0, oy, ox)] != x11.Data[0] || got.Data[got.Index(0, 1, oy, ox)] != x11.Data[1] {
					t.Fatalf("ResizeLinear(1x1->3x2, %s) mismatch at (%d,%d)", cm, oy, ox)
				}
			}
		}
	}

	x35, err := NewTensor(2, 2, 3, 5)
	if err != nil {
		t.Fatal(err)
	}
	for n := 0; n < 2; n++ {
		for c := 0; c < 2; c++ {
			for iy := 0; iy < 3; iy++ {
				for ix := 0; ix < 5; ix++ {
					// Non-separable bilinear values (all exact in binary16)
					val := float64(n*3-c*2+iy*5-ix)*0.5 + float64(iy*ix)*0.25
					x35.Data[x35.Index(n, c, iy, ix)] = fp16.FromFloat64(val)
				}
			}
		}
	}
	analyticalCoord := func(o, inDim, outDim int, cm string) (int, int, float64) {
		var src float64
		switch cm {
		case "half_pixel":
			src = (float64(o)+0.5)*float64(inDim)/float64(outDim) - 0.5
		case "pytorch_half_pixel":
			if outDim > 1 {
				src = (float64(o)+0.5)*float64(inDim)/float64(outDim) - 0.5
			}
		case "asymmetric":
			src = float64(o) * float64(inDim) / float64(outDim)
		}
		if src < 0 {
			src = 0
		} else if maxC := float64(inDim - 1); src > maxC {
			src = maxC
		}
		i0 := int(math.Floor(src))
		i1 := i0 + 1
		if i1 >= inDim {
			i1 = inDim - 1
		}
		return i0, i1, src - float64(i0)
	}
	for _, cm := range []string{"half_pixel", "pytorch_half_pixel", "asymmetric"} {
		got, err := ResizeLinear(x35, 5, 7, cm)
		if err != nil {
			t.Fatalf("ResizeLinear(3x5->5x7, %s) failed: %v", cm, err)
		}
		if got.N != 2 || got.C != 2 || got.H != 5 || got.W != 7 {
			t.Fatalf("ResizeLinear(3x5->5x7, %s) shape = (%d,%d,%d,%d)", cm, got.N, got.C, got.H, got.W)
		}
		for n := 0; n < 2; n++ {
			for c := 0; c < 2; c++ {
				for oy := 0; oy < 5; oy++ {
					y0, y1, fy := analyticalCoord(oy, 3, 5, cm)
					for ox := 0; ox < 7; ox++ {
						x0, x1, fx := analyticalCoord(ox, 5, 7, cm)
						v00 := fp16.ToFloat64(x35.Data[x35.Index(n, c, y0, x0)])
						v01 := fp16.ToFloat64(x35.Data[x35.Index(n, c, y0, x1)])
						v10 := fp16.ToFloat64(x35.Data[x35.Index(n, c, y1, x0)])
						v11 := fp16.ToFloat64(x35.Data[x35.Index(n, c, y1, x1)])
						top := (1.0-fx)*v00 + fx*v01
						bot := (1.0-fx)*v10 + fx*v11
						want := fp16.FromFloat64((1.0-fy)*top + fy*bot)
						actual := got.Data[got.Index(n, c, oy, ox)]
						if actual != want {
							t.Fatalf("ResizeLinear(3x5->5x7, %s) at (%d,%d,%d,%d) = %g (0x%04x), want %g (0x%04x)",
								cm, n, c, oy, ox, fp16.ToFloat64(actual), actual, fp16.ToFloat64(want), want)
						}
					}
				}
			}
		}
	}

	// 6. +/-Inf and NaN zero-weight isolation tests (no 0.0*Inf or 0.0*NaN contamination)
	for _, infBits := range []uint16{fp16.PosInf, fp16.NegInf} {
		xInf11, _ := NewTensor(1, 1, 1, 1)
		xInf11.Data[0] = infBits
		for _, cm := range []string{"half_pixel", "pytorch_half_pixel", "asymmetric"} {
			got, err := ResizeLinear(xInf11, 2, 2, cm)
			if err != nil {
				t.Fatalf("ResizeLinear(1x1 0x%04x -> 2x2, %s) failed: %v", infBits, cm, err)
			}
			for i, b := range got.Data {
				if b != infBits {
					t.Fatalf("ResizeLinear(1x1 0x%04x -> 2x2, %s)[%d] = 0x%04x, want 0x%04x", infBits, cm, i, b, infBits)
				}
			}
		}
	}

	for _, tc := range []struct {
		name   string
		corner uint16
		isNaN  bool
	}{
		{"pos_inf", fp16.PosInf, false},
		{"neg_inf", fp16.NegInf, false},
		{"nan", fp16.QuietNaN, true},
	} {
		xCorner, _ := NewTensor(1, 1, 2, 2)
		xCorner.Data[0] = fp16.FromFloat64(1.0)
		xCorner.Data[1] = fp16.FromFloat64(2.0)
		xCorner.Data[2] = fp16.FromFloat64(3.0)
		xCorner.Data[3] = tc.corner

		// 2x2 [[1,2],[3,corner]] -> 1x1 under pytorch_half_pixel & asymmetric must read only (0,0)=1.0
		for _, cm := range []string{"pytorch_half_pixel", "asymmetric"} {
			got1, err := ResizeLinear(xCorner, 1, 1, cm)
			if err != nil {
				t.Fatalf("ResizeLinear(2x2 %s -> 1x1, %s) failed: %v", tc.name, cm, err)
			}
			if got1.Data[0] != fp16.FromFloat64(1.0) {
				t.Fatalf("ResizeLinear(2x2 %s -> 1x1, %s) = 0x%04x (%g), want 1.0",
					tc.name, cm, got1.Data[0], fp16.ToFloat64(got1.Data[0]))
			}
		}

		// 2x2 [[1,2],[3,corner]] -> 4x4 under asymmetric & half_pixel: finite pixels stay exact finite,
		// pixels with positive weight on (1,1) propagate corner (+/-Inf stays +/-Inf, NaN stays NaN).
		expectCorner := func(cm string, got Tensor, wantFinite []float64, isCornerMask []bool) {
			t.Helper()
			for i := 0; i < 16; i++ {
				if isCornerMask[i] {
					if tc.isNaN {
						if !fp16.IsNaN(got.Data[i]) {
							t.Fatalf("ResizeLinear(2x2 %s -> 4x4, %s)[%d] = 0x%04x, want NaN", tc.name, cm, i, got.Data[i])
						}
					} else if got.Data[i] != tc.corner {
						t.Fatalf("ResizeLinear(2x2 %s -> 4x4, %s)[%d] = 0x%04x, want 0x%04x", tc.name, cm, i, got.Data[i], tc.corner)
					}
				} else {
					want := fp16.FromFloat64(wantFinite[i])
					if got.Data[i] != want {
						t.Fatalf("ResizeLinear(2x2 %s -> 4x4, %s)[%d] = 0x%04x (%g), want 0x%04x (%g)",
							tc.name, cm, i, got.Data[i], fp16.ToFloat64(got.Data[i]), want, wantFinite[i])
					}
				}
			}
		}

		cornerMask4x4 := []bool{
			false, false, false, false,
			false, true, true, true,
			false, true, true, true,
			false, true, true, true,
		}
		gotAsymCorner, err := ResizeLinear(xCorner, 4, 4, "asymmetric")
		if err != nil {
			t.Fatalf("ResizeLinear(2x2 %s -> 4x4, asymmetric) failed: %v", tc.name, err)
		}
		expectCorner("asymmetric", gotAsymCorner, []float64{
			1.0, 1.5, 2.0, 2.0,
			2.0, 0, 0, 0,
			3.0, 0, 0, 0,
			3.0, 0, 0, 0,
		}, cornerMask4x4)

		gotHPCorner, err := ResizeLinear(xCorner, 4, 4, "half_pixel")
		if err != nil {
			t.Fatalf("ResizeLinear(2x2 %s -> 4x4, half_pixel) failed: %v", tc.name, err)
		}
		expectCorner("half_pixel", gotHPCorner, []float64{
			1.0, 1.25, 1.75, 2.0,
			1.5, 0, 0, 0,
			2.5, 0, 0, 0,
			3.0, 0, 0, 0,
		}, cornerMask4x4)
	}

	// 7. Negative error checks
	halfShift := 1 << (bits.UintSize / 2)
	errCases := []struct {
		name      string
		in        Tensor
		outH      int
		outW      int
		coordMode string
	}{
		{"invalid_tensor", Tensor{N: 1, C: 1, H: 2, W: 2, Data: make([]uint16, 2)}, 4, 4, ""},
		{"zero_outH", x22, 0, 4, ""},
		{"neg_outW", x22, 4, -1, ""},
		{"align_corners", x22, 4, 4, "align_corners"},
		{"unknown_coord", x22, 4, 4, "tf_crop_and_resize"},
		{"overflow_out_elems", x11, halfShift, halfShift, "half_pixel"},
		{"crafted_wrapping_input", Tensor{N: 1, C: 1, H: math.MaxInt, W: math.MaxInt, Data: []uint16{0}}, 2, 2, "half_pixel"},
	}
	for _, tc := range errCases {
		if _, err := ResizeLinear(tc.in, tc.outH, tc.outW, tc.coordMode); err == nil {
			t.Fatalf("ResizeLinear(%s): expected error, got nil", tc.name)
		}
	}
}
