package ref

import (
	"math"
	"math/bits"
	"testing"

	"github.com/aurora-silicon/vane/internal/fp16"
)

func makeDetF16(n int, scale float64, seed int) []uint16 {
	out := make([]uint16, n)
	for i := 0; i < n; i++ {
		k := ((i*17 + seed*13) % 19) - 9
		out[i] = fp16.FromFloat64(float64(k) * scale)
	}
	return out
}

func makeDetTensor(n, c, h, w int, scale float64, seed int) Tensor {
	t, _ := NewTensor(n, c, h, w)
	copy(t.Data, makeDetF16(len(t.Data), scale, seed))
	return t
}

// scatterConvTransposeRef computes ONNX ConvTranspose via the forward scatter formulation:
// each input pixel (ic, ih, iw) scatters X * W[ic, ocg, kh, kw] to (ih*sH + kh*dH - pT, iw*sW + kw*dW - pL).
// This is an independent mathematical formulation from the gather loop in ConvTranspose2d.
func scatterConvTransposeRef(x Tensor, w, b []uint16, spec ConvTransposeSpec) Tensor {
	sh, sw := spec.SH, spec.SW
	if sh == 0 {
		sh = 1
	}
	if sw == 0 {
		sw = 1
	}
	dh, dw := spec.DH, spec.DW
	if dh == 0 {
		dh = 1
	}
	if dw == 0 {
		dw = 1
	}
	gCount := spec.Group
	if gCount == 0 {
		gCount = 1
	}
	cinG := x.C / gCount
	coutG := spec.Cout / gCount
	ekH := (spec.KH-1)*dh + 1
	ekW := (spec.KW-1)*dw + 1
	hOut := sh*(x.H-1) + spec.OpH + ekH - spec.PT - spec.PB
	wOut := sw*(x.W-1) + spec.OpW + ekW - spec.PL - spec.PR

	acc := make([]float64, x.N*spec.Cout*hOut*wOut)
	out, _ := NewTensor(x.N, spec.Cout, hOut, wOut)
	if b != nil {
		for n := 0; n < x.N; n++ {
			for oc := 0; oc < spec.Cout; oc++ {
				bv := fp16.ToFloat64(b[oc])
				for oh := 0; oh < hOut; oh++ {
					for ow := 0; ow < wOut; ow++ {
						acc[out.Index(n, oc, oh, ow)] = bv
					}
				}
			}
		}
	}
	for n := 0; n < x.N; n++ {
		for g := 0; g < gCount; g++ {
			for icg := 0; icg < cinG; icg++ {
				ic := g*cinG + icg
				for ih := 0; ih < x.H; ih++ {
					for iw := 0; iw < x.W; iw++ {
						xv := fp16.ToFloat64(x.Data[x.Index(n, ic, ih, iw)])
						for ocg := 0; ocg < coutG; ocg++ {
							oc := g*coutG + ocg
							for kh := 0; kh < spec.KH; kh++ {
								oh := ih*sh + kh*dh - spec.PT
								if oh < 0 || oh >= hOut {
									continue
								}
								for kw := 0; kw < spec.KW; kw++ {
									ow := iw*sw + kw*dw - spec.PL
									if ow < 0 || ow >= wOut {
										continue
									}
									wv := fp16.ToFloat64(w[((ic*coutG+ocg)*spec.KH+kh)*spec.KW+kw])
									acc[out.Index(n, oc, oh, ow)] += xv * wv
								}
							}
						}
					}
				}
			}
		}
	}
	for i, v := range acc {
		out.Data[i] = fp16.FromFloat64(v)
	}
	return out
}

func TestConvTranspose2dConfigs(t *testing.T) {
	cases := []struct {
		name         string
		n, cin, h, w int
		spec         ConvTransposeSpec
		withBias     bool
		wantH, wantW int
	}{
		{
			name: "k2_s2_p0_nonsquare_bias",
			n:    1, cin: 3, h: 4, w: 6,
			spec:     ConvTransposeSpec{Cout: 4, KH: 2, KW: 2, SH: 2, SW: 2},
			withBias: true, wantH: 8, wantW: 12,
		},
		{
			name: "k4_s2_p1_bias",
			n:    1, cin: 4, h: 5, w: 5,
			spec:     ConvTransposeSpec{Cout: 3, KH: 4, KW: 4, SH: 2, SW: 2, PT: 1, PL: 1, PB: 1, PR: 1},
			withBias: true, wantH: 10, wantW: 10,
		},
		{
			name: "k3_s2_p1_op1_bias",
			n:    1, cin: 3, h: 4, w: 5,
			spec:     ConvTransposeSpec{Cout: 4, KH: 3, KW: 3, SH: 2, SW: 2, PT: 1, PL: 1, PB: 1, PR: 1, OpH: 1, OpW: 1},
			withBias: true, wantH: 8, wantW: 10,
		},
		{
			name: "k3_s2_p1_op0_odd",
			n:    1, cin: 3, h: 4, w: 5,
			spec:     ConvTransposeSpec{Cout: 4, KH: 3, KW: 3, SH: 2, SW: 2, PT: 1, PL: 1, PB: 1, PR: 1},
			withBias: true, wantH: 7, wantW: 9,
		},
		{
			name: "k3_s2_p0_op0_boundary_2h_plus_1",
			n:    1, cin: 2, h: 4, w: 3,
			spec:     ConvTransposeSpec{Cout: 3, KH: 3, KW: 3, SH: 2, SW: 2},
			withBias: true, wantH: 9, wantW: 7,
		},
		{
			name: "k3_s1_p1_flipped_kernel",
			n:    1, cin: 3, h: 5, w: 6,
			spec:     ConvTransposeSpec{Cout: 4, KH: 3, KW: 3, SH: 1, SW: 1, PT: 1, PL: 1, PB: 1, PR: 1},
			withBias: true, wantH: 5, wantW: 6,
		},
		{
			name: "grouped_g2_s2_k4_p1",
			n:    1, cin: 4, h: 4, w: 5,
			spec:     ConvTransposeSpec{Cout: 6, KH: 4, KW: 4, SH: 2, SW: 2, PT: 1, PL: 1, PB: 1, PR: 1, Group: 2},
			withBias: true, wantH: 8, wantW: 10,
		},
		{
			name: "depthwise_s2_k2_p0",
			n:    1, cin: 4, h: 4, w: 5,
			spec:     ConvTransposeSpec{Cout: 4, KH: 2, KW: 2, SH: 2, SW: 2, Group: 4},
			withBias: true, wantH: 8, wantW: 10,
		},
		{
			name: "s3_k3_p0",
			n:    1, cin: 2, h: 3, w: 4,
			spec:     ConvTransposeSpec{Cout: 3, KH: 3, KW: 3, SH: 3, SW: 3},
			withBias: false, wantH: 9, wantW: 12,
		},
		{
			name: "dilated_d2_k3_s1_p2",
			n:    1, cin: 2, h: 5, w: 5,
			spec:     ConvTransposeSpec{Cout: 3, KH: 3, KW: 3, SH: 1, SW: 1, DH: 2, DW: 2, PT: 2, PL: 2, PB: 2, PR: 2},
			withBias: true, wantH: 5, wantW: 5,
		},
		{
			name: "asymmetric_stride_2x1_batched",
			n:    2, cin: 2, h: 3, w: 4,
			spec:     ConvTransposeSpec{Cout: 3, KH: 2, KW: 3, SH: 2, SW: 1, PT: 0, PL: 1, PB: 0, PR: 1},
			withBias: true, wantH: 6, wantW: 4,
		},
	}

	for idx, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			x := makeDetTensor(tc.n, tc.cin, tc.h, tc.w, 0.125, idx+1)
			gCount := tc.spec.Group
			if gCount == 0 {
				gCount = 1
			}
			coutG := tc.spec.Cout / gCount
			w := makeDetF16(tc.cin*coutG*tc.spec.KH*tc.spec.KW, 0.0625, idx+10)
			var b []uint16
			if tc.withBias {
				b = makeDetF16(tc.spec.Cout, 0.125, idx+20)
			}

			gotF, err := ConvTranspose2d(x, w, b, tc.spec)
			if err != nil {
				t.Fatalf("ConvTranspose2d failed: %v", err)
			}
			if gotF.N != tc.n || gotF.C != tc.spec.Cout || gotF.H != tc.wantH || gotF.W != tc.wantW {
				t.Fatalf("shape mismatch: got (%d,%d,%d,%d), want (%d,%d,%d,%d)",
					gotF.N, gotF.C, gotF.H, gotF.W, tc.n, tc.spec.Cout, tc.wantH, tc.wantW)
			}

			wantScatter := scatterConvTransposeRef(x, w, b, tc.spec)
			for i := range wantScatter.Data {
				if gotF.Data[i] != wantScatter.Data[i] {
					gf := fp16.ToFloat64(gotF.Data[i])
					wf := fp16.ToFloat64(wantScatter.Data[i])
					if math.Abs(gf-wf) > 1e-3 {
						t.Fatalf("scatter mismatch at %d: got=%v (0x%04x) want=%v (0x%04x)",
							i, gf, gotF.Data[i], wf, wantScatter.Data[i])
					}
				}
			}

			gotQ, err := ConvTranspose2dQ1516(x, w, b, tc.spec)
			if err != nil {
				t.Fatalf("ConvTranspose2dQ1516 failed: %v", err)
			}
			cmp, err := CompareFP16(gotQ.Data, gotF.Data, 2e-3, 2e-3, nil)
			if err != nil || !cmp.Passed {
				t.Fatalf("Q15.16 vs F64 mismatch: err=%v cmp=%+v", err, cmp)
			}
		})
	}
}

func TestConvTranspose2dMatchesPolyphaseConvAndD2S(t *testing.T) {
	// For k=2, s=2, p=0: ConvTranspose(X, W[Cin, Cout, 2, 2], B) == DepthToSpace(Conv1x1(X, W_poly), b=2, "DCR")
	cin, cout, h, w := 3, 4, 4, 5
	x := makeDetTensor(1, cin, h, w, 0.25, 1)
	wCT := makeDetF16(cin*cout*4, 0.125, 2)
	bCT := makeDetF16(cout, 0.25, 3)

	gotCT, err := ConvTranspose2d(x, wCT, bCT, ConvTransposeSpec{Cout: cout, KH: 2, KW: 2, SH: 2, SW: 2})
	if err != nil {
		t.Fatalf("ConvTranspose2d failed: %v", err)
	}

	wPoly := make([]uint16, 4*cout*cin)
	bPoly := make([]uint16, 4*cout)
	for by := 0; by < 2; by++ {
		for bx := 0; bx < 2; bx++ {
			for oc := 0; oc < cout; oc++ {
				ocPoly := (by*2+bx)*cout + oc
				bPoly[ocPoly] = bCT[oc]
				for ic := 0; ic < cin; ic++ {
					wPoly[ocPoly*cin+ic] = wCT[((ic*cout+oc)*2+by)*2+bx]
				}
			}
		}
	}
	mid, err := Conv2d1x1(x, wPoly, 4*cout, bPoly, false)
	if err != nil {
		t.Fatalf("Conv2d1x1 failed: %v", err)
	}
	wantD2S, err := DepthToSpace(mid, 2, "DCR")
	if err != nil {
		t.Fatalf("DepthToSpace failed: %v", err)
	}
	for i := range wantD2S.Data {
		if gotCT.Data[i] != wantD2S.Data[i] {
			t.Fatalf("bit-exact polyphase mismatch at %d: got 0x%04x, want 0x%04x", i, gotCT.Data[i], wantD2S.Data[i])
		}
	}
}

func TestConvTranspose2dQ1516TapOrderStickyOverflow(t *testing.T) {
	f200 := fp16.FromFloat64(200)
	f100 := fp16.FromFloat64(100)
	fNeg100 := fp16.FromFloat64(-100)
	const (
		want20000 uint16 = 0x74e2
		wantInf   uint16 = 0x7c00
	)

	makeFilled3x3 := func(v uint16) Tensor {
		x, err := NewTensor(1, 1, 3, 3)
		if err != nil {
			t.Fatalf("NewTensor failed: %v", err)
		}
		for i := range x.Data {
			x.Data[i] = v
		}
		return x
	}

	t.Run("stride1_center_col_pos_pos_neg_finite", func(t *testing.T) {
		x := makeFilled3x3(f200)
		// 3x3 ConvTranspose kernel with center column [100, 100, -100] and zero elsewhere.
		wCT := make([]uint16, 9)
		wCT[0*3+1] = f100
		wCT[1*3+1] = f100
		wCT[2*3+1] = fNeg100

		// Rotated 180-degree kernel as emitted by Lower.lean for s=1, d=1, pads=[1,1,1,1].
		wRot := make([]uint16, 9)
		for kh := 0; kh < 3; kh++ {
			for kw := 0; kw < 3; kw++ {
				wRot[(2-kh)*3+(2-kw)] = wCT[kh*3+kw]
			}
		}

		gotCT, err := ConvTranspose2dQ1516(x, wCT, nil, ConvTransposeSpec{
			Cout: 1, KH: 3, KW: 3, SH: 1, SW: 1, DH: 1, DW: 1, PT: 1, PL: 1, PB: 1, PR: 1,
		})
		if err != nil {
			t.Fatalf("ConvTranspose2dQ1516 failed: %v", err)
		}
		wantConv, err := Conv2d3x3Q1516(x, wRot, 1, nil, 1, "same", 1, false)
		if err != nil {
			t.Fatalf("Conv2d3x3Q1516 failed: %v", err)
		}
		for i := range wantConv.Data {
			if gotCT.Data[i] != wantConv.Data[i] {
				t.Fatalf("pixel %d mismatch: ConvTranspose2dQ1516=0x%04x != Conv2d3x3Q1516=0x%04x",
					i, gotCT.Data[i], wantConv.Data[i])
			}
		}
		if gotCenter := gotCT.Data[gotCT.Index(0, 0, 1, 1)]; gotCenter != want20000 {
			t.Fatalf("center pixel (1,1): got 0x%04x, want 0x%04x (20000)", gotCenter, want20000)
		}
	})

	t.Run("stride1_center_col_neg_pos_pos_overflow", func(t *testing.T) {
		x := makeFilled3x3(f200)
		// Mirror case: center column [-100, 100, 100] overflows +Inf in reverse (kh, kw) order.
		wCT := make([]uint16, 9)
		wCT[0*3+1] = fNeg100
		wCT[1*3+1] = f100
		wCT[2*3+1] = f100

		wRot := make([]uint16, 9)
		for kh := 0; kh < 3; kh++ {
			for kw := 0; kw < 3; kw++ {
				wRot[(2-kh)*3+(2-kw)] = wCT[kh*3+kw]
			}
		}

		gotCT, err := ConvTranspose2dQ1516(x, wCT, nil, ConvTransposeSpec{
			Cout: 1, KH: 3, KW: 3, SH: 1, SW: 1, DH: 1, DW: 1, PT: 1, PL: 1, PB: 1, PR: 1,
		})
		if err != nil {
			t.Fatalf("ConvTranspose2dQ1516 failed: %v", err)
		}
		wantConv, err := Conv2d3x3Q1516(x, wRot, 1, nil, 1, "same", 1, false)
		if err != nil {
			t.Fatalf("Conv2d3x3Q1516 failed: %v", err)
		}
		for i := range wantConv.Data {
			if gotCT.Data[i] != wantConv.Data[i] {
				t.Fatalf("pixel %d mismatch: ConvTranspose2dQ1516=0x%04x != Conv2d3x3Q1516=0x%04x",
					i, gotCT.Data[i], wantConv.Data[i])
			}
		}
		if gotCenter := gotCT.Data[gotCT.Index(0, 0, 1, 1)]; gotCenter != wantInf {
			t.Fatalf("center pixel (1,1): got 0x%04x, want 0x%04x (+Inf)", gotCenter, wantInf)
		}
	})

	t.Run("strided_polyphase_k4_s2_p1_sticky_overflow", func(t *testing.T) {
		x := makeFilled3x3(f200)
		// k=4, s=2, p=1 lowers to a 3x3 same-padded 4-channel polyphase conv + DepthToSpace(2, "DCR").
		// Craft taps across three phases to exercise kh-order, kw-order, and mirror sticky overflow:
		// - phase (by=0, bx=0) uses ky in {1,3}, kx in {1,3}:
		//   reverse order visits (3,1)=-100, (1,3)=+100, (1,1)=+100 -> 20000 (0x74e2); forward overflows.
		// - phase (by=0, bx=1) uses ky in {1,3}, kx in {0,2}:
		//   reverse order visits (3,2)=+100, (1,2)=-100, (1,0)=+100 -> 20000 (0x74e2); forward kw overflows.
		// - phase (by=1, bx=1) uses ky in {0,2}, kx in {0,2}:
		//   reverse order visits (2,2)=+100, (2,0)=+100, (0,2)=-100 -> +Inf (0x7c00); forward stays finite.
		wCT := make([]uint16, 16)
		wCT[3*4+1] = fNeg100
		wCT[1*4+3] = f100
		wCT[1*4+1] = f100

		wCT[3*4+2] = f100
		wCT[1*4+2] = fNeg100
		wCT[1*4+0] = f100

		wCT[2*4+2] = f100
		wCT[2*4+0] = f100
		wCT[0*4+2] = fNeg100

		// Pack the exact 3x3 polyphase kernel [4, 1, 3, 3] matching Lower.lean (DCR order).
		wPoly := make([]uint16, 4*9)
		for by := 0; by < 2; by++ {
			for ky := 0; ky < 4; ky++ {
				numH := by + 1 - ky
				if numH%2 != 0 {
					continue
				}
				pky := numH/2 + 1
				for bx := 0; bx < 2; bx++ {
					for kx := 0; kx < 4; kx++ {
						numW := bx + 1 - kx
						if numW%2 != 0 {
							continue
						}
						pkx := numW/2 + 1
						ocPoly := by*2 + bx
						wPoly[(ocPoly*3+pky)*3+pkx] = wCT[ky*4+kx]
					}
				}
			}
		}

		gotCT, err := ConvTranspose2dQ1516(x, wCT, nil, ConvTransposeSpec{
			Cout: 1, KH: 4, KW: 4, SH: 2, SW: 2, DH: 1, DW: 1, PT: 1, PL: 1, PB: 1, PR: 1,
		})
		if err != nil {
			t.Fatalf("ConvTranspose2dQ1516 failed: %v", err)
		}
		mid, err := Conv2d3x3Q1516(x, wPoly, 4, nil, 1, "same", 1, false)
		if err != nil {
			t.Fatalf("Conv2d3x3Q1516 failed: %v", err)
		}
		wantD2S, err := DepthToSpace(mid, 2, "DCR")
		if err != nil {
			t.Fatalf("DepthToSpace failed: %v", err)
		}
		if len(gotCT.Data) != len(wantD2S.Data) {
			t.Fatalf("length mismatch: got %d, want %d", len(gotCT.Data), len(wantD2S.Data))
		}
		for i := range wantD2S.Data {
			if gotCT.Data[i] != wantD2S.Data[i] {
				t.Fatalf("strided polyphase mismatch at %d: ConvTranspose2dQ1516=0x%04x != D2S(Conv2d3x3Q1516)=0x%04x",
					i, gotCT.Data[i], wantD2S.Data[i])
			}
		}
		if got := gotCT.Data[gotCT.Index(0, 0, 2, 2)]; got != want20000 {
			t.Fatalf("phase (0,0) pixel (2,2): got 0x%04x, want 0x%04x (20000)", got, want20000)
		}
		if got := gotCT.Data[gotCT.Index(0, 0, 2, 3)]; got != want20000 {
			t.Fatalf("phase (0,1) pixel (2,3): got 0x%04x, want 0x%04x (20000)", got, want20000)
		}
		if got := gotCT.Data[gotCT.Index(0, 0, 3, 3)]; got != wantInf {
			t.Fatalf("phase (1,1) pixel (3,3): got 0x%04x, want 0x%04x (+Inf)", got, wantInf)
		}
	})
}

func TestConvTranspose2dErrors(t *testing.T) {
	x := makeDetTensor(1, 4, 4, 4, 0.25, 1)
	wValid := makeDetF16(4*4*4, 0.125, 2)

	badCases := []struct {
		name string
		w, b []uint16
		spec ConvTransposeSpec
	}{
		{"zero_cout", wValid, nil, ConvTransposeSpec{Cout: 0, KH: 2, KW: 2}},
		{"zero_kernel", wValid, nil, ConvTransposeSpec{Cout: 4, KH: 0, KW: 2}},
		{"neg_stride", wValid, nil, ConvTransposeSpec{Cout: 4, KH: 2, KW: 2, SH: -1, SW: 2}},
		{"neg_dilation", wValid, nil, ConvTransposeSpec{Cout: 4, KH: 2, KW: 2, DH: -1, DW: 1}},
		{"neg_pad", wValid, nil, ConvTransposeSpec{Cout: 4, KH: 2, KW: 2, PT: -1}},
		{"invalid_output_padding_ge_stride", wValid, nil, ConvTransposeSpec{Cout: 4, KH: 2, KW: 2, SH: 2, SW: 2, OpH: 2}},
		{"neg_output_padding", wValid, nil, ConvTransposeSpec{Cout: 4, KH: 2, KW: 2, SH: 2, SW: 2, OpW: -1}},
		{"bad_group_divisibility", wValid, nil, ConvTransposeSpec{Cout: 4, KH: 2, KW: 2, Group: 3}},
		{"wrong_weight_len", wValid[:10], nil, ConvTransposeSpec{Cout: 4, KH: 2, KW: 2}},
		{"wrong_bias_len", wValid, make([]uint16, 3), ConvTransposeSpec{Cout: 4, KH: 2, KW: 2}},
		{"non_positive_out_shape", wValid, nil, ConvTransposeSpec{Cout: 4, KH: 2, KW: 2, PT: 10, PB: 10}},
	}
	for _, bc := range badCases {
		if _, err := ConvTranspose2d(x, bc.w, bc.b, bc.spec); err == nil {
			t.Fatalf("expected ConvTranspose2d error for %s", bc.name)
		}
		if _, err := ConvTranspose2dQ1516(x, bc.w, bc.b, bc.spec); err == nil {
			t.Fatalf("expected ConvTranspose2dQ1516 error for %s", bc.name)
		}
	}
}

func TestConvTranspose2dOverflow(t *testing.T) {
	halfShift := 1 << (bits.UintSize / 2) // 1 << 32 on 64-bit (product wraps to 0)
	x1x1 := makeDetTensor(1, 1, 1, 1, 0.25, 1)
	x2x2 := makeDetTensor(1, 1, 2, 2, 0.25, 2)
	x3x3 := makeDetTensor(1, 1, 3, 3, 0.25, 3)
	w1 := makeDetF16(1, 0.125, 4)
	w2 := makeDetF16(2, 0.125, 5)
	w3 := makeDetF16(3, 0.125, 6)

	cases := []struct {
		name string
		x    Tensor
		w    []uint16
		spec ConvTransposeSpec
	}{
		{
			name: "weight_len_kh_kw_wrap_to_zero",
			x:    x2x2,
			w:    []uint16{},
			spec: ConvTransposeSpec{Cout: 1, KH: halfShift, KW: halfShift},
		},
		{
			name: "weight_len_kh_kw_wrap_to_one",
			x:    x1x1,
			w:    w1,
			spec: ConvTransposeSpec{Cout: 1, KH: math.MaxInt, KW: math.MaxInt},
		},
		{
			name: "weight_len_cout_kh_wrap_to_zero",
			x:    x1x1,
			w:    []uint16{},
			spec: ConvTransposeSpec{Cout: halfShift, KH: halfShift, KW: 1},
		},
		{
			name: "stride_h_maxint_x_h_2",
			x:    x2x2,
			w:    w1,
			spec: ConvTransposeSpec{Cout: 1, KH: 1, KW: 1, SH: math.MaxInt, SW: 1},
		},
		{
			name: "stride_h_maxint_x_h_3",
			x:    x3x3,
			w:    w1,
			spec: ConvTransposeSpec{Cout: 1, KH: 1, KW: 1, SH: math.MaxInt, SW: 1},
		},
		{
			name: "stride_w_maxint_x_w_2",
			x:    x2x2,
			w:    w1,
			spec: ConvTransposeSpec{Cout: 1, KH: 1, KW: 1, SH: 1, SW: math.MaxInt},
		},
		{
			name: "dilation_h_maxint_kh_2",
			x:    x1x1,
			w:    w2,
			spec: ConvTransposeSpec{Cout: 1, KH: 2, KW: 1, DH: math.MaxInt, DW: 1},
		},
		{
			name: "dilation_h_maxint_kh_3",
			x:    x1x1,
			w:    w3,
			spec: ConvTransposeSpec{Cout: 1, KH: 3, KW: 1, DH: math.MaxInt, DW: 1},
		},
		{
			name: "dilation_w_maxint_kw_2",
			x:    x1x1,
			w:    w2,
			spec: ConvTransposeSpec{Cout: 1, KH: 1, KW: 2, DH: 1, DW: math.MaxInt},
		},
		{
			name: "pt_maxint_with_huge_sh_and_oph",
			x:    x2x2,
			w:    w1,
			spec: ConvTransposeSpec{Cout: 1, KH: 1, KW: 1, SH: math.MaxInt, SW: 1, OpH: math.MaxInt - 1, PT: math.MaxInt},
		},
		{
			name: "pt_maxint_with_sh_maxint_kh_2",
			x:    x2x2,
			w:    w2,
			spec: ConvTransposeSpec{Cout: 1, KH: 2, KW: 1, SH: math.MaxInt, SW: 1, PT: math.MaxInt},
		},
		{
			name: "pl_maxint_with_huge_sw_and_opw",
			x:    x2x2,
			w:    w1,
			spec: ConvTransposeSpec{Cout: 1, KH: 1, KW: 1, SH: 1, SW: math.MaxInt, OpW: math.MaxInt - 1, PL: math.MaxInt},
		},
		{
			name: "pt_and_pb_maxint_sub_underflow_wrap_positive",
			x:    x1x1,
			w:    w1,
			spec: ConvTransposeSpec{Cout: 1, KH: 1, KW: 1, PT: math.MaxInt, PB: math.MaxInt},
		},
		{
			name: "output_tensor_elems_overflow",
			x:    x2x2,
			w:    w1,
			spec: ConvTransposeSpec{Cout: 1, KH: 1, KW: 1, SH: halfShift, SW: halfShift},
		},
		{
			name: "input_tensor_elems_wrap_to_zero",
			x:    Tensor{N: 1, C: 1, H: halfShift, W: halfShift, Data: nil},
			w:    w1,
			spec: ConvTransposeSpec{Cout: 1, KH: 1, KW: 1},
		},
	}

	for _, tc := range cases {
		t.Run(tc.name, func(t *testing.T) {
			if _, err := ConvTranspose2d(tc.x, tc.w, nil, tc.spec); err == nil {
				t.Fatalf("ConvTranspose2d(%s): expected error, got nil", tc.name)
			}
			if _, err := ConvTranspose2dQ1516(tc.x, tc.w, nil, tc.spec); err == nil {
				t.Fatalf("ConvTranspose2dQ1516(%s): expected error, got nil", tc.name)
			}
		})
	}
}
