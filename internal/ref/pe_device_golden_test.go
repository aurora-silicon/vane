package ref

import (
	"testing"

	"github.com/aurora-silicon/vane/internal/fp16"
)

// Device-derived golden values for PE rounding. Source: device probe of 2026-11-29 on an
// M4 Air (H16) and an M5 Air (H17), whose outputs were byte-identical. The PE rounds subnormal
// results twice: to an 11-bit significand at their own exponent, then onto the 2^-24 grid,
// both ties away from zero (fp16.RNA16PE).

// peEdgeGolden lists every one of the 32 distinct edge input words with the device output
// of one-source abs and square.
var peEdgeGolden = []struct{ in, abs, square uint16 }{
	{0x0000, 0x0000, 0x0000},
	{0x0001, 0x0001, 0x0000},
	{0x03ff, 0x03ff, 0x0000},
	{0x0400, 0x0400, 0x0000},
	{0x3800, 0x3800, 0x3400},
	{0x3c00, 0x3c00, 0x3c00},
	{0x3c01, 0x3c01, 0x3c02},
	{0x3e00, 0x3e00, 0x4080},
	{0x4000, 0x4000, 0x4400},
	{0x4200, 0x4200, 0x4880},
	{0x4900, 0x4900, 0x5640},
	{0x5640, 0x5640, 0x70e2},
	{0x7bff, 0x7bff, 0x7c00},
	{0x7c00, 0x7c00, 0x7c00},
	{0x7d00, 0x7c00, 0x7c00},
	{0x7e00, 0x7c00, 0x7c00},
	{0x7fff, 0x7c00, 0x7c00},
	{0x8000, 0x0000, 0x0000},
	{0x8001, 0x0001, 0x0000},
	{0x83ff, 0x03ff, 0x0000},
	{0x8400, 0x0400, 0x0000},
	{0xb800, 0x3800, 0x3400},
	{0xbc00, 0x3c00, 0x3c00},
	{0xbc01, 0x3c01, 0x3c02},
	{0xbe00, 0x3e00, 0x4080},
	{0xc000, 0x4000, 0x4400},
	{0xc200, 0x4200, 0x4880},
	{0xc900, 0x4900, 0x5640},
	{0xd640, 0x5640, 0x70e2},
	{0xfbff, 0x7bff, 0x7c00},
	{0xfc00, 0x7c00, 0x7c00},
	{0xfd00, 0x7c00, 0x7c00},
}

// peSquareTwoStepGolden lists all 31 square inputs from the probe where one-step rounding of
// the exact square differs from the device.
var peSquareTwoStepGolden = []struct{ in, oneStep, device uint16 }{
	{0x14a3, 0x0015, 0x0016},
	{0x1784, 0x0038, 0x0039},
	{0x186e, 0x004e, 0x004f},
	{0x1c3f, 0x0120, 0x0121},
	{0x1c7f, 0x0143, 0x0144},
	{0x1ce2, 0x017d, 0x017e},
	{0x1cef, 0x0185, 0x0186},
	{0x1d39, 0x01b4, 0x01b5},
	{0x1e2c, 0x0261, 0x0262},
	{0x1e48, 0x0277, 0x0278},
	{0x1e5b, 0x0286, 0x0287},
	{0x1e74, 0x029a, 0x029b},
	{0x1f31, 0x033b, 0x033c},
	{0x1f51, 0x0358, 0x0359},
	{0x1f5d, 0x0363, 0x0364},
	{0x1f5f, 0x0365, 0x0366},
	{0x1f6b, 0x0370, 0x0371},
	{0x1fb5, 0x03b6, 0x03b7},
	{0x992f, 0x006b, 0x006c},
	{0x9c4e, 0x0128, 0x0129},
	{0x9c6d, 0x0139, 0x013a},
	{0x9cf7, 0x018a, 0x018b},
	{0x9db8, 0x020b, 0x020c},
	{0x9ddc, 0x0225, 0x0226},
	{0x9df7, 0x0239, 0x023a},
	{0x9e35, 0x0268, 0x0269},
	{0x9e5f, 0x0289, 0x028a},
	{0x9eb1, 0x02cc, 0x02cd},
	{0x9f3b, 0x0344, 0x0345},
	{0x9fb2, 0x03b3, 0x03b4},
	{0x9fd5, 0x03d5, 0x03d6},
}

func TestPeUnaryDeviceEdgeGolden(t *testing.T) {
	x := Tensor{N: 1, C: 1, H: 1, W: len(peEdgeGolden), Data: make([]uint16, len(peEdgeGolden))}
	for i, g := range peEdgeGolden {
		x.Data[i] = g.in
	}
	yAbs, err := PeUnary("abs", x)
	if err != nil {
		t.Fatalf("PeUnary(abs): %v", err)
	}
	ySq, err := PeUnary("square", x)
	if err != nil {
		t.Fatalf("PeUnary(square): %v", err)
	}
	for i, g := range peEdgeGolden {
		if yAbs.Data[i] != g.abs {
			t.Errorf("abs(0x%04x) = 0x%04x, device 0x%04x", g.in, yAbs.Data[i], g.abs)
		}
		if ySq.Data[i] != g.square {
			t.Errorf("square(0x%04x) = 0x%04x, device 0x%04x", g.in, ySq.Data[i], g.square)
		}
	}
}

func TestPeUnarySquareSubnormalTwoStepGolden(t *testing.T) {
	x := Tensor{N: 1, C: 1, H: 1, W: len(peSquareTwoStepGolden), Data: make([]uint16, len(peSquareTwoStepGolden))}
	for i, g := range peSquareTwoStepGolden {
		x.Data[i] = g.in
	}
	y, err := PeUnary("square", x)
	if err != nil {
		t.Fatalf("PeUnary(square): %v", err)
	}
	for i, g := range peSquareTwoStepGolden {
		if y.Data[i] != g.device {
			t.Errorf("square(0x%04x) = 0x%04x, device 0x%04x", g.in, y.Data[i], g.device)
		}
		// Guard the golden data itself: these are exactly the inputs where one-step
		// rounding of the exact square is wrong.
		v := fp16.ValInH17(g.in)
		if got := fp16.RNA16(v * v); got != g.oneStep {
			t.Errorf("RNA16(square(0x%04x)) = 0x%04x, table says one-step 0x%04x", g.in, got, g.oneStep)
		}
	}
}

// Elements from the second probe of 2026-11-29 (shape 4x8x1024, vane-runner gen-pe inputs),
// each one where one-step rounding differs from the device.
func TestPeBinaryMulSubnormalTwoStepGolden(t *testing.T) {
	// 00_mul_none_s7, element 13390.
	x := Tensor{N: 1, C: 1, H: 1, W: 1, Data: []uint16{0x01f4}}
	z := Tensor{N: 1, C: 1, H: 1, W: 1, Data: []uint16{0xbe07}}
	y, err := PeBinary("mul", x, z, false)
	if err != nil {
		t.Fatalf("PeBinary(mul): %v", err)
	}
	if y.Data[0] != 0x82f2 {
		t.Fatalf("mul(0x01f4, 0xbe07) = 0x%04x, device 0x82f2 (one-step 0x82f1)", y.Data[0])
	}
}

func TestPeChainSmulSubnormalTwoStepGolden(t *testing.T) {
	cases := []struct {
		name    string
		scalar  uint16 // fp16 encoding of the gen-pe --scalar
		in, dev []uint16
	}{
		// 01_smul_scalar_0p001_s7, elements 4, 18, 484, 809.
		{"smul 0.001", 0x1419, []uint16{0xabc4, 0x296b, 0xaa7e, 0xa825}, []uint16{0x83fb, 0x02c7, 0x8354, 0x8220}},
		// 02_smul_scalar_0p0003_s11, elements 35, 93, 115, 146.
		{"smul 0.0003", 0x0cea, []uint16{0xb25b, 0xb14b, 0x3143, 0xb105}, []uint16{0x83e8, 0x8341, 0x033c, 0x8316}},
	}
	for _, c := range cases {
		x := Tensor{N: 1, C: 1, H: 1, W: len(c.in), Data: c.in}
		s := c.scalar
		y, err := PeChain(x, nil, nil, &s)
		if err != nil {
			t.Fatalf("%s: PeChain: %v", c.name, err)
		}
		for i := range c.in {
			if y.Data[i] != c.dev[i] {
				t.Errorf("%s: x=0x%04x got 0x%04x, device 0x%04x", c.name, c.in[i], y.Data[i], c.dev[i])
			}
		}
	}
}

// Chains whose first step produces a subnormal intermediate (third probe of 2026-11-29,
// shape 4x8x1024, seed 7). The device keeps the intermediate at 11 bits instead of putting
// it on the fp16 grid; each element listed is one where snapping it would be wrong.
func TestPeChainSubnormalIntermediateGolden(t *testing.T) {
	inScale0p0003 := uint16(0x0cea) // fp16(0.0003)
	scale1000 := uint16(0x63d0)     // fp16(1000)
	bias1e5 := uint16(0x00a8)       // fp16(0.00001), subnormal
	scale0p03 := uint16(0x27ae)     // fp16(0.03)
	cases := []struct {
		name                 string
		inScale, bias, scale *uint16
		in, dev              []uint16
	}{
		// 11_chain_in-scale_0p0003_scale_1000_s7, elements 2, 4, 10, 21.
		{"in_scale 0.0003, scale 1000", &inScale0p0003, nil, &scale1000,
			[]uint16{0x2c0c, 0xabc4, 0xac1b, 0xabdd}, []uint16{0x24db, 0xa4a8, 0xa4ed, 0xa4b8}},
		// 13_chain_in-scale_0p0003_bias_0p00001_scale_1000_s7, elements 2, 4, 10, 21.
		{"in_scale 0.0003, bias 0.00001, scale 1000", &inScale0p0003, &bias1e5, &scale1000,
			[]uint16{0x2c0c, 0xabc4, 0xac1b, 0xabdd}, []uint16{0x276b, 0xa030, 0xa0b9, 0xa050}},
		// 06_chain_in-scale_0p03_scale_0p03_s7, element 10824: the intermediate is
		// 349.5 * 2^-24 (not 350), and the output 10.48 * 2^-24 writes back as 0x000a.
		{"in_scale 0.03, scale 0.03", &scale0p03, nil, &scale0p03,
			[]uint16{0x11b0}, []uint16{0x000a}},
	}
	for _, c := range cases {
		x := Tensor{N: 1, C: 1, H: 1, W: len(c.in), Data: c.in}
		y, err := PeChain(x, c.inScale, c.bias, c.scale)
		if err != nil {
			t.Fatalf("%s: PeChain: %v", c.name, err)
		}
		for i := range c.in {
			if y.Data[i] != c.dev[i] {
				t.Errorf("%s: x=0x%04x got 0x%04x, device 0x%04x", c.name, c.in[i], y.Data[i], c.dev[i])
			}
		}
	}
}
